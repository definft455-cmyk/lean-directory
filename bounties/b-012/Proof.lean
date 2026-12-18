import FoundraSpendQuota

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_reserve_signed_by_stored_authority (input authority : Ptr)
    (state result : SvmState)
    (second : AccountView.nextCursor (Input.firstAccount input) state = .ok authority state)
    (initialized : state.readU64 (AccountView.dataPtr (Input.firstAccount input)) = 1)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result)) :
    state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey state (AccountView.dataPtr (Input.firstAccount input) + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority) := by
  -- Peel one pure, never-zero-error step off a successful `runEntry`.
  have step : ∀ {α : Type} {m : SolanaM α} {f : α → SolanaM Unit},
      (∀ a s1, m state = .ok a s1 → s1 = state) →
      (∀ c s1, m state = .err c s1 → c ≠ 0) →
      SolanaM.runEntry (m >>= f) state = (0, result) →
      ∃ a, m state = .ok a state ∧ SolanaM.runEntry (f a) state = (0, result) := by
    intro α m f hpure herr h
    cases hm : m state with
    | err c s1 =>
      have hrun : SolanaM.runEntry (m >>= f) state = (c, s1) := by
        show SolanaM.runEntry (SolanaM.bind m f) state = (c, s1)
        unfold SolanaM.runEntry SolanaM.bind
        rw [hm]
      rw [hrun] at h
      exact absurd (congrArg Prod.fst h) (herr c s1 hm)
    | ok a s1 =>
      have hs1 : s1 = state := hpure a s1 hm
      rw [hs1] at hm ⊢
      refine ⟨a, rfl, ?_⟩
      have hrun : SolanaM.runEntry (m >>= f) state = SolanaM.runEntry (f a) state := by
        show SolanaM.runEntry (SolanaM.bind m f) state = SolanaM.runEntry (f a) state
        unfold SolanaM.runEntry SolanaM.bind
        rw [hm]
      rwa [hrun] at h
  have ok_pure_err : ∀ {α : Type} {m : SolanaM α}, (∃ a, m state = .ok a state) →
      (∀ a s1, m state = .ok a s1 → s1 = state) ∧
      ∀ c s1, m state = .err c s1 → c ≠ 0 := by
    intro α m hm
    obtain ⟨a0, hm⟩ := hm
    constructor
    · intro a s1 h
      rw [hm] at h
      cases h
      rfl
    · intro c s1 h
      rw [hm] at h
      cases h
  have require_pure_err : ∀ {cond : Bool} {code : UInt64}, code ≠ 0 →
      (∀ a s1, SolanaM.require cond code state = .ok a s1 → s1 = state) ∧
      ∀ c s1, SolanaM.require cond code state = .err c s1 → c ≠ 0 := by
    intro cond code hcode
    constructor
    · intro a s1 h
      exact (require_ok_iff cond code a state s1).mp h |>.2
    · intro c s1 h
      by_cases hcond : cond = true
      · rw [hcond] at h
        simp [SolanaM.require, SolanaM.pure] at h
      · have hfalse : cond = false := Bool.eq_false_iff.mpr hcond
        rw [hfalse] at h
        simp [SolanaM.require, SolanaM.fail] at h
        rcases h with ⟨rfl, -⟩
        exact hcode
  have bind_require_pure_err : ∀ {α : Type} {m1 : SolanaM α} {cond : α → Bool} {code : UInt64},
      (∃ a, m1 state = .ok a state) → code ≠ 0 →
      (∀ a s1, (m1 >>= fun a => SolanaM.require (cond a) code) state = .ok a s1 → s1 = state) ∧
      ∀ c s1, (m1 >>= fun a => SolanaM.require (cond a) code) state = .err c s1 → c ≠ 0 := by
    intro α m1 cond code hm1 hcode
    obtain ⟨a0, hm1⟩ := hm1
    have hbind : (m1 >>= fun a => SolanaM.require (cond a) code) state =
        SolanaM.require (cond a0) code state := by
      show SolanaM.bind m1 (fun a => SolanaM.require (cond a) code) state =
        SolanaM.require (cond a0) code state
      unfold SolanaM.bind
      rw [hm1]
    constructor
    · intro a s1 h
      rw [hbind] at h
      exact (require_pure_err hcode).1 a s1 h
    · intro c s1 h
      rw [hbind] at h
      exact (require_pure_err hcode).2 c s1 h
  -- Unfold the entrypoint and peel the pre-dispatch checks.
  have h := accepted
  unfold Foundra.SpendQuota.entrypoint at h
  obtain ⟨count, hm_count, h⟩ := step (m := Input.numAccounts input) (ok_pure_err ⟨_, rfl⟩).1 (ok_pure_err ⟨_, rfl⟩).2 h
  try dsimp only at h
  have hcount_val : count = state.readU64 input := by
    unfold Input.numAccounts rawLoadU64 at hm_count
    cases hm_count
    rfl
  obtain ⟨u, hm_req, h⟩ := step (require_pure_err (by decide)).1 (require_pure_err (by decide)).2 h
  try dsimp only at h
  have hcount : state.readU64 input = 2 := by
    have htrue := (require_ok_iff (count == 2) Err.invalidArgument u state state).mp hm_req |>.1
    rw [hcount_val] at htrue
    exact beq_iff_eq.mp htrue
  -- With two accounts and the given second cursor, `parse2` is explicit.
  obtain ⟨after1, hnext⟩ : ∃ after1, AccountView.nextCursor authority state = .ok after1 state :=
    ⟨_, AccountView.nextCursor_exact authority state⟩
  have hskip : Input.skipAccounts after1 0 state = .ok after1 state := by
    unfold Input.skipAccounts
    simp [Pure.pure, SolanaM.pure]
  have hparse : Input.parse2 input state =
      .ok (Input.firstAccount input, authority,
        { ptr := after1 + 8, len := state.readU64 after1 },
        after1 + 8 + state.readU64 after1) state := by
    unfold Input.parse2 Input.numAccounts rawLoadU64
    simp [Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, hcount, second, hnext, hskip]
  obtain ⟨parsed, hm_parse, h⟩ := step (PureM.parse2 input state)
    (fun c s1 hc => by rw [hparse] at hc; cases hc) h
  rw [hparse] at hm_parse
  cases hm_parse
  try dsimp only at h
  obtain ⟨u, -, h⟩ := step (require_pure_err (by decide)).1 (require_pure_err (by decide)).2 h
  try dsimp only at h
  obtain ⟨u, -, h⟩ := step
    (bind_require_pure_err (m1 := rawLoadU8 (Input.firstAccount input)) ⟨_, rfl⟩ (by decide)).1
    (bind_require_pure_err (m1 := rawLoadU8 (Input.firstAccount input)) ⟨_, rfl⟩ (by decide)).2 h
  try dsimp only at h
  obtain ⟨u, -, h⟩ := step
    (bind_require_pure_err (m1 := rawLoadU8 authority) ⟨_, rfl⟩ (by decide)).1
    (bind_require_pure_err (m1 := rawLoadU8 authority) ⟨_, rfl⟩ (by decide)).2 h
  try dsimp only at h
  obtain ⟨u, -, h⟩ := step
    (bind_require_pure_err (m1 := AccountView.isWritable (Input.firstAccount input)) ⟨_, rfl⟩
      (by decide)).1
    (bind_require_pure_err (m1 := AccountView.isWritable (Input.firstAccount input)) ⟨_, rfl⟩
      (by decide)).2 h
  try dsimp only at h
  obtain ⟨u, hm_signer, h⟩ := step
    (bind_require_pure_err (m1 := AccountView.isSigner authority) ⟨_, rfl⟩ (by decide)).1
    (bind_require_pure_err (m1 := AccountView.isSigner authority) ⟨_, rfl⟩ (by decide)).2 h
  try dsimp only at h
  have signer : state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 :=
    (requireSigner_ok_iff authority Err.missingRequiredSignature state state).mp hm_signer |>.1
  obtain ⟨u, -, h⟩ := step
    (bind_require_pure_err
      (m1 := pubkeyEq (AccountView.ownerPtr (Input.firstAccount input))
        (after1 + 8 + state.readU64 after1))
      ⟨_, (pubkeyEq_ok_iff _ _ _ state state).mpr ⟨rfl, rfl⟩⟩ (by decide)).1
    (bind_require_pure_err
      (m1 := pubkeyEq (AccountView.ownerPtr (Input.firstAccount input))
        (after1 + 8 + state.readU64 after1))
      ⟨_, (pubkeyEq_ok_iff _ _ _ state state).mpr ⟨rfl, rfl⟩⟩ (by decide)).2 h
  try dsimp only at h
  obtain ⟨size, -, h⟩ := step (m := AccountView.dataLen (Input.firstAccount input)) (ok_pure_err ⟨_, rfl⟩).1 (ok_pure_err ⟨_, rfl⟩).2 h
  try dsimp only at h
  obtain ⟨u, -, h⟩ := step (require_pure_err (by decide)).1 (require_pure_err (by decide)).2 h
  try dsimp only at h
  obtain ⟨operation, -, h⟩ := step (m := loadU64 (after1 + 8) 0) (ok_pure_err ⟨_, rfl⟩).1 (ok_pure_err ⟨_, rfl⟩).2 h
  try dsimp only at h
  obtain ⟨fst, -, h⟩ := step (m := loadU64 (after1 + 8) 8) (ok_pure_err ⟨_, rfl⟩).1 (ok_pure_err ⟨_, rfl⟩).2 h
  try dsimp only at h
  obtain ⟨snd, -, h⟩ := step (m := loadU64 (after1 + 8) 16) (ok_pure_err ⟨_, rfl⟩).1 (ok_pure_err ⟨_, rfl⟩).2 h
  try dsimp only at h
  refine ⟨signer, ?_⟩
  by_cases hop1 : operation = 1
  · have htrue : (operation == 1) = true := beq_iff_eq.mpr hop1
    simp only [htrue, ↓reduceIte] at h
    have hinit := Foundra.SpendQuota.initializeQuotaRejectsInitialized
      (Input.firstAccount input) authority fst snd state (by rw [initialized]; decide)
    rw [h] at hinit
    try dsimp only at hinit
    exact absurd rfl hinit.1
  · have hfalse : (operation == 1) = false := beq_false_of_ne hop1
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hop2 : operation = 2
    · have htrue : (operation == 2) = true := beq_iff_eq.mpr hop2
      simp only [htrue, ↓reduceIte] at h
      unfold Foundra.SpendQuota.reserveQuota at h
      obtain ⟨version, -, h⟩ := step (m := AccountView.readDataU64 (Input.firstAccount input) 0) (ok_pure_err ⟨_, rfl⟩).1 (ok_pure_err ⟨_, rfl⟩).2 h
      try dsimp only at h
      obtain ⟨u, -, h⟩ := step (require_pure_err (by decide)).1 (require_pure_err (by decide)).2 h
      try dsimp only at h
      obtain ⟨u, hm_key, -⟩ := step
        (bind_require_pure_err
          (m1 := pubkeyEq
            (AccountView.dataPtr (Input.firstAccount input) +
              Foundra.SpendQuota.authorityOffset)
            (AccountView.keyPtr authority))
          ⟨_, (pubkeyEq_ok_iff _ _ _ state state).mpr ⟨rfl, rfl⟩⟩ (by decide)).1
        (bind_require_pure_err
          (m1 := pubkeyEq
            (AccountView.dataPtr (Input.firstAccount input) +
              Foundra.SpendQuota.authorityOffset)
            (AccountView.keyPtr authority))
          ⟨_, (pubkeyEq_ok_iff _ _ _ state state).mpr ⟨rfl, rfl⟩⟩ (by decide)).2 h
      exact (requireKeyEq_ok_iff _ _ Err.incorrectProgramId state state).mp hm_key |>.1
    · have hfalse2 : (operation == 2) = false := beq_false_of_ne hop2
      simp only [hfalse2, Bool.false_eq_true, ↓reduceIte] at h
      have hcode := congrArg Prod.fst h
      simp only [SolanaM.runEntry, SolanaM.fail] at hcode
      try dsimp only at hcode
      exact absurd hcode (by decide)

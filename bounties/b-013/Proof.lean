import FoundraSpendQuota

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_writes_only_quota_data (input : Ptr) (state result : SvmState)
    (fits : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result))
    (addr : UInt64)
    (outside : addr.toNat < (AccountView.dataPtr (Input.firstAccount input)).toNat ∨
      (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ addr.toNat) :
    result.readU8 addr = state.readU8 addr := by
  generalize hbase : AccountView.dataPtr (Input.firstAccount input) = base
  rw [hbase] at fits outside
  -- Frame: one 8-byte write inside the 72-byte quota data span.
  have frame : ∀ (s : SvmState) (off v : UInt64), off.toNat ≤ 64 →
      (s.writeU64 (base + off) v).readU8 addr = s.readU8 addr := by
    intro s off v hoff
    have hadd : (base + off).toNat = base.toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    exact mem_writeU64_outside_span s (base + off) addr v (by rw [hadd]; omega) (by
      intro hx
      unfold inSpan at hx
      rw [hadd] at hx
      have h8 : (8 : UInt64).toNat = 8 := rfl
      omega)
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
  -- Peel one possibly-writing, never-zero-error step.
  have step_write : ∀ {α : Type} {m : SolanaM α} {f : α → SolanaM Unit} {s : SvmState},
      (∀ c s1, m s = .err c s1 → c ≠ 0) →
      SolanaM.runEntry (m >>= f) s = (0, result) →
      ∃ a s1, m s = .ok a s1 ∧ SolanaM.runEntry (f a) s1 = (0, result) := by
    intro α m f s herr h
    cases hm : m s with
    | err c s1 =>
      have hrun : SolanaM.runEntry (m >>= f) s = (c, s1) := by
        show SolanaM.runEntry (SolanaM.bind m f) s = (c, s1)
        unfold SolanaM.runEntry SolanaM.bind
        rw [hm]
      rw [hrun] at h
      exact absurd (congrArg Prod.fst h) (herr c s1 hm)
    | ok a s1 =>
      refine ⟨a, s1, rfl, ?_⟩
      have hrun : SolanaM.runEntry (m >>= f) s = SolanaM.runEntry (f a) s1 := by
        show SolanaM.runEntry (SolanaM.bind m f) s = SolanaM.runEntry (f a) s1
        unfold SolanaM.runEntry SolanaM.bind
        rw [hm]
      rwa [hrun] at h
  have ok_of_runEntry : ∀ {m : SolanaM Unit} {s : SvmState},
      (∀ c s1, m s = .err c s1 → c ≠ 0) →
      SolanaM.runEntry m s = (0, result) → m s = .ok () result := by
    intro m s herr h
    cases hm : m s with
    | err c s1 =>
      have hrun : SolanaM.runEntry m s = (c, s1) := by
        unfold SolanaM.runEntry
        rw [hm]
      rw [hrun] at h
      exact absurd (congrArg Prod.fst h) (herr c s1 hm)
    | ok u s1 =>
      cases u
      have hrun : SolanaM.runEntry m s = (0, s1) := by
        unfold SolanaM.runEntry
        rw [hm]
      rw [hrun] at h
      cases h
      rfl
  have ok_pure_err : ∀ {α : Type} {m : SolanaM α} {s : SvmState}, (∃ a, m s = .ok a s) →
      (∀ a s1, m s = .ok a s1 → s1 = s) ∧
      ∀ c s1, m s = .err c s1 → c ≠ 0 := by
    intro α m s hm
    obtain ⟨a0, hm⟩ := hm
    constructor
    · intro a s1 h
      rw [hm] at h
      cases h
      rfl
    · intro c s1 h
      rw [hm] at h
      cases h
  have require_pure_err : ∀ {s : SvmState} {cond : Bool} {code : UInt64}, code ≠ 0 →
      (∀ a s1, SolanaM.require cond code s = .ok a s1 → s1 = s) ∧
      ∀ c s1, SolanaM.require cond code s = .err c s1 → c ≠ 0 := by
    intro s cond code hcode
    constructor
    · intro a s1 h
      exact (require_ok_iff cond code a s s1).mp h |>.2
    · intro c s1 h
      by_cases hcond : cond = true
      · rw [hcond] at h
        simp [SolanaM.require, SolanaM.pure] at h
      · have hfalse : cond = false := Bool.eq_false_iff.mpr hcond
        rw [hfalse] at h
        simp [SolanaM.require, SolanaM.fail] at h
        rcases h with ⟨rfl, -⟩
        exact hcode
  have bind_require_pure_err : ∀ {α : Type} {m1 : SolanaM α} {cond : α → Bool} {code : UInt64}
      {s : SvmState},
      (∃ a, m1 s = .ok a s) → code ≠ 0 →
      (∀ a s1, (m1 >>= fun a => SolanaM.require (cond a) code) s = .ok a s1 → s1 = s) ∧
      ∀ c s1, (m1 >>= fun a => SolanaM.require (cond a) code) s = .err c s1 → c ≠ 0 := by
    intro α m1 cond code s hm1 hcode
    obtain ⟨a0, hm1⟩ := hm1
    have hbind : (m1 >>= fun a => SolanaM.require (cond a) code) s =
        SolanaM.require (cond a0) code s := by
      show SolanaM.bind m1 (fun a => SolanaM.require (cond a) code) s =
        SolanaM.require (cond a0) code s
      unfold SolanaM.bind
      rw [hm1]
    constructor
    · intro a s1 h
      rw [hbind] at h
      exact (require_pure_err hcode).1 a s1 h
    · intro c s1 h
      rw [hbind] at h
      exact (require_pure_err hcode).2 c s1 h
  have never_err : ∀ {α : Type} {m : SolanaM α} {s : SvmState},
      (∃ a s', m s = .ok a s') → ∀ c s1, m s = .err c s1 → c ≠ 0 := by
    intro α m s hm c s1 h
    obtain ⟨a, s', hm⟩ := hm
    rw [hm] at h
    cases h
  -- A data write at quota offset `off` is a `writeU64` at `base + off`.
  have write_eq : ∀ {s s' : SvmState} {off v : UInt64} {u : Unit},
      AccountView.writeDataU64 (Input.firstAccount input) off v s = .ok u s' →
      s' = s.writeU64 (base + off) v := by
    intro s s' off v u h
    unfold AccountView.writeDataU64 rawStoreU64 at h
    cases h
    congr 1
    show Input.firstAccount input + (ABI.accDataOffset + off) = base + off
    rw [← hbase]
    unfold AccountView.dataPtr
    rw [UInt64.add_assoc]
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
  obtain ⟨a1, hnext0⟩ :
      ∃ a1, AccountView.nextCursor (Input.firstAccount input) state = .ok a1 state :=
    ⟨_, AccountView.nextCursor_exact _ state⟩
  obtain ⟨after1, hnext1⟩ : ∃ after1, AccountView.nextCursor a1 state = .ok after1 state :=
    ⟨_, AccountView.nextCursor_exact _ state⟩
  have hskip : Input.skipAccounts after1 0 state = .ok after1 state := by
    unfold Input.skipAccounts
    simp [Pure.pure, SolanaM.pure]
  have hparse : Input.parse2 input state =
      .ok (Input.firstAccount input, a1,
        { ptr := after1 + 8, len := state.readU64 after1 },
        after1 + 8 + state.readU64 after1) state := by
    unfold Input.parse2 Input.numAccounts rawLoadU64
    simp [Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, hcount, hnext0, hnext1, hskip]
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
    (bind_require_pure_err (m1 := rawLoadU8 a1) ⟨_, rfl⟩ (by decide)).1
    (bind_require_pure_err (m1 := rawLoadU8 a1) ⟨_, rfl⟩ (by decide)).2 h
  try dsimp only at h
  obtain ⟨u, -, h⟩ := step
    (bind_require_pure_err (m1 := AccountView.isWritable (Input.firstAccount input)) ⟨_, rfl⟩
      (by decide)).1
    (bind_require_pure_err (m1 := AccountView.isWritable (Input.firstAccount input)) ⟨_, rfl⟩
      (by decide)).2 h
  try dsimp only at h
  obtain ⟨u, -, h⟩ := step
    (bind_require_pure_err (m1 := AccountView.isSigner a1) ⟨_, rfl⟩ (by decide)).1
    (bind_require_pure_err (m1 := AccountView.isSigner a1) ⟨_, rfl⟩ (by decide)).2 h
  try dsimp only at h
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
  by_cases hop1 : operation = 1
  · have htrue : (operation == 1) = true := beq_iff_eq.mpr hop1
    simp only [htrue, ↓reduceIte] at h
    -- Initialize: pubkey copy at offset 8, then writes at 40, 48, 56, 64, 0.
    unfold Foundra.SpendQuota.initializeQuota at h
    obtain ⟨u, hm, h⟩ := step
      (bind_require_pure_err (m1 := AccountView.isSigner (Input.firstAccount input)) ⟨_, rfl⟩
        (by decide)).1
      (bind_require_pure_err (m1 := AccountView.isSigner (Input.firstAccount input)) ⟨_, rfl⟩
        (by decide)).2 h
    try dsimp only at h
    obtain ⟨version, hm, h⟩ := step (m := AccountView.readDataU64 (Input.firstAccount input) 0)
      (ok_pure_err ⟨_, rfl⟩).1 (ok_pure_err ⟨_, rfl⟩).2 h
    try dsimp only at h
    obtain ⟨u, hm, h⟩ := step (require_pure_err (by decide)).1 (require_pure_err (by decide)).2 h
    try dsimp only at h
    obtain ⟨u, hm, h⟩ := step (require_pure_err (by decide)).1 (require_pure_err (by decide)).2 h
    try dsimp only at h
    obtain ⟨u, s1, hm_copy, h⟩ := step_write
      (m := pubkeyCopy
        (AccountView.dataPtr (Input.firstAccount input) + Foundra.SpendQuota.authorityOffset)
        (AccountView.keyPtr a1))
      (never_err ⟨(), _, rfl⟩) h
    obtain ⟨w0, w1, w2, w3, hs1⟩ : ∃ w0 w1 w2 w3,
        s1 = (((state.writeU64 (base + 8) w0).writeU64 (base + 16) w1).writeU64
          (base + 24) w2).writeU64 (base + 32) w3 := by
      unfold pubkeyCopy at hm_copy
      dsimp only [Bind.bind, SolanaM.bind, rawLoadU64, rawStoreU64] at hm_copy
      have e32 : AccountView.dataPtr (Input.firstAccount input) +
          Foundra.SpendQuota.authorityOffset + 24 = base + 32 := by
        rw [hbase, UInt64.add_assoc]; congr 1
      have e24 : AccountView.dataPtr (Input.firstAccount input) +
          Foundra.SpendQuota.authorityOffset + 16 = base + 24 := by
        rw [hbase, UInt64.add_assoc]; congr 1
      have e16 : AccountView.dataPtr (Input.firstAccount input) +
          Foundra.SpendQuota.authorityOffset + 8 = base + 16 := by
        rw [hbase, UInt64.add_assoc]; congr 1
      have e8 : AccountView.dataPtr (Input.firstAccount input) +
          Foundra.SpendQuota.authorityOffset = base + 8 := by
        rw [hbase]
      rw [e32, e24, e16, e8] at hm_copy
      cases hm_copy
      exact ⟨_, _, _, _, rfl⟩
    subst hs1
    try dsimp only at h
    obtain ⟨u, s2, hm, h⟩ := step_write (m := AccountView.writeDataU64 (Input.firstAccount input) Foundra.SpendQuota.budgetOffset fst) (never_err ⟨_, _, rfl⟩) h
    have hs2 := write_eq hm
    subst hs2
    try dsimp only at h
    obtain ⟨u, s3, hm, h⟩ := step_write (m := AccountView.writeDataU64 (Input.firstAccount input) Foundra.SpendQuota.perRequestOffset snd) (never_err ⟨_, _, rfl⟩) h
    have hs3 := write_eq hm
    subst hs3
    try dsimp only at h
    obtain ⟨u, s4, hm, h⟩ := step_write (m := AccountView.writeDataU64 (Input.firstAccount input) Foundra.SpendQuota.reservedOffset 0) (never_err ⟨_, _, rfl⟩) h
    have hs4 := write_eq hm
    subst hs4
    try dsimp only at h
    obtain ⟨u, s5, hm, h⟩ := step_write (m := AccountView.writeDataU64 (Input.firstAccount input) Foundra.SpendQuota.sequenceOffset 1) (never_err ⟨_, _, rfl⟩) h
    have hs5 := write_eq hm
    subst hs5
    try dsimp only at h
    have hm_final := ok_of_runEntry (m := AccountView.writeDataU64 (Input.firstAccount input) 0 1) (never_err ⟨_, _, rfl⟩) h
    have hresult := write_eq hm_final
    rw [hresult, frame _ 0 _ (by decide), frame _ 64 _ (by decide), frame _ 56 _ (by decide),
      frame _ 48 _ (by decide), frame _ 40 _ (by decide), frame _ 32 _ (by decide),
      frame _ 24 _ (by decide), frame _ 16 _ (by decide), frame _ 8 _ (by decide)]
  · have hfalse : (operation == 1) = false := beq_false_of_ne hop1
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hop2 : operation = 2
    · have htrue : (operation == 2) = true := beq_iff_eq.mpr hop2
      simp only [htrue, ↓reduceIte] at h
      -- Reserve: writes at offsets 56 and 64 only.
      unfold Foundra.SpendQuota.reserveQuota at h
      obtain ⟨version, hm, h⟩ := step (m := AccountView.readDataU64 (Input.firstAccount input) 0)
        (ok_pure_err ⟨_, rfl⟩).1 (ok_pure_err ⟨_, rfl⟩).2 h
      try dsimp only at h
      obtain ⟨u, hm, h⟩ := step (require_pure_err (by decide)).1 (require_pure_err (by decide)).2 h
      try dsimp only at h
      obtain ⟨u, hm, h⟩ := step
        (bind_require_pure_err
          (m1 := pubkeyEq
            (AccountView.dataPtr (Input.firstAccount input) +
              Foundra.SpendQuota.authorityOffset)
            (AccountView.keyPtr a1))
          ⟨_, (pubkeyEq_ok_iff _ _ _ state state).mpr ⟨rfl, rfl⟩⟩ (by decide)).1
        (bind_require_pure_err
          (m1 := pubkeyEq
            (AccountView.dataPtr (Input.firstAccount input) +
              Foundra.SpendQuota.authorityOffset)
            (AccountView.keyPtr a1))
          ⟨_, (pubkeyEq_ok_iff _ _ _ state state).mpr ⟨rfl, rfl⟩⟩ (by decide)).2 h
      try dsimp only at h
      obtain ⟨budget, hm, h⟩ := step
        (m := AccountView.readDataU64 (Input.firstAccount input) Foundra.SpendQuota.budgetOffset)
        (ok_pure_err ⟨_, rfl⟩).1 (ok_pure_err ⟨_, rfl⟩).2 h
      try dsimp only at h
      obtain ⟨cap, hm, h⟩ := step
        (m := AccountView.readDataU64 (Input.firstAccount input) Foundra.SpendQuota.perRequestOffset)
        (ok_pure_err ⟨_, rfl⟩).1 (ok_pure_err ⟨_, rfl⟩).2 h
      try dsimp only at h
      obtain ⟨reserved, hm, h⟩ := step
        (m := AccountView.readDataU64 (Input.firstAccount input) Foundra.SpendQuota.reservedOffset)
        (ok_pure_err ⟨_, rfl⟩).1 (ok_pure_err ⟨_, rfl⟩).2 h
      try dsimp only at h
      obtain ⟨expected, hm, h⟩ := step
        (m := AccountView.readDataU64 (Input.firstAccount input) Foundra.SpendQuota.sequenceOffset)
        (ok_pure_err ⟨_, rfl⟩).1 (ok_pure_err ⟨_, rfl⟩).2 h
      try dsimp only at h
      obtain ⟨values, s1, hm_reserve, hwrite⟩ := step_write
        (m := Foundra.SpendQuota.reserve budget cap reserved expected fst snd)
        (f := fun values =>
          AccountView.writeDataU64 (Input.firstAccount input)
              Foundra.SpendQuota.reservedOffset values.1 >>= fun _ =>
            AccountView.writeDataU64 (Input.firstAccount input)
              Foundra.SpendQuota.sequenceOffset values.2)
        (by
          intro c s2 hc
          unfold Foundra.SpendQuota.reserve at hc
          split at hc
          · simp [SolanaM.fail] at hc
            rcases hc with ⟨rfl, -⟩
            decide
          · split at hc
            · simp [SolanaM.fail] at hc
              rcases hc with ⟨rfl, -⟩
              decide
            · split at hc
              · simp [SolanaM.fail] at hc
                rcases hc with ⟨rfl, -⟩
                decide
              · split at hc
                · simp [SolanaM.fail] at hc
                  rcases hc with ⟨rfl, -⟩
                  decide
                · simp [SolanaM.pure] at hc) h
      obtain ⟨total, following⟩ := values
      have hs1 : s1 = state :=
        (Foundra.SpendQuota.successfulReservation budget cap reserved expected fst snd total
          following state s1 hm_reserve).2.2.2.2.2.2.2
      subst hs1
      try dsimp only at hwrite
      obtain ⟨u, s2, hm, hwrite⟩ := step_write (m := AccountView.writeDataU64 (Input.firstAccount input) Foundra.SpendQuota.reservedOffset total) (never_err ⟨_, _, rfl⟩) hwrite
      have hs2 := write_eq hm
      subst hs2
      try dsimp only at hwrite
      have hm_final := ok_of_runEntry (m := AccountView.writeDataU64 (Input.firstAccount input) Foundra.SpendQuota.sequenceOffset following) (never_err ⟨_, _, rfl⟩) hwrite
      have hresult := write_eq hm_final
      rw [hresult, frame _ 64 _ (by decide), frame _ 56 _ (by decide)]
    · have hfalse2 : (operation == 2) = false := beq_false_of_ne hop2
      simp only [hfalse2, Bool.false_eq_true, ↓reduceIte] at h
      have hcode := congrArg Prod.fst h
      simp only [SolanaM.runEntry, SolanaM.fail] at hcode
      try dsimp only at hcode
      exact absurd hcode (by decide)

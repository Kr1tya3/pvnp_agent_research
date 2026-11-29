
/-! ## upper bound -/

theorem ideal_mono {p q n : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) {b b' : Nat} (h : ideal p q G s w b) (hb : b ≤ b') : ideal p q G s w b' := by
  rcases h with ⟨C, h1, h2, h3⟩ | ⟨C, h1, h3⟩
  · exact Or.inl ⟨C, h1, h2, by omega⟩
  · exact Or.inr ⟨C, h1, by omega⟩

theorem safe_mono (p q : Nat) {t : Nat} (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t))
    {r r' : Nat} (h : safeAll p q A F r) (hr : r ≤ r') : safeAll p q A F r' := by
  intro h' H ports c hel b hj
  exact ideal_mono _ _ _ (h h' H ports c hel b hj) (by omega)

theorem safe_exists (p q : Nat) (hqp : q ≤ p) {t : Nat} (A : Finset (Fin p × Fin t))
    (F : Finset (Fin t × Fin t)) : ∃ r, safeAll p q A F r :=
  ⟨p, imp_safe p q hqp A F p (fun _ _ c _ => by omega)⟩

theorem upper (p q m d e high low z : Nat) (hq : 0 < q) (hqp : q ≤ p) (k : Nat)
    (hkm : k + min e low + z ≤ m) (hg : groupedP p q d e high k) :
    ∃ (n : List (Option Nat) → Nat) (G : (h : List (Option Nat)) → Finset (Fin (n h) × Fin (n h)))
      (s : (h : List (Option Nat)) → Fin p → Fin (n h)) (w : (h : List (Option Nat)) → Fin (n h) → Nat)
      (dec : (Fin m → Option Nat) → Nat),
      (∀ h, elig p (G h) (s h) (w h)) ∧
      (∀ h, n h ≤ 5*d+4*p+2+(3*p+1)*2^d) ∧
      (∀ h, ∃ D S : Finset (Fin (n h)), D.card ≤ d ∧ ∀ edge ∈ G h,
        edge.1 ∉ D → edge.2 ∉ D → (edge.1 ∈ S ↔ edge.2 ∉ S)) ∧
      ∀ (t : Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)),
        (∀ edge ∈ F, edge.1 < edge.2) →
        ∀ (o : Fin m → Option Nat) (v : Fin m → Nat),
          (∀ j b, joined p (G (hist m o j)) (s (hist m o j)) (w (hist m o j)) A F b ↔ v j ≤ b) →
          noisyP m e high low z v o → ∀ r : Nat, (dec o ≤ r ↔ safeAll p q A F r) := by
  obtain ⟨shore, f, anchor, g1, g2, g3, g4⟩ := hg
  have hp : 0 < p := by omega
  obtain ⟨X0, _, _, hX0⟩ := Finset.exists_subsuperset_card_eq (Finset.empty_subset
    (Finset.univ : Finset (Fin p))) (Nat.zero_le q) (by simpa using hqp)
  have hk : 0 < k := by
    have := g4 X0 hX0
    have h2 := Finset.card_le_univ (Finset.univ.filter (fun j => ∃ v, pat (f j v) (anchor j v) X0))
    simp at h2
    omega
  have hhost : ∀ j : Fin k, ∃ (n : Nat) (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
      (w : Fin n → Nat),
      elig p G s w ∧ n ≤ 5*d+4*p+2+(3*p+1)*2^d ∧
      (∃ D S : Finset (Fin n), D.card ≤ d ∧ ∀ edge ∈ G,
        edge.1 ∉ D → edge.2 ∉ D → (edge.1 ∈ S ↔ edge.2 ∉ S)) ∧
      ∀ (t : Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (b : Nat),
        joined p G s w A F b ↔ ∃ v X c, pat (f j v) (anchor j v) X ∧ mr p X A F c ∧
          Kc (shore j) (f j) + c ≤ b := fun j =>
    group_host hp (shore j) (f j) (anchor j) (g2 j) (fun v i h => (g3 j v i h).1)
      (fun v i h => (g3 j v i h).2)
  choose nG GG sG wG helG hszG hDSG hvalG using hhost
  let K : Fin k → Nat := fun j => Kc (shore j) (f j)
  let score : Fin k → Nat → Nat := fun j b => (p + K j) - b
  have hanti : ∀ j b b', b ≤ b' → score j b' ≤ score j b := by
    intro j b b' h; simp only [score]; omega
  let T : List (Option Nat) → Fin k := fun h => tgt hk score (stOf hk score h)
  refine ⟨fun h => nG (T h), fun h => GG (T h), fun h => sG (T h), fun h => wG (T h),
    decA hk score m (min e low), fun h => helG _, fun h => hszG _, fun h => hDSG _, ?_⟩
  intro t A F _ o v hex hno r
  obtain ⟨hz, he, hh, hl⟩ := hno
  let val : Fin k → Nat := fun j => PEqualNP.Outside.L_lib_1679.val p (GG j) (sG j) (wG j) A F
  have hv : ∀ j : Fin m, v j = val (tgt hk score (stOf hk score (pre m o j.val))) := by
    intro j
    have h1 := hex j
    apply le_antisymm
    · exact (h1 _).mp ((joined_iff_val _ _ _ _ _ _).mpr le_rfl)
    · exact (joined_iff_val _ _ _ _ _ _).mp ((h1 _).mpr le_rfl)
  let Rt := Nat.find (safe_exists p q hqp A F)
  have hRt : safeAll p q A F Rt := Nat.find_spec (safe_exists p q hqp A F)
  have h1 : ∀ g, score g (val g) ≤ Rt := by
    intro g
    have hj : joined p (GG g) (sG g) (wG g) A F (val g) :=
      (joined_iff_val _ _ _ _ _ _).mpr le_rfl
    obtain ⟨v', X, c, hpat, hmr, hKc⟩ := (hvalG g t A F _).mp hj
    have hXc := pat_card (f g v') (anchor g v') X (g2 g v') (fun i h => (g3 g v' i h).2)
      (g1 g v') hpat
    have := safe_imp p q A F Rt hRt X hXc c hmr
    simp only [score, K]
    omega
  have h2 : 0 < Rt → ∃ Dg : Finset (Fin k), min e high + 1 ≤ Dg.card ∧
      ∀ g ∈ Dg, Rt ≤ score g (val g) := by
    intro hpos
    have hns : ¬ safeAll p q A F (Rt - 1) := Nat.find_min (safe_exists p q hqp A F) (by omega)
    have : ¬ ∀ X : Finset (Fin p), X.card = q → ∀ c, mr p X A F c → p ≤ c + (Rt - 1) :=
      fun h => hns (imp_safe p q hqp A F _ h)
    push Not at this
    obtain ⟨X, hXq, c, hmr, hlt⟩ := this
    refine ⟨Finset.univ.filter (fun j => ∃ v, pat (f j v) (anchor j v) X), g4 X hXq, ?_⟩
    intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    obtain ⟨v', hpat⟩ := hg
    have hj := (hvalG g t A F (K g + c)).mpr ⟨v', X, c, hpat, hmr, le_rfl⟩
    have hvl : val g ≤ K g + c := (joined_iff_val _ _ _ _ _ _).mp hj
    show Rt ≤ (p + K g) - val g
    omega
  have hhigh : (Finset.univ.filter (fun j => ∃ b, o j = some b ∧ v j < b)).card ≤ min e high := by
    refine le_min ?_ hh
    refine le_trans (Finset.card_le_card ?_) he
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    obtain ⟨b, hb, hlt⟩ := hj
    rw [hb]
    exact ⟨by simp, by intro h; simp only [Option.some.injEq] at h; omega⟩
  have hlow : (Finset.univ.filter (fun j => ∃ b, o j = some b ∧ b < v j)).card ≤ min e low := by
    refine le_min ?_ hl
    refine le_trans (Finset.card_le_card ?_) he
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    obtain ⟨b, hb, hlt⟩ := hj
    rw [hb]
    exact ⟨by simp, by intro h; simp only [Option.some.injEq] at h; omega⟩
  have hdec := alg_correct hk score hanti m (min e low) (min e high) z hkm o val v hv Rt h1 h2
    hz hhigh hlow
  rw [hdec]
  constructor
  · intro h; exact safe_mono p q A F hRt h
  · intro h; exact Nat.find_min' _ h

theorem mem_filter_any {α : Type*} (s : Finset α) (P : α → Prop) (inst : DecidablePred P) (a : α) :
    a ∈ @Finset.filter α P inst s ↔ a ∈ s ∧ P a := Finset.mem_filter

theorem card_filter_iff {α : Type*} (s : Finset α) (P Q : α → Prop) (i1 : DecidablePred P)
    (i2 : DecidablePred Q) (h : ∀ a, P a ↔ Q a) :
    (@Finset.filter α P i1 s).card = (@Finset.filter α Q i2 s).card := by
  congr 1
  ext a
  rw [mem_filter_any, mem_filter_any, h a]

theorem ite_inst (c A B : Prop) (i1 i2 : Decidable c) :
    (@ite Prop c i1 A B) ↔ (@ite Prop c i2 A B) := by
  rw [Subsingleton.elim i1 i2]

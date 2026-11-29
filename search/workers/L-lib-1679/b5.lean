
/-! ## noise, physical strategies, groups -/

def hist (m : Nat) (o : Fin m → Option Nat) (j : Fin m) : List (Option Nat) :=
  ((List.finRange m).take j.val).map o

def noisyP (m e high low z : Nat) (v : Fin m → Nat) (o : Fin m → Option Nat) : Prop :=
  (Finset.univ.filter (fun j => o j = none)).card ≤ z ∧
  (Finset.univ.filter (fun j => o j ≠ none ∧ o j ≠ some (v j))).card ≤ e ∧
  (Finset.univ.filter (fun j => ∃ b, o j = some b ∧ v j < b)).card ≤ high ∧
  (Finset.univ.filter (fun j => ∃ b, o j = some b ∧ b < v j)).card ≤ low

def groupedP (p q d e high k : Nat) : Prop :=
  ∃ (shore : Fin k → Finset (Fin p)) (f : Fin k → Fin (2^d) → Fin p → Fin p)
    (anchor : Fin k → Fin (2^d) → Finset (Fin p)),
    (∀ j v, (anchor j v).card = q) ∧
    (∀ j v i, f j v (f j v i) = i) ∧
    (∀ j v i, f j v i ≠ i →
      (i ∈ shore j ↔ f j v i ∉ shore j) ∧ (i ∈ anchor j v ↔ f j v i ∉ anchor j v)) ∧
    ∀ X : Finset (Fin p), X.card = q →
      min e high + 1 ≤ (Finset.univ.filter (fun j => ∃ v, pat (f j v) (anchor j v) X)).card

def build (ans : Nat → List (Option Nat) → Option Nat) : Nat → List (Option Nat)
  | 0 => []
  | j + 1 => build ans j ++ [ans j (build ans j)]

def seqA (ans : Nat → List (Option Nat) → Option Nat) (j : Nat) : Option Nat :=
  ans j (build ans j)

theorem build_eq (ans : Nat → List (Option Nat) → Option Nat) (j : Nat) :
    build ans j = List.ofFn (fun i : Fin j => seqA ans i) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.ofFn_succ_last]
    show build ans j ++ [seqA ans j] = _
    rw [ih]
    rfl

theorem hist_seq (m : Nat) (ans : Nat → List (Option Nat) → Option Nat) (j : Fin m) :
    hist m (fun i => seqA ans i.val) j = build ans j.val := by
  rw [build_eq]
  apply List.ext_getElem
  · simp [hist]
  · intro i h1 h2
    simp [hist]

/-- exact value of a host -/
noncomputable def val (p : Nat) {n t : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) : Nat :=
  Nat.find (⟨Finset.univ.sum w + Finset.univ.card, Finset.univ, Finset.univ,
    fun e _ => Or.inl (Finset.mem_univ _), fun e _ => Or.inl (Finset.mem_univ _),
    fun e _ => Or.inl (Finset.mem_univ _), le_refl _⟩ :
    ∃ b, joined p G s w A F b)

theorem joined_mono_b {p n t : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) {b b' : Nat}
    (h : joined p G s w A F b) (hb : b ≤ b') : joined p G s w A F b' := by
  obtain ⟨C, I, h1, h2, h3, h4⟩ := h
  exact ⟨C, I, h1, h2, h3, by omega⟩

theorem joined_iff_val {p n t : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (b : Nat) :
    joined p G s w A F b ↔ val p G s w A F ≤ b := by
  constructor
  · intro h; exact Nat.find_min' _ h
  · intro h; exact joined_mono_b G s w A F (Nat.find_spec _) h

theorem val_mono_A {p n t : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (A A' : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t))
    (hA : A' ⊆ A) : val p G s w A' F ≤ val p G s w A F := by
  rw [← joined_iff_val]
  exact joined_mono_A G s w A A' F hA _ ((joined_iff_val G s w A F _).mpr le_rfl)

/-! ## lower bound -/

theorem lower (p q m d e high low z : Nat) (hq : 0 < q) (hqp : q ≤ p)
    (n : List (Option Nat) → Nat) (G : (h : List (Option Nat)) → Finset (Fin (n h) × Fin (n h)))
    (s : (h : List (Option Nat)) → Fin p → Fin (n h)) (w : (h : List (Option Nat)) → Fin (n h) → Nat)
    (dec : (Fin m → Option Nat) → Nat)
    (hel : ∀ h, elig p (G h) (s h) (w h))
    (hDS : ∀ h, ∃ D S : Finset (Fin (n h)), D.card ≤ d ∧ ∀ edge ∈ G h,
      edge.1 ∉ D → edge.2 ∉ D → (edge.1 ∈ S ↔ edge.2 ∉ S))
    (hdec : ∀ (t : Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)),
      (∀ edge ∈ F, edge.1 < edge.2) →
      ∀ (o : Fin m → Option Nat) (v : Fin m → Nat),
        (∀ j b, joined p (G (hist m o j)) (s (hist m o j)) (w (hist m o j)) A F b ↔ v j ≤ b) →
        noisyP m e high low z v o → ∀ r : Nat, (dec o ≤ r ↔ safeAll p q A F r)) :
    ∃ k, k + min e low + z ≤ m ∧ groupedP p q d e high k := by
  set L := min e low with hL
  set Hh := min e high with hHh
  set k := m - z - L with hk
  let v0 : List (Option Nat) → Nat := fun h => val p (G h) (s h) (w h) (A0 p q) ∅
  let vQ : Finset (Fin p) → List (Option Nat) → Nat := fun Q h =>
    val p (G h) (s h) (w h) (AQ p q Q) ∅
  let ans0 : Nat → List (Option Nat) → Option Nat := fun j h =>
    if j < z then none else some (v0 h)
  let ansQ : Finset (Fin p) → Nat → List (Option Nat) → Option Nat := fun Q j h =>
    if j < z then none else if j < m - L then some (v0 h) else some (vQ Q h)
  have hbuild : ∀ Q j, j ≤ m - L → build (ansQ Q) j = build ans0 j := by
    intro Q j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [build]
      rw [ih (by omega)]
      simp only [ansQ, ans0, if_pos (show j < m - L by omega)]
  -- middle hosts
  let mid : Fin k → List (Option Nat) := fun j' => build ans0 (z + j'.val)
  have hgrp : ∀ j' : Fin k, ∃ (shore : Finset (Fin p)) (f : Fin (2^d) → Fin p → Fin p)
      (anchor : Fin (2^d) → Finset (Fin p)),
      (∀ v, (anchor v).card = q) ∧ (∀ v i, f v (f v i) = i) ∧
      (∀ v i, f v i ≠ i → (i ∈ shore ↔ f v i ∉ shore) ∧ (i ∈ anchor v ↔ f v i ∉ anchor v)) ∧
      ∀ Q : Finset (Fin p), Q.card = q →
        (∃ b, joined p (G (mid j')) (s (mid j')) (w (mid j')) (AQ p q Q) ∅ b ∧
          ¬ joined p (G (mid j')) (s (mid j')) (w (mid j')) (A0 p q) ∅ b) →
        ∃ v, pat (f v) (anchor v) Q := by
    intro j'
    obtain ⟨D, S, hDc, hds⟩ := hDS (mid j')
    exact host_group d hq hqp _ _ _ (hel _).2.1 (hel _).2.2 D S hDc hds
  choose shore f anchor g1 g2 g3 g4 using hgrp
  -- the key claim
  have hclaim : ∀ Q : Finset (Fin p), Q.card = q →
      Hh + 1 ≤ (Finset.univ.filter (fun j => ∃ v, pat (f j v) (anchor j v) Q)).card := by
    intro Q hQ
    by_contra hlt
    push Not at hlt
    let o : Fin m → Option Nat := fun i => seqA (ansQ Q) i.val
    have hho : ∀ j : Fin m, hist m o j = build (ansQ Q) j.val := hist_seq m (ansQ Q)
    have ho : ∀ j : Fin m, o j = ansQ Q j.val (hist m o j) := by
      intro j; rw [hho]; rfl
    let V0 : Fin m → Nat := fun j => v0 (hist m o j)
    let VQ : Fin m → Nat := fun j => vQ Q (hist m o j)
    have hle : ∀ j, VQ j ≤ V0 j := fun j => val_mono_A _ _ _ _ _ _ (AQ_sub p q Q)
    have hF : ∀ edge ∈ (∅ : Finset (Fin q × Fin q)), edge.1 < edge.2 := by simp
    have hex0 : ∀ j b, joined p (G (hist m o j)) (s (hist m o j)) (w (hist m o j)) (A0 p q) ∅ b ↔
        V0 j ≤ b := fun j b => joined_iff_val _ _ _ _ _ b
    have hexQ : ∀ j b, joined p (G (hist m o j)) (s (hist m o j)) (w (hist m o j))
        (AQ p q Q) ∅ b ↔ VQ j ≤ b := fun j b => joined_iff_val _ _ _ _ _ b
    have hoz : ∀ j : Fin m, j.val < z → o j = none := by
      intro j h; rw [ho]; simp only [ansQ, if_pos h]
    have hom : ∀ j : Fin m, z ≤ j.val → j.val < m - L → o j = some (V0 j) := by
      intro j h1 h2; rw [ho]; simp only [ansQ, if_neg (not_lt.mpr h1), if_pos h2]; rfl
    have hol : ∀ j : Fin m, z ≤ j.val → m - L ≤ j.val → o j = some (VQ j) := by
      intro j h1 h2; rw [ho]; simp only [ansQ, if_neg (not_lt.mpr h1), if_neg (not_lt.mpr h2)]; rfl
    have hcases : ∀ j : Fin m, (j.val < z ∧ o j = none) ∨
        (z ≤ j.val ∧ j.val < m - L ∧ o j = some (V0 j)) ∨
        (z ≤ j.val ∧ m - L ≤ j.val ∧ o j = some (VQ j)) := by
      intro j
      by_cases h1 : j.val < z
      · exact Or.inl ⟨h1, hoz j h1⟩
      · push Not at h1
        by_cases h2 : j.val < m - L
        · exact Or.inr (Or.inl ⟨h1, h2, hom j h1 h2⟩)
        · push Not at h2
          exact Or.inr (Or.inr ⟨h1, h2, hol j h1 h2⟩)
    have hnone : (Finset.univ.filter (fun j : Fin m => o j = none)).card ≤ z := by
      have hsub : Finset.univ.filter (fun j : Fin m => o j = none) ⊆
          Finset.univ.filter (fun j : Fin m => j.val < z) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        rcases hcases j with h | h | h
        · exact h.1
        · rw [h.2.2] at hj; cases hj
        · rw [h.2.2] at hj; cases hj
      refine (Finset.card_le_card hsub).trans ?_
      have : (Finset.univ.filter (fun j : Fin m => j.val < z)).card ≤ (Finset.range z).card := by
        apply Finset.card_le_card_of_injOn (fun j => j.val)
        · intro j hj; simp at hj ⊢; exact hj
        · intro a _ b _ h; exact Fin.ext h
      simpa using this
    have hlast : (Finset.univ.filter (fun j : Fin m => m - L ≤ j.val)).card ≤ L := by
      have : (Finset.univ.filter (fun j : Fin m => m - L ≤ j.val)).card ≤
          (Finset.Ico (m - L) m).card := by
        apply Finset.card_le_card_of_injOn (fun j => j.val)
        · intro j hj
          rw [Finset.mem_coe, Finset.mem_Ico]
          rw [Finset.mem_coe, Finset.mem_filter] at hj
          exact ⟨hj.2, j.isLt⟩
        · intro a _ b _ h; exact Fin.ext h
      rw [Nat.card_Ico] at this; omega
    -- scenario 0
    have hn0 : noisyP m e high low z V0 o := by
      refine ⟨hnone, ?_, ?_, ?_⟩
      · refine le_trans ?_ (hlast.trans (min_le_left _ _))
        apply Finset.card_le_card
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        rcases hcases j with h | h | h
        · exact absurd h.2 hj.1
        · exact absurd h.2.2 hj.2
        · exact h.2.1
      · apply le_trans _ (Nat.zero_le _)
        apply le_of_eq
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _ ⟨b, hb, hlt'⟩
        rcases hcases j with h | h | h
        · rw [h.2] at hb; cases hb
        · rw [h.2.2] at hb; cases hb; exact absurd hlt' (lt_irrefl _)
        · rw [h.2.2] at hb; cases hb; exact absurd hlt' (not_lt.mpr (hle j))
      · refine le_trans ?_ (hlast.trans (min_le_right _ _))
        apply Finset.card_le_card
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        obtain ⟨b, hb, hlt'⟩ := hj
        rcases hcases j with h | h | h
        · rw [h.2] at hb; cases hb
        · rw [h.2.2] at hb; cases hb; exact absurd hlt' (lt_irrefl _)
        · exact h.2.1
    -- wrong positions in scenario Q
    have hwrongQ : Finset.univ.filter (fun j : Fin m => o j ≠ none ∧ o j ≠ some (VQ j)) ⊆
        (Finset.univ.filter (fun j' : Fin k => ∃ v, pat (f j' v) (anchor j' v) Q)).image
          (fun j' : Fin k => (⟨z + j'.val, by omega⟩ : Fin m)) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rcases hcases j with h | ⟨hz, hm', hoj⟩ | h
      · exact absurd h.2 hj.1
      · have hne : V0 j ≠ VQ j := fun h => hj.2 (by rw [hoj, h])
        have hjk : j.val - z < k := by omega
        let j' : Fin k := ⟨j.val - z, hjk⟩
        have hmid : mid j' = hist m o j := by
          rw [hho]
          simp only [mid, j']
          rw [hbuild Q _ hm'.le]
          congr 1; omega
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨j', ?_, ?_⟩
        · apply g4 j' Q hQ
          refine ⟨VQ j, ?_, ?_⟩
          · rw [hmid]; exact (hexQ j _).mpr le_rfl
          · rw [hmid, hex0 j]
            have := hle j
            omega
        · apply Fin.ext; simp only [j']; omega
      · exact absurd h.2.2 hj.2
    have hnQ : noisyP m e high low z VQ o := by
      have hw : (Finset.univ.filter (fun j : Fin m => o j ≠ none ∧ o j ≠ some (VQ j))).card ≤ Hh :=
        (Finset.card_le_card hwrongQ).trans (Finset.card_image_le.trans (by omega))
      refine ⟨hnone, hw.trans (min_le_left _ _), ?_, ?_⟩
      · refine le_trans (Finset.card_le_card ?_) (hw.trans (min_le_right _ _))
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        obtain ⟨b, hb, hlt'⟩ := hj
        rw [hb]
        refine ⟨by simp, ?_⟩
        intro h
        simp only [Option.some.injEq] at h
        omega
      · apply le_trans _ (Nat.zero_le _)
        apply le_of_eq
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _ ⟨b, hb, hlt'⟩
        rcases hcases j with h | h | h
        · rw [h.2] at hb; cases hb
        · rw [h.2.2] at hb; cases hb; exact absurd hlt' (not_lt.mpr (hle j))
        · rw [h.2.2] at hb; cases hb; exact absurd hlt' (lt_irrefl _)
    have r0 := (hdec q (A0 p q) ∅ hF o V0 hex0 hn0 0).mpr (safe_A0 p q hqp)
    have rQ := (hdec q (AQ p q Q) ∅ hF o VQ hexQ hnQ 0).mp r0
    exact notsafe_AQ p q hq hqp Q hQ rQ
  obtain ⟨X0, _, _, hX0⟩ := Finset.exists_subsuperset_card_eq (Finset.empty_subset
    (Finset.univ : Finset (Fin p))) (Nat.zero_le q) (by simpa using hqp)
  have hkpos : 0 < k := by
    have := hclaim X0 hX0
    have h2 := Finset.card_le_univ (Finset.univ.filter (fun j => ∃ v, pat (f j v) (anchor j v) X0))
    simp at h2
    omega
  refine ⟨k, by omega, shore, f, anchor, g1, g2, g3, hclaim⟩


/-! ## lattice of min covers and groups of a host -/

def isMin {n : Nat} (G : Finset (Fin n × Fin n)) (w : Fin n → Nat) (C : Finset (Fin n)) : Prop :=
  hit G C ∧ ∀ C', hit G C' → C.sum w ≤ C'.sum w

theorem opMJ_union {p : Nat} (T X Y : Finset (Fin p)) : opM T X Y ∪ opJ T X Y = X ∪ Y := by
  ext i; simp only [opM, opJ, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto

theorem opMJ_inter {p : Nat} (T X Y : Finset (Fin p)) : opM T X Y ∩ opJ T X Y = X ∩ Y := by
  ext i; simp only [opM, opJ, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto

theorem opMJ_card {p : Nat} (T X Y : Finset (Fin p)) :
    (opM T X Y).card + (opJ T X Y).card = X.card + Y.card := by
  rw [← Finset.card_union_add_card_inter, ← Finset.card_union_add_card_inter X, opMJ_union,
    opMJ_inter]

theorem lattice_step {p q n : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (D S : Finset (Fin n))
    (hDS : ∀ edge ∈ G, edge.1 ∉ D → edge.2 ∉ D → (edge.1 ∈ S ↔ edge.2 ∉ S))
    (hglob : ∀ C, isMin G w C → q ≤ (miss s C).card)
    (C C' : Finset (Fin n)) (hC : isMin G w C) (hC' : isMin G w C') (hD : C ∩ D = C' ∩ D)
    (hX : (miss s C).card = q) (hY : (miss s C').card = q) :
    isMin G w ((C ∩ C') ∪ ((C ∪ C') ∩ S)) ∧ ((C ∩ C') ∪ ((C ∪ C') ∩ S)) ∩ D = C ∩ D ∧
      miss s ((C ∩ C') ∪ ((C ∪ C') ∩ S)) =
        opM (Finset.univ.filter (fun i => s i ∈ S)) (miss s C) (miss s C') ∧
      (opM (Finset.univ.filter (fun i => s i ∈ S)) (miss s C) (miss s C')).card = q := by
  set J := (C ∩ C') ∪ ((C ∪ C') ∩ S) with hJ
  set M := (C ∩ C') ∪ ((C ∪ C') \ S) with hM
  set T := Finset.univ.filter (fun i => s i ∈ S) with hT
  have hDmem : ∀ x ∈ D, (x ∈ C ↔ x ∈ C') := by
    intro x hx
    constructor
    · intro h
      have : x ∈ C ∩ D := Finset.mem_inter.mpr ⟨h, hx⟩
      rw [hD] at this; exact (Finset.mem_inter.mp this).1
    · intro h
      have : x ∈ C' ∩ D := Finset.mem_inter.mpr ⟨h, hx⟩
      rw [← hD] at this; exact (Finset.mem_inter.mp this).1
  have hitJM : hit G J ∧ hit G M := by
    constructor
    all_goals
      intro e he
      have h1 := hC.1 e he
      have h2 := hC'.1 e he
      simp only [hJ, hM, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases ha : e.1 ∈ D
      · have := hDmem _ ha
        tauto
      · by_cases hb : e.2 ∈ D
        · have := hDmem _ hb
          tauto
        · have := hDS e he ha hb
          tauto
  have hunion : J ∪ M = C ∪ C' := by
    ext x; simp only [hJ, hM, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hinter : J ∩ M = C ∩ C' := by
    ext x; simp only [hJ, hM, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hw : J.sum w + M.sum w = C.sum w + C'.sum w := by
    rw [← Finset.sum_union_inter, hunion, hinter, Finset.sum_union_inter]
  have hJmin : J.sum w = C.sum w := by
    have := hC.2 J hitJM.1
    have := hC.2 M hitJM.2
    have := hC'.2 C hC.1
    have := hC.2 C' hC'.1
    omega
  have hMmin : M.sum w = C.sum w := by
    have := hC.2 J hitJM.1
    have := hC.2 M hitJM.2
    have := hC'.2 C hC.1
    have := hC.2 C' hC'.1
    omega
  have hJisMin : isMin G w J := ⟨hitJM.1, fun C'' h => hJmin ▸ hC.2 C'' h⟩
  have hMisMin : isMin G w M := ⟨hitJM.2, fun C'' h => hMmin ▸ hC.2 C'' h⟩
  have hmissJ : miss s J = opM T (miss s C) (miss s C') := by
    ext i
    simp only [miss, opM, hJ, hT, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hmissM : miss s M = opJ T (miss s C) (miss s C') := by
    ext i
    simp only [miss, opJ, hM, hT, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hcardsum : (opM T (miss s C) (miss s C')).card + (opJ T (miss s C) (miss s C')).card =
      (miss s C).card + (miss s C').card := by
    exact opMJ_card _ _ _
  have g1 := hglob J hJisMin
  have g2 := hglob M hMisMin
  rw [hmissJ] at g1
  rw [hmissM] at g2
  refine ⟨hJisMin, ?_, hmissJ, by omega⟩
  ext x
  simp only [hJ, Finset.mem_union, Finset.mem_inter]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact ⟨h1.1, h2⟩
    · have := hDmem x h2
      tauto
  · rintro ⟨h1, h2⟩
    have := hDmem x h2
    exact ⟨Or.inl ⟨h1, this.mp h1⟩, h2⟩

noncomputable def Fam {p q n : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n) (w : Fin n → Nat)
    (D U : Finset (Fin n)) : Finset (Finset (Fin p)) :=
  Finset.univ.filter (fun X => X.card = q ∧ (∀ C, isMin G w C → q ≤ (miss s C).card) ∧
    ∃ C, isMin G w C ∧ C ∩ D = U ∧ miss s C = X)

theorem host_group {p q n : Nat} (d : Nat) (hq : 0 < q) (hqp : q ≤ p)
    (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (hs : Function.Injective s) (hw : ∀ i, w (s i) = 1) (D S : Finset (Fin n))
    (hDc : D.card ≤ d)
    (hDS : ∀ edge ∈ G, edge.1 ∉ D → edge.2 ∉ D → (edge.1 ∈ S ↔ edge.2 ∉ S)) :
    ∃ (shore : Finset (Fin p)) (f : Fin (2^d) → Fin p → Fin p)
      (anchor : Fin (2^d) → Finset (Fin p)),
      (∀ v, (anchor v).card = q) ∧ (∀ v i, f v (f v i) = i) ∧
      (∀ v i, f v i ≠ i → (i ∈ shore ↔ f v i ∉ shore) ∧ (i ∈ anchor v ↔ f v i ∉ anchor v)) ∧
      ∀ Q : Finset (Fin p), Q.card = q →
        (∃ b, joined p G s w (AQ p q Q) ∅ b ∧ ¬ joined p G s w (A0 p q) ∅ b) →
        ∃ v, pat (f v) (anchor v) Q := by
  set T := Finset.univ.filter (fun i => s i ∈ S) with hT
  let Ul := D.powerset.toList
  let U : Fin (2^d) → Finset (Fin n) := fun v =>
    if h : v.val < Ul.length then Ul.get ⟨v.val, h⟩ else ∅
  obtain ⟨X0, _, _, hX0⟩ := Finset.exists_subsuperset_card_eq (Finset.empty_subset
    (Finset.univ : Finset (Fin p))) (Nat.zero_le q) (by simpa using hqp)
  have hex : ∀ v : Fin (2^d), ∃ (f : Fin p → Fin p) (anchor : Finset (Fin p)),
      anchor.card = q ∧ (∀ i, f (f i) = i) ∧
      (∀ i, f i ≠ i → (i ∈ T ↔ f i ∉ T) ∧ (i ∈ anchor ↔ f i ∉ anchor)) ∧
      ∀ X ∈ Fam (q := q) G s w D (U v), pat f anchor X := by
    intro v
    by_cases hne : (Fam (q := q) G s w D (U v)).Nonempty
    · apply pair_lemma T _ hne
      · intro X hX
        exact (Finset.mem_filter.mp hX).2.1
      · intro X hX Y hY
        simp only [Fam, Finset.mem_filter, Finset.mem_univ, true_and] at hX hY ⊢
        obtain ⟨hXc, hglob, C, hC, hCD, hCX⟩ := hX
        obtain ⟨hYc, _, C', hC', hCD', hCY⟩ := hY
        subst hCX hCY
        have := lattice_step G s w D S hDS hglob C C' hC hC' (hCD.trans hCD'.symm) hXc hYc
        obtain ⟨h1, h2, h3, h4⟩ := this
        exact ⟨h4, hglob, _, h1, h2.trans hCD, h3⟩
    · refine ⟨id, X0, hX0, fun i => rfl, fun i h => absurd rfl h, ?_⟩
      intro X hX
      exact absurd ⟨X, hX⟩ hne
  choose f anchor h1 h2 h3 h4 using hex
  refine ⟨T, f, anchor, h1, h2, h3, ?_⟩
  intro Q hQ ⟨b, hb, hnb⟩
  obtain ⟨C, hC, hCmin, hCQ, hglob⟩ := detect hq G s w hs hw Q hQ b hb hnb
  have hCD : C ∩ D ∈ Ul := by
    rw [Finset.mem_toList, Finset.mem_powerset]
    exact Finset.inter_subset_right
  obtain ⟨idx, hidx⟩ := List.get_of_mem hCD
  have hlen : Ul.length = 2 ^ D.card := by
    simp only [Ul, Finset.length_toList, Finset.card_powerset]
  have hv : idx.val < 2 ^ d := by
    have : idx.val < 2 ^ D.card := lt_of_lt_of_eq idx.isLt hlen
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) hDc)
  refine ⟨⟨idx.val, hv⟩, h4 _ Q ?_⟩
  simp only [Fam, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨hQ, fun C' hC' => hglob C' hC'.1 (hC'.2 C hC), C, ⟨hC, hCmin⟩, ?_, hCQ⟩
  simp only [U, dif_pos idx.isLt]
  exact hidx.symm


/-! ## probes -/

def A0 (p q : Nat) : Finset (Fin p × Fin q) := Finset.univ

def AQ (p q : Nat) (Q : Finset (Fin p)) : Finset (Fin p × Fin q) :=
  Finset.univ.filter (fun e => e.1 ∉ Q ∨ 0 < e.2.val)

theorem hit_empty {t : Nat} (I : Finset (Fin t)) : hit (∅ : Finset (Fin t × Fin t)) I := by
  intro e he; simp at he

theorem safe_A0 (p q : Nat) (hqp : q ≤ p) : safeAll p q (A0 p q) ∅ 0 := by
  apply imp_safe p q hqp
  intro X hX c hc
  obtain ⟨C, L, I, _, h2, h3, h4⟩ := hc
  by_cases hI : ∃ x, x ∉ I
  · obtain ⟨x, hx⟩ := hI
    have : C = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro i
      rcases h3 (i, x) (by simp [A0]) with h | h
      · exact h
      · exact absurd h hx
    subst this
    simp at h4; omega
  · push Not at hI
    have hIu : I = Finset.univ := Finset.eq_univ_of_forall hI
    have hIc : I.card = q := by simp [hIu]
    have hsub : Finset.univ \ X ⊆ C ∪ L := by
      intro i hi
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hi
      exact Finset.mem_union.mpr (h2 i hi)
    have h5 := Finset.card_le_card hsub
    have h6 := Finset.card_union_le C L
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ X)] at h5
    simp at h5
    omega

theorem notsafe_AQ (p q : Nat) (hq : 0 < q) (hqp : q ≤ p) (Q : Finset (Fin p))
    (hQ : Q.card = q) : ¬ safeAll p q (AQ p q Q) ∅ 0 := by
  intro hs
  have hm : mr p Q (AQ p q Q) ∅ (p - 1) := by
    refine ⟨Finset.univ \ Q, ∅, Finset.univ.erase ⟨0, hq⟩, hit_empty _, ?_, ?_, ?_⟩
    · intro i hi; left; simp [hi]
    · intro e he
      simp only [AQ, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rcases he with h | h
      · left; simp [h]
      · right
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        intro h'
        rw [h'] at h
        simp at h
    · rw [Finset.card_sdiff_of_subset (Finset.subset_univ Q)]
      simp [Finset.card_erase_of_mem, hQ]
      omega
  have := safe_imp p q _ _ 0 hs Q hQ.le _ hm
  omega

theorem joined_mono_A {p n t : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (A A' : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t))
    (hA : A' ⊆ A) (b : Nat) (h : joined p G s w A F b) : joined p G s w A' F b := by
  obtain ⟨C, I, h1, h2, h3, h4⟩ := h
  exact ⟨C, I, h1, h2, fun e he => h3 e (hA he), h4⟩

theorem AQ_sub (p q : Nat) (Q : Finset (Fin p)) : AQ p q Q ⊆ A0 p q := by
  intro e _; simp [A0]

/-- missing ports of a vertex set -/
def miss {p n : Nat} (s : Fin p → Fin n) (C : Finset (Fin n)) : Finset (Fin p) :=
  Finset.univ.filter (fun i => s i ∉ C)

theorem detect {p q n : Nat} (hq : 0 < q) (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (hs : Function.Injective s) (hw : ∀ i, w (s i) = 1)
    (Q : Finset (Fin p)) (hQ : Q.card = q) (b : Nat)
    (hb : joined p G s w (AQ p q Q) ∅ b) (hnb : ¬ joined p G s w (A0 p q) ∅ b) :
    ∃ C, hit G C ∧ (∀ C', hit G C' → C.sum w ≤ C'.sum w) ∧ miss s C = Q ∧
      (∀ C', hit G C' → C'.sum w ≤ C.sum w → q ≤ (miss s C').card) := by
  obtain ⟨C, I, hC, _, hA, hcost⟩ := hb
  have hx0 : ∃ x, x ∉ I := by
    by_contra hcon
    push Not at hcon
    exact hnb ⟨C, I, hC, hit_empty _, fun e _ => Or.inr (hcon e.2), hcost⟩
  obtain ⟨x0, hx0⟩ := hx0
  have hZQ : miss s C ⊆ Q := by
    intro i hi
    simp only [miss, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_contra hiQ
    rcases hA (i, x0) (by simp [AQ, hiQ]) with h | h
    · exact hi h
    · exact hx0 h
  have hZne : (miss s C).Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty] at hcon
    apply hnb
    refine ⟨C, I, hC, hit_empty _, ?_, hcost⟩
    intro e _
    left
    by_contra h
    have : e.1 ∈ miss s C := by simp [miss, h]
    rw [hcon] at this; simp at this
  obtain ⟨i0, hi0⟩ := hZne
  have hIq : q - 1 ≤ I.card := by
    have hsub : Finset.univ.erase (⟨0, hq⟩ : Fin q) ⊆ I := by
      intro x hx
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
      have hi0' : s i0 ∉ C := by simpa [miss] using hi0
      have hpos : 0 < x.val := by
        rcases Nat.eq_zero_or_pos x.val with h | h
        · exact absurd (Fin.ext h) hx
        · exact h
      rcases hA (i0, x) (by simp [AQ, hpos]) with h | h
      · exact absurd h hi0'
      · exact h
    have := Finset.card_le_card hsub
    simp [Finset.card_erase_of_mem] at this
    omega
  have hmin : ∀ C', hit G C' → C.sum w ≤ C'.sum w := by
    intro C' hC'
    by_contra hlt
    push Not at hlt
    apply hnb
    refine ⟨C', Finset.univ, hC', hit_empty _, fun e _ => Or.inr (Finset.mem_univ _), ?_⟩
    simp
    omega
  have hmiss : ∀ C', hit G C' → C'.sum w ≤ C.sum w → q ≤ (miss s C').card := by
    intro C' hC' hle
    by_contra hlt
    push Not at hlt
    apply hnb
    refine ⟨C' ∪ (miss s C').image s, ∅, ?_, hit_empty _, ?_, ?_⟩
    · intro e he
      rcases hC' e he with h | h
      · exact Or.inl (Finset.mem_union_left _ h)
      · exact Or.inr (Finset.mem_union_left _ h)
    · intro e _
      left
      by_cases h : s e.1 ∈ C'
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by simp [miss, h]))
    · have h1 := sum_union_le C' ((miss s C').image s) w
      rw [sum_ports s w hs hw] at h1
      simp
      omega
  refine ⟨C, hC, hmin, ?_, hmiss⟩
  apply Finset.eq_of_subset_of_card_le hZQ
  rw [hQ]
  exact hmiss C hC le_rfl

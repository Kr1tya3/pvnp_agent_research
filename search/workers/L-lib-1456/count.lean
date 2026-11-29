
section Count

variable {k : ℕ}

abbrev Lf (k : ℕ) := Finset (Finset (Fin k)) × Finset (Finset (Fin k)) × Fin k

def Dir (l : Lf k) : Prop := ∀ a ∈ l.1, ∀ j, j ∉ a → insert j a ∈ l.2.1 → j = l.2.2

def Cov (A B : Finset (Finset (Fin k))) (L : List (Lf k)) : Prop :=
  ∀ a ∈ A, ∀ j, j ∉ a → insert j a ∈ B → ∃ l ∈ L, a ∈ l.1 ∧ insert j a ∈ l.2.1

def area (l : Lf k) : ℕ := l.1.card * l.2.1.card

def Good (t : ℕ) (A B : Finset (Finset (Fin k))) : Prop :=
  ∃ L : List (Lf k), L.length ≤ 2^t ∧ (∀ l ∈ L, Dir l) ∧ Cov A B L ∧ (L.map area).sum ≤ A.card * B.card

def edges (l : Lf k) : Finset (Finset (Fin k) × Fin k) :=
  (l.1 ×ˢ (Finset.univ : Finset (Fin k))).filter (fun x => x.2 ∉ x.1 ∧ insert x.2 x.1 ∈ l.2.1)

theorem edges_le_left (l : Lf k) (h : Dir l) : (edges l).card ≤ l.1.card := by
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro x hx
    have hx' := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
    exact (Finset.mem_product.1 hx'.1).1
  · intro x hx y hy hxy
    simp only [edges, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_product] at hx hy
    have e1 := h x.1 hx.1.1 x.2 hx.2.1 hx.2.2
    have e2 := h y.1 hy.1.1 y.2 hy.2.1 hy.2.2
    exact Prod.ext hxy (e1.trans e2.symm)

theorem edges_le_right (l : Lf k) (h : Dir l) : (edges l).card ≤ l.2.1.card := by
  apply Finset.card_le_card_of_injOn (fun x => insert x.2 x.1)
  · intro x hx
    have hx' := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
    exact hx'.2.2
  · intro x hx y hy hxy
    simp only [edges, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_product] at hx hy
    have e1 := h x.1 hx.1.1 x.2 hx.2.1 hx.2.2
    have e2 := h y.1 hy.1.1 y.2 hy.2.1 hy.2.2
    have h2 : x.2 = y.2 := e1.trans e2.symm
    have h1 : x.1 = y.1 := by
      have := congrArg (fun s => Finset.erase s x.2) hxy
      simp only at this
      rw [Finset.erase_insert hx.2.1, h2, Finset.erase_insert hy.2.1] at this
      exact this
    exact Prod.ext h1 h2

theorem edges_sq (l : Lf k) (h : Dir l) : (edges l).card ^ 2 ≤ area l := by
  rw [sq]
  exact Nat.mul_le_mul (edges_le_left l h) (edges_le_right l h)

theorem card_le_list_sum {β γ : Type} [DecidableEq β] (L : List γ) (F : γ → Finset β) :
    ∀ s : Finset β, (∀ x ∈ s, ∃ l ∈ L, x ∈ F l) → s.card ≤ (L.map (fun l => (F l).card)).sum := by
  induction L with
  | nil =>
    intro s hs
    have : s = ∅ := Finset.eq_empty_of_forall_notMem (fun x hx => by
      obtain ⟨l, hl, _⟩ := hs x hx
      simp at hl)
    simp [this]
  | cons l L ih =>
    intro s hs
    have e := Finset.card_filter_add_card_filter_not (s := s) (fun x => x ∈ F l)
    have a1 : (s.filter (fun x => x ∈ F l)).card ≤ (F l).card :=
      Finset.card_le_card (fun x hx => (Finset.mem_filter.1 hx).2)
    have a2 := ih (s.filter (fun x => x ∉ F l)) (fun x hx => by
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
      obtain ⟨l', hl', hx'⟩ := hs x hx1
      rcases List.mem_cons.1 hl' with rfl | hl'
      · exact absurd hx' hx2
      · exact ⟨l', hl', hx'⟩)
    simp only [List.map_cons, List.sum_cons]
    omega

theorem numeric (N P E m c0 : ℕ) (e : Fin N → ℕ) (dir : Fin N → Fin k) (W : Finset (Fin k))
    (hN : N ≤ P) (h2 : P * (∑ i, e i ^ 2) ≤ E ^ 2) (hE : E = m * c0) (hc0 : 0 < c0) (hm : 0 < m)
    (hW : W.card = m) (hdirj : ∀ j ∈ W, c0 ≤ ∑ i, if dir i = j then e i else 0)
    (hS1 : E ≤ ∑ i, e i) (hndvd : ¬ m ∣ P) : False := by
  have key : ∀ i, P * e i = E := by
    have hsq : ∑ i, (((P : ℤ) * e i - E) ^ 2) =
        (P : ℤ)^2 * (∑ i, ((e i : ℤ) ^ 2)) - 2 * P * E * (∑ i, (e i : ℤ)) + N * (E : ℤ)^2 := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      congr 1
      congr 1
      · apply Finset.sum_congr rfl; intro i _; ring
      · apply Finset.sum_congr rfl; intro i _; ring
    have h2' : (P : ℤ) * (∑ i, ((e i : ℤ) ^ 2)) ≤ (E : ℤ) ^ 2 := by exact_mod_cast h2
    have hS1' : (E : ℤ) ≤ ∑ i, (e i : ℤ) := by exact_mod_cast hS1
    have hN' : (N : ℤ) ≤ P := by exact_mod_cast hN
    have hP0 : (0 : ℤ) ≤ P := by positivity
    have hE0 : (0 : ℤ) ≤ E := by positivity
    have hle : ∑ i, (((P : ℤ) * e i - E) ^ 2) ≤ 0 := by
      rw [hsq]
      have t1 : (P : ℤ)^2 * (∑ i, ((e i : ℤ) ^ 2)) ≤ P * E^2 := by
        have := mul_le_mul_of_nonneg_left h2' hP0
        nlinarith
      have t2 : 2 * (P : ℤ) * E * E ≤ 2 * P * E * (∑ i, (e i : ℤ)) := by
        have : (0:ℤ) ≤ 2 * P * E := by positivity
        exact mul_le_mul_of_nonneg_left hS1' this
      have t3 : (N : ℤ) * E^2 ≤ P * E^2 := mul_le_mul_of_nonneg_right hN' (by positivity)
      nlinarith
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (((P : ℤ) * e i - E)))).1
      (le_antisymm hle (Finset.sum_nonneg (fun i _ => sq_nonneg _)))
    intro i
    have := hz i (Finset.mem_univ _)
    have : ((P : ℤ) * e i - E) = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    have : (P : ℤ) * e i = E := by linarith
    exact_mod_cast this
  have hNj : ∀ j ∈ W, P + 1 ≤ (Finset.univ.filter (fun i => dir i = j)).card * m := by
    intro j hj
    have h1 := hdirj j hj
    have h3 : P * c0 ≤ (Finset.univ.filter (fun i => dir i = j)).card * m * c0 := by
      calc P * c0 ≤ P * ∑ i, (if dir i = j then e i else 0) := Nat.mul_le_mul_left _ h1
        _ = ∑ i, (if dir i = j then E else 0) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          split_ifs
          · exact key i
          · simp
        _ = (Finset.univ.filter (fun i => dir i = j)).card * m * c0 := by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, hE]
          ring
    have h4 : P ≤ (Finset.univ.filter (fun i => dir i = j)).card * m :=
      Nat.le_of_mul_le_mul_right h3 hc0
    rcases Nat.lt_or_ge P ((Finset.univ.filter (fun i => dir i = j)).card * m) with h5 | h5
    · omega
    · exfalso
      apply hndvd
      exact ⟨(Finset.univ.filter (fun i => dir i = j)).card, by
        have : P = (Finset.univ.filter (fun i => dir i = j)).card * m := le_antisymm h4 h5
        rw [this]; ring⟩
  have hsumN : ∑ j ∈ W, (Finset.univ.filter (fun i => dir i = j)).card ≤ N := by
    have : ∑ j ∈ W, (Finset.univ.filter (fun i => dir i = j)).card =
        (Finset.univ.filter (fun i => dir i ∈ W)).card := by
      rw [Finset.card_eq_sum_ones (Finset.univ.filter (fun i => dir i ∈ W))]
      rw [Finset.sum_filter]
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_ite_eq]
    rw [this]
    calc _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = N := by simp
  have hlow : W.card * (P + 1) ≤ ∑ j ∈ W, (Finset.univ.filter (fun i => dir i = j)).card * m := by
    rw [mul_comm]
    have := Finset.sum_le_sum (s := W) (fun j hj => hNj j hj)
    simpa [Finset.sum_const, mul_comm] using this
  rw [← Finset.sum_mul] at hlow
  rw [hW] at hlow
  have : m * (P + 1) ≤ N * m := le_trans hlow (Nat.mul_le_mul_right _ hsumN)
  nlinarith

end Count

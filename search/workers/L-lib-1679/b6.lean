
/-! ## the gadget host for one group -/

abbrev Vt (p d : Nat) := Fin p ⊕ (Fin d × Fin 3) ⊕ (Fin (2^d) × Fin p × Fin 2)

def port {p d : Nat} (i : Fin p) : Vt p d := Sum.inl i
def sel {p d : Nat} (k : Fin d) (c : Fin 3) : Vt p d := Sum.inr (Sum.inl (k, c))
def gad {p d : Nat} (v : Fin (2^d)) (i : Fin p) (c : Fin 2) : Vt p d := Sum.inr (Sum.inr (v, i, c))

def pl {p d : Nat} (shore : Finset (Fin p)) (f : Fin (2^d) → Fin p → Fin p) (v : Fin (2^d))
    (i : Fin p) : Prop := f v i ≠ i ∧ i ∈ shore

def gS {p d : Nat} (shore : Finset (Fin p)) (f : Fin (2^d) → Fin p → Fin p) (v : Fin (2^d))
    (i : Fin p) (c : Fin 2) : Prop := c = 1 ∨ (¬ pl shore f v i ∧ i ∉ shore)

noncomputable def bitsOf {d : Nat} (v : Fin (2^d)) : Fin d → Fin 2 := finFunctionFinEquiv.symm v

noncomputable def sw {p d : Nat} (shore : Finset (Fin p)) (f : Fin (2^d) → Fin p → Fin p)
    (v : Fin (2^d)) (i : Fin p) (c : Fin 2) (k : Fin d) : Vt p d :=
  if bitsOf v k = 1 then sel k 0 else sel k (if gS shore f v i c then 1 else 2)

def adj {p d : Nat} (shore : Finset (Fin p)) (f : Fin (2^d) → Fin p → Fin p)
    (anchor : Fin (2^d) → Finset (Fin p)) (a b : Vt p d) : Prop :=
  (∃ v i, pl shore f v i ∧ a = port i ∧ b = gad v i 0) ∨
  (∃ v i, pl shore f v i ∧ a = gad v i 0 ∧ b = gad v i 1) ∨
  (∃ v i, pl shore f v i ∧ a = gad v i 1 ∧ b = port (f v i)) ∨
  (∃ v i, f v i = i ∧ i ∉ anchor v ∧ a = port i ∧ b = gad v i 0) ∨
  (∃ k c, c ≠ 0 ∧ a = sel k 0 ∧ b = sel k c) ∨
  (∃ v i c k, a = gad v i c ∧ b = sw shore f v i c k)

noncomputable def wt {p d : Nat} (shore : Finset (Fin p)) (f : Fin (2^d) → Fin p → Fin p)
    (W : Nat) : Vt p d → Nat
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl (_, c)) => if c = 0 then 2 * W else W
  | Sum.inr (Sum.inr (v, i, c)) => if c = 0 then 1 else if pl shore f v i then 1 else 0

def hitA {α : Type*} (R : α → α → Prop) (C : Finset α) : Prop := ∀ a b, R a b → a ∈ C ∨ b ∈ C

def joinedA (p : Nat) {α : Type*} {t : Nat} (R : α → α → Prop) (s : Fin p → α) (w : α → Nat)
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (b : Nat) : Prop :=
  ∃ (C : Finset α) (I : Finset (Fin t)), hitA R C ∧ hit F I ∧
    (∀ e ∈ A, s e.1 ∈ C ∨ e.2 ∈ I) ∧ C.sum w + I.card ≤ b

noncomputable def off {p d : Nat} (shore : Finset (Fin p)) (f : Fin (2^d) → Fin p → Fin p)
    (v : Fin (2^d)) : Nat :=
  ∑ i : Fin p, (1 + if pl shore f v i then 1 else 0)

noncomputable def Wb (p d : Nat) : Nat := 2^d * (2 * p) + 1

noncomputable def Kc {p d : Nat} (shore : Finset (Fin p)) (f : Fin (2^d) → Fin p → Fin p) : Nat :=
  2 * Wb p d * d + (∑ v : Fin (2^d), off shore f v) - p

theorem off_le {p d : Nat} (shore : Finset (Fin p)) (f : Fin (2^d) → Fin p → Fin p)
    (v : Fin (2^d)) : off shore f v ≤ 2 * p := by
  unfold off
  calc ∑ i : Fin p, (1 + if pl shore f v i then 1 else 0) ≤ ∑ _i : Fin p, 2 := by
        apply Finset.sum_le_sum; intro i _; split_ifs <;> omega
    _ = 2 * p := by simp [mul_comm]

theorem off_ge {p d : Nat} (shore : Finset (Fin p)) (f : Fin (2^d) → Fin p → Fin p)
    (v : Fin (2^d)) : off shore f v = p + ∑ i : Fin p, (if pl shore f v i then 1 else 0) := by
  unfold off
  rw [Finset.sum_add_distrib]
  simp

theorem sum_off_le {p d : Nat} (shore : Finset (Fin p)) (f : Fin (2^d) → Fin p → Fin p) :
    ∑ v : Fin (2^d), off shore f v ≤ 2^d * (2 * p) := by
  calc ∑ v : Fin (2^d), off shore f v ≤ ∑ _v : Fin (2^d), 2 * p :=
        Finset.sum_le_sum (fun v _ => off_le shore f v)
    _ = 2^d * (2 * p) := by simp

theorem sum_decomp {p d : Nat} (w : Vt p d → Nat) (C : Finset (Vt p d)) :
    C.sum w = (∑ i : Fin p, if port i ∈ C then w (port i) else 0) +
      (∑ k : Fin d, ∑ c : Fin 3, if sel k c ∈ C then w (sel k c) else 0) +
      (∑ v : Fin (2^d), ∑ i : Fin p, ∑ c : Fin 2,
        if gad v i c ∈ C then w (gad v i c) else 0) := by
  have h1 : C.sum w = ∑ a : Vt p d, if a ∈ C then w a else 0 := by
    rw [Finset.sum_ite_mem]; simp
  rw [h1, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type, add_assoc]
  congr 1
  congr 1
  apply Finset.sum_congr rfl; intro v _
  rw [Fintype.sum_prod_type]
  rfl

theorem pat_self {p : Nat} (f : Fin p → Fin p) (anchor : Finset (Fin p))
    (h : ∀ i, f i ≠ i → (i ∈ anchor ↔ f i ∉ anchor)) : pat f anchor anchor := by
  intro i
  split_ifs with hi
  · exact Iff.rfl
  · exact h i hi

theorem pat_card {p q : Nat} (f : Fin p → Fin p) (anchor X : Finset (Fin p))
    (hf : ∀ i, f (f i) = i)
    (ha : ∀ i, f i ≠ i → (i ∈ anchor ↔ f i ∉ anchor)) (hq : anchor.card = q)
    (hX : pat f anchor X) : X.card ≤ q := by
  rw [← hq]
  apply Finset.card_le_card_of_injOn (fun i => if i ∈ anchor then i else f i)
  · intro i hi
    simp only [Finset.mem_coe] at hi ⊢
    split_ifs with h
    · exact h
    · have hx := hX i
      by_cases hfi : f i = i
      · rw [if_pos hfi] at hx; exact absurd (hx.mp hi) h
      · exact (not_not.mp (fun h' => h ((ha i hfi).mpr h')))
  · intro i hi j hj hij
    simp only [Finset.mem_coe] at hi hj
    simp only at hij
    split_ifs at hij with h1 h2 h2
    · exact hij
    · -- i in anchor, j not: i = f j
      exfalso
      have hfj : f j ≠ j := by
        intro h; rw [h] at hij; subst hij; exact h2 h1
      have hx := hX j
      rw [if_neg hfj] at hx
      rw [← hij] at hx
      exact (hx.mp hj) hi
    · exfalso
      have hfi : f i ≠ i := by
        intro h; rw [h] at hij; subst hij; exact h1 h2
      have hx := hX i
      rw [if_neg hfi] at hx
      rw [hij] at hx
      exact (hx.mp hi) hj
    · have := congrArg f hij
      rwa [hf, hf] at this

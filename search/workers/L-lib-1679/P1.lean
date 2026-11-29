import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1679
open Classical

def hit {n : Nat} (G : Finset (Fin n × Fin n)) (C : Finset (Fin n)) : Prop :=
  ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C

def joined (p : Nat) {n t : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (b : Nat) : Prop :=
  ∃ C I, hit G C ∧ hit F I ∧ (∀ e ∈ A, s e.1 ∈ C ∨ e.2 ∈ I) ∧ C.sum w + I.card ≤ b

def ideal (p q : Nat) {n : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (b : Nat) : Prop :=
  (∃ C, hit G C ∧ (∀ i, s i ∈ C) ∧ C.sum w ≤ b) ∨ (∃ C, hit G C ∧ C.sum w + q ≤ b)

def elig (p : Nat) {n : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) : Prop :=
  (∀ e ∈ G, e.1 < e.2) ∧ Function.Injective s ∧ ∀ i, w (s i) = 1

def safeAll (p q : Nat) {t : Nat} (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t))
    (r : Nat) : Prop :=
  ∀ (h : Nat) (H : Finset (Fin h × Fin h)) (ports : Fin p → Fin h) (c : Fin h → Nat),
    elig p H ports c → ∀ b, joined p H ports c A F b → ideal p q H ports c (b + r)

def mr (p : Nat) {t : Nat} (X : Finset (Fin p)) (A : Finset (Fin p × Fin t))
    (F : Finset (Fin t × Fin t)) (c : Nat) : Prop :=
  ∃ C L : Finset (Fin p), ∃ I : Finset (Fin t), hit F I ∧ (∀ i, i ∉ X → i ∈ C ∨ i ∈ L) ∧
    (∀ e ∈ A, e.1 ∈ C ∨ e.2 ∈ I) ∧ C.card + L.card + I.card ≤ c

theorem sum_union_le {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → Nat) :
    (s ∪ t).sum f ≤ s.sum f + t.sum f := by
  calc (s ∪ t).sum f ≤ (s ∪ t).sum f + (s ∩ t).sum f := Nat.le_add_right _ _
    _ = s.sum f + t.sum f := Finset.sum_union_inter

theorem sum_ports {p n : Nat} (s : Fin p → Fin n) (w : Fin n → Nat) (hs : Function.Injective s)
    (hw : ∀ i, w (s i) = 1) (Z : Finset (Fin p)) : (Z.image s).sum w = Z.card := by
  rw [Finset.sum_image (fun a _ b _ h => hs h)]
  simp [hw]

theorem card_le_sum_ports {p n : Nat} (s : Fin p → Fin n) (w : Fin n → Nat)
    (hs : Function.Injective s) (hw : ∀ i, w (s i) = 1) (C : Finset (Fin n)) :
    (Finset.univ.filter (fun i => s i ∈ C)).card ≤ C.sum w := by
  rw [← sum_ports s w hs hw]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact hi
  · intros; exact Nat.zero_le _

theorem mr_mono (p : Nat) {t : Nat} (X : Finset (Fin p)) (A : Finset (Fin p × Fin t))
    (F : Finset (Fin t × Fin t)) {c c' : Nat} (h : mr p X A F c) (hc : c ≤ c') :
    mr p X A F c' := by
  obtain ⟨C, L, I, h1, h2, h3, h4⟩ := h
  exact ⟨C, L, I, h1, h2, h3, by omega⟩

/-- host forcing ports outside X -/
def hostX (p : Nat) (X : Finset (Fin p)) : Finset (Fin (p + p) × Fin (p + p)) :=
  (Finset.univ.filter (fun i => i ∉ X)).image (fun i => (Fin.castAdd p i, Fin.natAdd p i))

theorem safe_imp (p q : Nat) {t : Nat} (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t))
    (r : Nat) (hs : safeAll p q A F r) (X : Finset (Fin p)) (hX : X.card ≤ q) (c : Nat)
    (hc : mr p X A F c) : p ≤ c + r := by
  have hel : elig p (hostX p X) (Fin.castAdd p) (fun _ => 1) := by
    refine ⟨?_, Fin.castAdd_injective p p, fun _ => rfl⟩
    intro e he
    simp only [hostX, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨i, _, rfl⟩ := he
    simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
    have := i.isLt
    omega
  obtain ⟨C, L, I, h1, h2, h3, h4⟩ := hc
  have hj : joined p (hostX p X) (Fin.castAdd p) (fun _ => 1) A F c := by
    refine ⟨(C ∪ L).image (Fin.castAdd p), I, ?_, h1, ?_, ?_⟩
    · intro e he
      simp only [hostX, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at he
      obtain ⟨i, hi, rfl⟩ := he
      left
      simp only [Finset.mem_image, Finset.mem_union]
      exact ⟨i, h2 i hi, rfl⟩
    · intro e he
      rcases h3 e he with h | h
      · left; simp only [Finset.mem_image, Finset.mem_union]; exact ⟨e.1, Or.inl h, rfl⟩
      · right; exact h
    · have : ((C ∪ L).image (Fin.castAdd p)).sum (fun _ => 1) ≤ C.card + L.card := by
        simp only [Finset.sum_const, smul_eq_mul, mul_one]
        exact (Finset.card_image_le).trans (Finset.card_union_le _ _)
      omega
  rcases hs _ _ _ _ hel c hj with ⟨C', _, hall, hsum⟩ | ⟨C', hhit, hsum⟩
  · have : p ≤ C'.sum (fun _ => 1) := by
      have h := card_le_sum_ports (Fin.castAdd p) (fun _ => 1) (Fin.castAdd_injective p p)
        (fun _ => rfl) C'
      have hf : Finset.univ.filter (fun i => Fin.castAdd p i ∈ C') = Finset.univ :=
        Finset.filter_true_of_mem (fun i _ => hall i)
      rw [hf] at h
      simpa using h
    omega
  · -- C' covers each pair
    have hinj : ((Finset.univ.filter (fun i => i ∉ X)).card) ≤ C'.card := by
      apply Finset.card_le_card_of_injOn
        (fun i => if Fin.castAdd p i ∈ C' then Fin.castAdd p i else Fin.natAdd p i)
      · intro i hi
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi
        have := hhit (Fin.castAdd p i, Fin.natAdd p i) (by
          simp only [hostX, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨i, hi, rfl⟩)
        simp only [Finset.mem_coe]
        split_ifs with h
        · exact h
        · rcases this with h' | h'
          · exact absurd h' h
          · exact h'
      · intro i _ j _ hij
        simp only at hij
        split_ifs at hij with h1 h2 h2
        · exact Fin.castAdd_injective p p hij
        · exfalso
          have := congrArg Fin.val hij
          simp at this; omega
        · exfalso
          have := congrArg Fin.val hij
          simp at this; omega
        · exact Fin.natAdd_injective p p hij
    have hcomp : (Finset.univ.filter (fun i => i ∉ X)).card = p - X.card := by
      rw [Finset.filter_not, Finset.card_sdiff_of_subset (by simp)]
      simp
    have hXp : X.card ≤ p := by
      calc X.card ≤ (Finset.univ : Finset (Fin p)).card := Finset.card_le_univ X
        _ = p := by simp
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
    omega

theorem imp_safe (p q : Nat) (hqp : q ≤ p) {t : Nat} (A : Finset (Fin p × Fin t))
    (F : Finset (Fin t × Fin t)) (r : Nat)
    (hX : ∀ X : Finset (Fin p), X.card = q → ∀ c, mr p X A F c → p ≤ c + r) :
    safeAll p q A F r := by
  intro h H ports w hel b hj
  obtain ⟨_, hinj, hw⟩ := hel
  obtain ⟨C, I, hC, hI, hA, hb⟩ := hj
  set Z := Finset.univ.filter (fun i => ports i ∉ C) with hZ
  set Y := Finset.univ.filter (fun i => ports i ∈ C) with hY
  have hYZ : Y.card + Z.card = p := by
    rw [hY, hZ, Finset.card_filter_add_card_filter_not]; simp
  have hYs : Y.card ≤ C.sum w := card_le_sum_ports ports w hinj hw C
  have hAY : ∀ e ∈ A, e.1 ∈ Y ∨ e.2 ∈ I := by
    intro e he
    rcases hA e he with h | h
    · left; simp [hY, h]
    · right; exact h
  by_cases hz : Z.card ≤ q
  · obtain ⟨X, hZX, _, hXc⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ Z) hz
      (by simpa using hqp)
    have hm : mr p X A F (Y.card + I.card) := by
      refine ⟨Y, ∅, I, hI, ?_, hAY, by simp⟩
      intro i hi
      left
      have : i ∉ Z := fun h => hi (hZX h)
      simpa [hY, hZ] using this
    have := hX X hXc _ hm
    left
    refine ⟨C ∪ Z.image ports, ?_, ?_, ?_⟩
    · intro e he
      rcases hC e he with h | h
      · left; exact Finset.mem_union_left _ h
      · right; exact Finset.mem_union_left _ h
    · intro i
      by_cases hi : ports i ∈ C
      · exact Finset.mem_union_left _ hi
      · apply Finset.mem_union_right
        exact Finset.mem_image_of_mem _ (by simp [hZ, hi])
    · have h1 := sum_union_le C (Z.image ports) w
      rw [sum_ports ports w hinj hw] at h1
      omega
  · push Not at hz
    obtain ⟨X, _, hXZ, hXc⟩ := Finset.exists_subsuperset_card_eq (Finset.empty_subset Z)
      (Nat.zero_le q) hz.le
    have hm : mr p X A F (Y.card + (Z \ X).card + I.card) := by
      refine ⟨Y, Z \ X, I, hI, ?_, hAY, le_refl _⟩
      intro i hi
      by_cases hc : ports i ∈ C
      · left; simp [hY, hc]
      · right
        simp only [Finset.mem_sdiff]
        exact ⟨by simp [hZ, hc], hi⟩
    have := hX X hXc _ hm
    have hsd : (Z \ X).card = Z.card - q := by rw [Finset.card_sdiff_of_subset hXZ, hXc]
    right
    exact ⟨C, hC, by omega⟩

theorem safe_iff (p q : Nat) (hqp : q ≤ p) {t : Nat} (A : Finset (Fin p × Fin t))
    (F : Finset (Fin t × Fin t)) (r : Nat) :
    safeAll p q A F r ↔ ∀ X : Finset (Fin p), X.card ≤ q → ∀ c, mr p X A F c → p ≤ c + r :=
  ⟨fun h X hX c hc => safe_imp p q A F r h X hX c hc,
   fun h => imp_safe p q hqp A F r (fun X hX c hc => h X hX.le c hc)⟩

end PEqualNP.Outside.L_lib_1679

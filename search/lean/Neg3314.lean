import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.Neg_L_meta_3314_aux

open PEqualNP.CircuitLowerBounds

-- one step of wire evaluation
abbrev step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma getD_snoc (l : List Bool) (b : Bool) (i : ℕ) :
    (l ++ [b]).getD i false = if i < l.length then l.getD i false else if i = l.length then b else false := by
  by_cases h : i < l.length
  · rw [ite_eq_left_iff.mpr (fun h' => absurd h h')]; exact List.getD_append _ _ _ _ h
  · by_cases e : i = l.length
    · subst e; simp
    · rw [ite_eq_right_iff.mpr (fun h' => absurd h' h), ite_eq_right_iff.mpr (fun e' => absurd e' e), List.getD_eq_default _ _ (by simp; omega)]

-- AND/OR gates are monotone in the values of the wires they read
lemma op_mono (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (ins : List ℕ)
    (l1 l2 : List Bool) (h : ∀ i, l1.getD i false = true → l2.getD i false = true) :
    op.eval (ins.map fun i => l1.getD i false) = true →
      op.eval (ins.map fun i => l2.getD i false) = true := by
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id]
    intro a x hx; exact h x (a x hx)
  · simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id]
    rintro ⟨x, hx, hv⟩; exact ⟨x, hx, h x hv⟩

lemma fold_mono (gs : List Gate) (hg : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) :
    ∀ l1 l2 : List Bool, l1.length = l2.length →
      (∀ i, l1.getD i false = true → l2.getD i false = true) →
      ∀ i, (gs.foldl step l1).getD i false = true → (gs.foldl step l2).getD i false = true := by
  induction gs with
  | nil => intro l1 l2 _ h; exact h
  | cons g gs ih =>
    intro l1 l2 hl h
    apply ih (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg')) (step l1 g) (step l2 g)
    · simp [hl]
    · intro i
      simp only [step, getD_snoc, hl]
      split_ifs with h1 h2
      · exact h i
      · exact op_mono g.op (hg g List.mem_cons_self) g.inputs l1 l2 h
      · exact id

lemma wires_mono (C : Circuit) (hC : PEqualNP.MetaComplexity.Monotone2 C) (x y : Fin 14 → Bool)
    (hxy : ∀ v, x v = true → y v = true) (i : ℕ) :
    (C.wires (List.ofFn x)).getD i false = true → (C.wires (List.ofFn y)).getD i false = true := by
  apply fold_mono C.gates
  · intro g hg
    have := (hC g hg).1
    simpa using this
  · simp
  · intro j hj
    by_cases hj14 : j < 14
    · rw [List.getD_eq_getElem _ _ (by simpa using hj14)] at hj ⊢
      simp only [List.getElem_ofFn] at hj ⊢
      exact hxy _ hj
    · rw [List.getD_eq_default _ _ (by simp; omega)] at hj
      exact absurd hj (by simp)

end PEqualNP.Outside.Neg_L_meta_3314_aux

open PEqualNP.Outside.Neg_L_meta_3314_aux in
theorem PEqualNP.Outside.Neg_L_meta_3314 : ¬ (∀ (x1 : (Fin (14 : ℕ) → Bool) → Prop), ∃ (x2 : PEqualNP.CircuitLowerBounds.Circuit) (x3 : PEqualNP.CircuitLowerBounds.GateOp) (x4 : ℕ) (x5 : ℕ) (x6 : ℕ × ℕ),   PEqualNP.MetaComplexity.Monotone2 x2 ∧     x2.size ≤ (25 : ℕ) ∧       (14 : ℕ) ≤ x4 ∧         x4 < x5 ∧           x5 < (14 : ℕ) + x2.size ∧             (x3 = PEqualNP.CircuitLowerBounds.GateOp.or ∧ x6 ∈ [((129 : ℕ), (130 : ℕ)), ((129 : ℕ), (260 : ℕ)), ((129 : ℕ), (544 : ℕ))]) ∧               have x7 : ℕ → (Fin (14 : ℕ) → Bool) → Bool := fun (x7 : ℕ) (x8 : Fin (14 : ℕ) → Bool) => (x2.wires (List.ofFn x8)).getD x7 Bool.false;               have x8 : Fin (14 : ℕ) → Bool := fun (x8 : Fin (14 : ℕ)) => x6.1.testBit ↑x8;               have x9 : Fin (14 : ℕ) → Bool := fun (x9 : Fin (14 : ℕ)) => x6.2.testBit ↑x9;               have x10 : (Fin (14 : ℕ) → Bool) → Bool := fun (x10 : Fin (14 : ℕ) → Bool) => x3.eval [x7 x4 x10, x7 x5 x10];               x7 x4 x8 ≠ x7 x5 x8 ∧ x7 x4 x8 = x7 x5 x9 ∧ x7 x5 x8 = x7 x4 x9 ∧ (∀ (x11 : Fin (14 : ℕ) → Bool), Minimal x1 x11 → x3 = PEqualNP.CircuitLowerBounds.GateOp.or ∧ (x11 = x8 ∨ x11 = x9) ∨ x10 x11 = Bool.true) ∧ ∀ (x11 : Fin (14 : ℕ) → Bool), Maximal (fun (x12 : Fin (14 : ℕ) → Bool) => ¬x1 x12) x11 → x3 = PEqualNP.CircuitLowerBounds.GateOp.and ∧ (x11 = x8 ∨ x11 = x9) ∨ x10 x11 = Bool.false) := by
  intro h
  obtain ⟨C, op, a, b, pr, hC, -, -, -, -, ⟨hop, hpr⟩, hne, h1, h2, hmin, -⟩ := h (fun _ => True)
  subst hop
  have bot : Minimal (fun _ : Fin 14 → Bool => True) (fun _ => false) :=
    ⟨trivial, fun y _ _ => fun v => by simp⟩
  have up : ∀ (y : Fin 14 → Bool) (i : ℕ),
      (C.wires (List.ofFn fun _ : Fin 14 => false)).getD i false = true →
        (C.wires (List.ofFn y)).getD i false = true :=
    fun y i hi => wires_mono C hC (fun _ => false) y (by simp) i hi
  rcases hmin _ bot with ⟨-, hb⟩ | hg
  · -- the bottom row is none of the listed rows: bit 0 of 129 is set
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpr
    rcases hpr with rfl | rfl | rfl <;> rcases hb with hb | hb <;>
      first
      | exact absurd (congrFun hb 0) (by decide)
      | exact absurd (congrFun hb 1) (by decide)
      | exact absurd (congrFun hb 2) (by decide)
      | exact absurd (congrFun hb 5) (by decide)
      | exact absurd (congrFun hb 8) (by decide)
      | exact absurd (congrFun hb 9) (by decide)
  · simp only [PEqualNP.CircuitLowerBounds.GateOp.eval, List.any_cons, List.any_nil, Bool.or_false, id,
      Bool.or_eq_true] at hg
    rcases hg with ha | hb
    · exact hne ((up _ a ha).trans (h2.trans (up _ a ha)).symm)
    · exact hne ((h1.trans (up _ b hb)).trans (up _ b hb).symm)

import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1493

open PEqualNP.CircuitLowerBounds

section Fold

variable {α : Type}

def sfold (F : List α → Gate → α) (init : List α) (gs : List Gate) : List α :=
  gs.foldl (fun W g => W ++ [F W g]) init

theorem sfold_length (F : List α → Gate → α) (init : List α) (gs : List Gate) :
    (sfold F init gs).length = init.length + gs.length := by
  induction gs generalizing init with
  | nil => simp [sfold]
  | cons g rest ih =>
    simp only [sfold, List.foldl_cons] at ih ⊢
    rw [ih]
    simp
    omega

theorem sfold_old (F : List α → Gate → α) (init : List α) (gs : List Gate) (d : α) {j : ℕ}
    (hj : j < init.length) : (sfold F init gs).getD j d = init.getD j d := by
  induction gs generalizing init with
  | nil => rfl
  | cons g rest ih =>
    simp only [sfold, List.foldl_cons] at ih ⊢
    rw [ih (init ++ [F init g]) (by simp; omega)]
    exact List.getD_append _ _ _ _ hj

theorem sfold_append (F : List α → Gate → α) (init : List α) (gs1 gs2 : List Gate) :
    sfold F init (gs1 ++ gs2) = sfold F (sfold F init gs1) gs2 := by
  simp [sfold, List.foldl_append]

theorem sfold_snoc (F : List α → Gate → α) (init : List α) (gs : List Gate) (g : Gate) :
    sfold F init (gs ++ [g]) = sfold F init gs ++ [F (sfold F init gs) g] := by
  rw [sfold_append]; rfl

theorem sfold_at (F : List α → Gate → α) (init : List α) (gs : List Gate) (d : α) (m : ℕ)
    (hm : m < gs.length) :
    (sfold F init gs).getD (init.length + m) d = F (sfold F init (gs.take m)) gs[m] := by
  have hsplit : gs.take m ++ (gs[m] :: gs.drop (m+1)) = gs := by
    rw [List.getElem_cons_drop, List.take_append_drop]
  have hlen := sfold_length F init (gs.take m)
  rw [List.length_take, min_eq_left hm.le] at hlen
  conv_lhs => rw [← hsplit]
  rw [sfold_append]
  show (sfold F (sfold F init (gs.take m) ++ [F (sfold F init (gs.take m)) gs[m]])
    (gs.drop (m+1))).getD (init.length + m) d = _
  rw [sfold_old _ _ _ _ (by simp [hlen])]
  rw [List.getD_append_right _ _ _ _ (by rw [hlen])]
  simp [hlen]

theorem sfold_gate (F : List α → Gate → α) (d : α)
    (hloc : ∀ W1 W2 g, (∀ j ∈ g.inputs, W1.getD j d = W2.getD j d) → F W1 g = F W2 g)
    (init : List α) (gs : List Gate)
    (hreads : ∀ m (hm : m < gs.length), ∀ j ∈ gs[m].inputs, j < init.length + m)
    (m : ℕ) (hm : m < gs.length) :
    (sfold F init gs).getD (init.length + m) d = F (sfold F init gs) gs[m] := by
  rw [sfold_at F init gs d m hm]
  apply hloc
  intro j hj
  have hjl := hreads m hm j hj
  have hfull : sfold F init gs = sfold F (sfold F init (gs.take m)) (gs.drop m) := by
    rw [← sfold_append, List.take_append_drop]
  rw [hfull]
  exact (sfold_old F (sfold F init (gs.take m)) (gs.drop m) d
    (by rw [sfold_length, List.length_take, min_eq_left hm.le]; exact hjl)).symm

theorem sfold_beyond (F : List α → Gate → α) (init : List α) (gs : List Gate) (d : α) {j : ℕ}
    (hj : init.length + gs.length ≤ j) : (sfold F init gs).getD j d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [sfold_length]; exact hj)]
  rfl

end Fold

section Build

variable (k : ℕ)

noncomputable def inp (I : Finset (Fin k)) : List Bool :=
  List.ofFn (fun j : Fin k => @decide (j ∈ I) (Classical.propDecidable _)) ++ [false,true]

def evF (W : List Bool) (g : Gate) : Bool := g.op.eval (g.inputs.map fun i => W.getD i false)

def dpF (W : List ℕ) (g : Gate) : ℕ := 1 + g.inputs.foldl (fun m j => max m (W.getD j 0)) 0

noncomputable def val (gs : List Gate) (I : Finset (Fin k)) (i : ℕ) : Bool := (sfold evF (inp k I) gs).getD i false

def dep (gs : List Gate) (i : ℕ) : ℕ := (sfold dpF (List.replicate (k+2) 0) gs).getD i 0

def Good (gs : List Gate) : Prop :=
  ∀ m (hm : m < gs.length), (gs[m].op = GateOp.and ∨ gs[m].op = GateOp.or) ∧
    gs[m].inputs.length ≤ 2 ∧ ∀ i ∈ gs[m].inputs, i < k+2+m

def Ok (gs : List Gate) (i : ℕ) (f : Finset (Fin k) → Prop) (d : ℕ) : Prop :=
  i < k+2+gs.length ∧ (∀ I, val k gs I i = true ↔ f I) ∧ dep k gs i ≤ d

variable {k}

theorem inp_length (I : Finset (Fin k)) : (inp k I).length = k+2 := by simp [inp]

theorem Ok.mono {gs gs' : List Gate} {i : ℕ} {f : Finset (Fin k) → Prop} {d : ℕ}
    (h : Ok k gs i f d) (hp : gs <+: gs') : Ok k gs' i f d := by
  obtain ⟨hs, rfl⟩ := hp
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp; omega, fun I => ?_, ?_⟩
  · rw [← h2 I]; unfold val
    rw [sfold_append, sfold_old _ _ _ _ (by rw [sfold_length, inp_length]; exact h1)]
  · unfold dep
    rw [sfold_append, sfold_old _ _ _ _ (by rw [sfold_length, List.length_replicate]; exact h1)]
    exact h3

theorem Ok.weaken {gs : List Gate} {i : ℕ} {f f' : Finset (Fin k) → Prop} {d d' : ℕ}
    (h : Ok k gs i f d) (hd : d ≤ d') (hf : ∀ I, f I ↔ f' I) : Ok k gs i f' d' :=
  ⟨h.1, fun I => (h.2.1 I).trans (hf I), h.2.2.trans hd⟩

theorem val_input (gs : List Gate) (I : Finset (Fin k)) {i : ℕ} (hi : i < k+2) :
    val k gs I i = (inp k I).getD i false := by
  unfold val; rw [sfold_old _ _ _ _ (by rw [inp_length]; exact hi)]

theorem dep_input (gs : List Gate) {i : ℕ} (hi : i < k+2) : dep k gs i = 0 := by
  unfold dep; rw [sfold_old _ _ _ _ (by rw [List.length_replicate]; exact hi)]
  simp [List.getD_eq_getElem?_getD, hi]

theorem ok_false (gs : List Gate) : Ok k gs k (fun _ => False) 0 := by
  refine ⟨by omega, fun I => ?_, by rw [dep_input gs (by omega)]⟩
  rw [val_input gs I (by omega)]
  simp [inp, List.getD_eq_getElem?_getD]

theorem ok_true (gs : List Gate) : Ok k gs (k+1) (fun _ => True) 0 := by
  refine ⟨by omega, fun I => ?_, by rw [dep_input gs (by omega)]⟩
  rw [val_input gs I (by omega)]
  simp [inp, List.getD_eq_getElem?_getD]

theorem ok_var (gs : List Gate) (i : Fin k) : Ok k gs i.val (fun I => i ∈ I) 0 := by
  refine ⟨by omega, fun I => ?_, by rw [dep_input gs (by omega)]⟩
  rw [val_input gs I (by omega)]
  simp [inp, List.getD_eq_getElem?_getD, List.getElem?_append_left]

theorem good_snoc {gs : List Gate} {g : Gate} (hg : Good k gs)
    (hop : g.op = GateOp.and ∨ g.op = GateOp.or) (hl : g.inputs.length ≤ 2)
    (hi : ∀ i ∈ g.inputs, i < k+2+gs.length) : Good k (gs ++ [g]) := by
  intro m hm
  simp only [List.length_append, List.length_singleton] at hm
  rcases Nat.lt_or_ge m gs.length with h | h
  · rw [List.getElem_append_left h]; exact hg m h
  · have : m = gs.length := by omega
    subst this
    rw [List.getElem_append_right (by omega)]
    simpa using ⟨hop, hl, hi⟩

theorem gate2 {gs : List Gate} (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) {a b : ℕ}
    {fa fb : Finset (Fin k) → Prop} {d : ℕ} (hg : Good k gs) (ha : Ok k gs a fa d) (hb : Ok k gs b fb d) :
    Good k (gs ++ [⟨op,[a,b]⟩]) ∧
    (∀ I, val k (gs ++ [⟨op,[a,b]⟩]) I (k+2+gs.length) = op.eval [val k gs I a, val k gs I b]) ∧
    dep k (gs ++ [⟨op,[a,b]⟩]) (k+2+gs.length) ≤ d+1 := by
  refine ⟨good_snoc hg hop (by simp) ?_, fun I => ?_, ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact ha.1
    · exact hb.1
  · unfold val
    rw [sfold_snoc, List.getD_append_right _ _ _ _ (by rw [sfold_length, inp_length])]
    rw [sfold_length, inp_length]
    simp [evF]
  · unfold dep
    rw [sfold_snoc, List.getD_append_right _ _ _ _ (by rw [sfold_length, List.length_replicate])]
    rw [sfold_length, List.length_replicate]
    simp only [Nat.sub_self, List.getD_cons_zero, dpF, List.foldl_cons, List.foldl_nil]
    have h1 := ha.2.2
    have h2 := hb.2.2
    unfold dep at h1 h2
    omega

theorem andGate {gs : List Gate} {a b : ℕ} {fa fb : Finset (Fin k) → Prop} {d : ℕ}
    (hg : Good k gs) (ha : Ok k gs a fa d) (hb : Ok k gs b fb d) :
    ∃ gs' c, gs <+: gs' ∧ gs'.length ≤ gs.length + 1 ∧ Good k gs' ∧
      Ok k gs' c (fun I => fa I ∧ fb I) (d+1) := by
  obtain ⟨h1, h2, h3⟩ := gate2 GateOp.and (Or.inl rfl) hg ha hb
  refine ⟨_, _, List.prefix_append _ _, by simp, h1, by simp, fun I => ?_, h3⟩
  show val k _ I _ = true ↔ fa I ∧ fb I
  rw [h2 I, ← ha.2.1 I, ← hb.2.1 I]
  simp [GateOp.eval]

theorem orGate {gs : List Gate} {a b : ℕ} {fa fb : Finset (Fin k) → Prop} {d : ℕ}
    (hg : Good k gs) (ha : Ok k gs a fa d) (hb : Ok k gs b fb d) :
    ∃ gs' c, gs <+: gs' ∧ gs'.length ≤ gs.length + 1 ∧ Good k gs' ∧
      Ok k gs' c (fun I => fa I ∨ fb I) (d+1) := by
  obtain ⟨h1, h2, h3⟩ := gate2 GateOp.or (Or.inr rfl) hg ha hb
  refine ⟨_, _, List.prefix_append _ _, by simp, h1, by simp, fun I => ?_, h3⟩
  show val k _ I _ = true ↔ fa I ∨ fb I
  rw [h2 I, ← ha.2.1 I, ← hb.2.1 I]
  simp [GateOp.eval]

theorem forEach {ι β : Type} [Inhabited β] (c : ℕ) (R : List Gate → ι → β → Prop)
    (Rmono : ∀ gs gs' x o, gs <+: gs' → R gs x o → R gs' x o) (L : List ι) :
    ∀ (gs : List Gate), Good k gs →
    (∀ x ∈ L, ∀ gs', gs <+: gs' → Good k gs' → ∃ gs'' o, gs' <+: gs'' ∧
        gs''.length ≤ gs'.length + c ∧ Good k gs'' ∧ R gs'' x o) →
    ∃ (gs' : List Gate) (out : ι → β), gs <+: gs' ∧ gs'.length ≤ gs.length + L.length * c ∧ Good k gs' ∧
      ∀ x ∈ L, R gs' x (out x) := by
  classical
  induction L with
  | nil => intro gs hg _; exact ⟨gs, fun _ => default, List.prefix_refl _, by simp, hg, by simp⟩
  | cons x L ih =>
    intro gs hg step
    obtain ⟨gs1, o1, p1, l1, g1, r1⟩ := step x List.mem_cons_self gs (List.prefix_refl _) hg
    obtain ⟨gs2, out2, p2, l2, g2, r2⟩ := ih gs1 g1 (fun y hy gs' hp hg' =>
      step y (List.mem_cons_of_mem _ hy) gs' (p1.trans hp) hg')
    refine ⟨gs2, fun y => if y ∈ L then out2 y else o1, p1.trans p2, ?_, g2, ?_⟩
    · simp only [List.length_cons, Nat.succ_mul]; omega
    · intro y hy
      by_cases h : y ∈ L
      · simp only [h, ↓reduceIte]; exact r2 y h
      · simp only [h, ↓reduceIte]
        rcases List.mem_cons.1 hy with rfl | h'
        · exact Rmono _ _ _ _ p2 r1
        · exact absurd h' h

theorem andLayer {ι : Type} (L : List ι) (a b : ι → ℕ) (fa fb : ι → Finset (Fin k) → Prop) (d : ℕ)
    (gs : List Gate) (hg : Good k gs) (ha : ∀ x ∈ L, Ok k gs (a x) (fa x) d)
    (hb : ∀ x ∈ L, Ok k gs (b x) (fb x) d) :
    ∃ (gs' : List Gate) (c : ι → ℕ), gs <+: gs' ∧ gs'.length ≤ gs.length + L.length ∧ Good k gs' ∧
      ∀ x ∈ L, Ok k gs' (c x) (fun I => fa x I ∧ fb x I) (d+1) := by
  obtain ⟨gs', c, p, l, g, r⟩ := forEach (k := k) 1 (fun gs x o => Ok k gs o (fun I => fa x I ∧ fb x I) (d+1))
    (fun _ _ _ _ hp h => h.mono hp) L gs hg (fun x hx gs' hp hg' =>
      andGate hg' ((ha x hx).mono hp) ((hb x hx).mono hp))
  exact ⟨gs', c, p, by simpa using l, g, r⟩

theorem orLayer {ι : Type} (L : List ι) (a b : ι → ℕ) (fa fb : ι → Finset (Fin k) → Prop) (d : ℕ)
    (gs : List Gate) (hg : Good k gs) (ha : ∀ x ∈ L, Ok k gs (a x) (fa x) d)
    (hb : ∀ x ∈ L, Ok k gs (b x) (fb x) d) :
    ∃ (gs' : List Gate) (c : ι → ℕ), gs <+: gs' ∧ gs'.length ≤ gs.length + L.length ∧ Good k gs' ∧
      ∀ x ∈ L, Ok k gs' (c x) (fun I => fa x I ∨ fb x I) (d+1) := by
  obtain ⟨gs', c, p, l, g, r⟩ := forEach (k := k) 1 (fun gs x o => Ok k gs o (fun I => fa x I ∨ fb x I) (d+1))
    (fun _ _ _ _ hp h => h.mono hp) L gs hg (fun x hx gs' hp hg' =>
      orGate hg' ((ha x hx).mono hp) ((hb x hx).mono hp))
  exact ⟨gs', c, p, by simpa using l, g, r⟩

end Build

end PEqualNP.Outside.L_lib_1493

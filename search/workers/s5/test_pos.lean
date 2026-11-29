import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_TEST

abbrev Pt := Fin 5 × Fin 5

def mk (M : Nat) : Set Pt := {p | Nat.testBit M (5 * p.1.val + p.2.val) = true}

def F (A : Set (Set Pt)) (g : Set Pt × Set Pt × Bool) : Set (Set Pt) :=
  A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}

def A0 : Set (Set Pt) :=
  {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}

theorem up {A : Set (Set Pt)} {x : Set Pt} (g : Set Pt × Set Pt × Bool) (h : x ∈ A) : x ∈ F A g :=
  Or.inl h

theorem g_or {A : Set (Set Pt)} {M N : Nat} (hM : mk M ∈ A) (hN : mk N ∈ A) :
    mk (M ||| N) ∈ F A (mk M, mk N, false) := by
  refine Or.inr ⟨hM, hN, ?_⟩
  ext p; simp [mk, Nat.testBit_or]

theorem g_and {A : Set (Set Pt)} {M N : Nat} (hM : mk M ∈ A) (hN : mk N ∈ A) :
    mk (M &&& N) ∈ F A (mk M, mk N, true) := by
  refine Or.inr ⟨hM, hN, ?_⟩
  ext p; simp [mk, Nat.testBit_and]

theorem row {M s : Nat} (h : ∀ p : Pt, Nat.testBit M (5 * p.1.val + p.2.val) = Nat.testBit s p.1.val) :
    mk M ∈ A0 := by
  refine Or.inl ⟨{i | Nat.testBit s i.val = true}, ?_⟩
  ext p; simp [mk, h p]

theorem col {M s : Nat} (h : ∀ p : Pt, Nat.testBit M (5 * p.1.val + p.2.val) = Nat.testBit s p.2.val) :
    mk M ∈ A0 := by
  refine Or.inr ⟨{i | Nat.testBit s i.val = true}, ?_⟩
  ext p; simp [mk, h p]

def gs : List (Set Pt × Set Pt × Bool) := [(mk 32537600, mk 6494406, false), (mk 32734406, mk 32505887, true), (mk 32734406, mk 1082401, false), (mk 32505862, mk 11906411, true), (mk 32767207, mk 1047552, true), (mk 11534338, mk 261120, false)]

theorem c32537600 : mk 32537600 ∈ A0 := row (s := 20) (by decide)

theorem c6494406 : mk 6494406 ∈ A0 := col (s := 6) (by decide)

theorem c32505887 : mk 32505887 ∈ A0 := row (s := 17) (by decide)

theorem c1082401 : mk 1082401 ∈ A0 := col (s := 1) (by decide)

theorem c11906411 : mk 11906411 ∈ A0 := col (s := 11) (by decide)

theorem c1047552 : mk 1047552 ∈ A0 := row (s := 12) (by decide)

theorem h0 : mk 32734406 ∈ (F A0 (mk 32537600, mk 6494406, false)) :=
  g_or c32537600 c6494406

theorem h1 : mk 32505862 ∈ (F (F A0 (mk 32537600, mk 6494406, false)) (mk 32734406, mk 32505887, true)) :=
  g_and h0 (up (mk 32537600, mk 6494406, false) c32505887)

theorem h2 : mk 32767207 ∈ (F (F (F A0 (mk 32537600, mk 6494406, false)) (mk 32734406, mk 32505887, true)) (mk 32734406, mk 1082401, false)) :=
  g_or (up (mk 32734406, mk 32505887, true) h0) (up (mk 32734406, mk 32505887, true) (up (mk 32537600, mk 6494406, false) c1082401))

theorem h3 : mk 11534338 ∈ (F (F (F (F A0 (mk 32537600, mk 6494406, false)) (mk 32734406, mk 32505887, true)) (mk 32734406, mk 1082401, false)) (mk 32505862, mk 11906411, true)) :=
  g_and (up (mk 32734406, mk 1082401, false) h1) (up (mk 32734406, mk 1082401, false) (up (mk 32734406, mk 32505887, true) (up (mk 32537600, mk 6494406, false) c11906411)))

theorem h4 : mk 261120 ∈ (F (F (F (F (F A0 (mk 32537600, mk 6494406, false)) (mk 32734406, mk 32505887, true)) (mk 32734406, mk 1082401, false)) (mk 32505862, mk 11906411, true)) (mk 32767207, mk 1047552, true)) :=
  g_and (up (mk 32505862, mk 11906411, true) h2) (up (mk 32505862, mk 11906411, true) (up (mk 32734406, mk 1082401, false) (up (mk 32734406, mk 32505887, true) (up (mk 32537600, mk 6494406, false) c1047552))))

theorem h5 : mk 11795458 ∈ (F (F (F (F (F (F A0 (mk 32537600, mk 6494406, false)) (mk 32734406, mk 32505887, true)) (mk 32734406, mk 1082401, false)) (mk 32505862, mk 11906411, true)) (mk 32767207, mk 1047552, true)) (mk 11534338, mk 261120, false)) :=
  g_or (up (mk 32767207, mk 1047552, true) h3) h4

theorem key : mk 11795458 ∈ gs.foldl F A0 := h5

end PEqualNP.Outside.L_meta_TEST

theorem PEqualNP.Outside.L_meta_TEST : ∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 6 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 11795458 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})} := by
  exact ⟨PEqualNP.Outside.L_meta_TEST.gs, by decide, PEqualNP.Outside.L_meta_TEST.key⟩

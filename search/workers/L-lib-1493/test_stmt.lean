import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_1493 : (
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
let valid := fun (h : Nat) (D : PEqualNP.CircuitLowerBounds.Circuit) => PEqualNP.MetaComplexity.FanInTwo D ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack (h+2) D ∧ D.output < h+2+D.size
let pos := fun (h : Nat) (D : PEqualNP.CircuitLowerBounds.Circuit) => valid h D ∧ PEqualNP.NotBracket.notCount D=0
let word := fun {k : Nat} (ones zeros : Finset (Fin k)) =>
  List.ofFn (fun j : Fin k => decide (j ∈ ones)) ++
  List.ofFn (fun j : Fin k => decide (j ∈ zeros)) ++ [false,true]
let bits := fun {k : Nat} (Y : Finset (Fin k)) =>
  List.ofFn (fun j : Fin k => decide (j ∈ Y)) ++ [false,true]
let wireInfo := fun (k : Nat) (D : PEqualNP.CircuitLowerBounds.Circuit) =>
  let Z : Finset (Fin k) × Finset (Fin k) := (∅,∅)
  let xs := List.ofFn (fun j : Fin k => (({j},∅) : Finset (Fin k) × Finset (Fin k))) ++
    List.ofFn (fun j : Fin k => ((∅,{j}) : Finset (Fin k) × Finset (Fin k))) ++ [Z,Z]
  D.gates.foldl (fun (ts : List (Finset (Fin k) × Finset (Fin k))) g =>
    ts ++ [g.inputs.foldl (fun v t => let a := ts.getD t Z
                                      (v.1 ∪ a.1,v.2 ∪ a.2)) Z]) xs
let gateAt := fun (D : PEqualNP.CircuitLowerBounds.Circuit) (t : Nat) => D.gates.getD t ⟨PEqualNP.CircuitLowerBounds.GateOp.or, []⟩
let depths := fun (h : Nat) (D : PEqualNP.CircuitLowerBounds.Circuit) =>
  D.gates.foldl (fun (ts : List Nat) g =>
    ts ++ [1+g.inputs.foldl (fun m j => max m (ts.getD j 0)) 0]) (List.replicate (h+2) 0)
∀ (k cap width : Nat) (D : PEqualNP.CircuitLowerBounds.Circuit) (held : Nat → Finset (Fin k)) (price : Fin k → Nat),
pos (2*k) D →
let src := 2*k+2
let Z : Finset (Fin k) × Finset (Fin k) := (∅,∅)
let info := wireInfo k D
let vars := fun (j : Nat) => let s := info.getD j Z
                             s.1 ∪ s.2
let cross := fun (t : Nat) =>
  let g := gateAt D t
  let a := (g.inputs.head?.map (fun j => info.getD j Z)).getD Z
  let b := (g.inputs[1]?.map (fun j => info.getD j Z)).getD Z
  if g.op=PEqualNP.CircuitLowerBounds.GateOp.and then (a.1 ∩ b.2) ∪ (a.2 ∩ b.1) ∪ ((a.1 ∩ b.1).filter (fun j => 0 < price j)) else ∅
let legal := fun (B : Nat → Finset (Fin k)) =>
  (∀ j, j<src+D.size → B j ⊆ vars j) ∧
  ∀ t, t<D.size → ∀ j ∈ (gateAt D t).inputs, (B (src+t) ∪ cross t) ∩ vars j ⊆ B j
let bounded := fun (w : Nat) (B : Nat → Finset (Fin k)) =>
  (∀ j, j<src → (B j).card ≤ w) ∧ ∀ t, t<D.size → (B (src+t) ∪ cross t).card ≤ w
legal held → bounded width held →
let v := Nat.clog 2 (cap+1)
∃ (E : PEqualNP.CircuitLowerBounds.Circuit) (tap : Nat → Fin (cap+1) → Nat), pos k E ∧
  E.size ≤ (2*v+10)*2^v*2^width*D.size ∧ tap D.output (Fin.last cap)=E.output ∧
  ∀ j, j<src+D.size → ∀ b : Fin (cap+1), tap j b<k+2+E.size ∧
    (depths k E).getD (tap j b) 0 ≤ (4*width+v+1)*((depths (2*k) D).getD j 0)+2*width ∧
    ∀ I : Finset (Fin k), (E.wires (bits I)).getD (tap j b) false=true ↔
      ∃ X : Finset (Fin k), X ⊆ I ∧ X.sum price ≤ b.val ∧
        (D.wires (word X (Finset.univ \ X))).getD j false=true) := by
  intro valid pos word bits wireInfo gateAt depths k cap width D held price hpos src Z info vars cross legal bounded hlegal hbdd v
  sorry

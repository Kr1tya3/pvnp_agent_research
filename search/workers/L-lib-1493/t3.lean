import Mathlib
noncomputable def word {k : ℕ} (ones zeros : Finset (Fin k)) : List Bool :=
  List.ofFn (fun j : Fin k => @decide (j ∈ ones) (Classical.propDecidable _)) ++
  List.ofFn (fun j : Fin k => @decide (j ∈ zeros) (Classical.propDecidable _)) ++ [false,true]

theorem word_mid {k : ℕ} (X Y : Finset (Fin k)) {j : ℕ} (hj : k ≤ j) (hj2 : j < 2*k) :
    (word X Y).getD j false = true ↔ (⟨j - k, by omega⟩ : Fin k) ∈ Y := by
  simp only [word, List.getD_eq_getElem?_getD, List.append_assoc]
  rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_left (by simp; omega)]
  simp only [List.length_ofFn, List.getElem?_ofFn]
  rw [dif_pos (by omega)]
  simp

theorem word_2k {k : ℕ} (X Y : Finset (Fin k)) : (word X Y).getD (2*k) false = false := by
  simp only [word, List.getD_eq_getElem?_getD, List.append_assoc]
  rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega)]
  simp [List.length_ofFn, show 2*k - k - k = 0 by omega]

theorem word_2k1 {k : ℕ} (X Y : Finset (Fin k)) : (word X Y).getD (2*k+1) false = true := by
  simp only [word, List.getD_eq_getElem?_getD, List.append_assoc]
  rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega)]
  simp [List.length_ofFn, show 2*k + 1 - k - k = 1 by omega]

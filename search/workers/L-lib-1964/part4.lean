
theorem flat_len : ∀ (n : Nat) (A : Fin n → Fin 3 → Bool),
    ((List.finRange n).flatMap (fun v => List.ofFn (A v))).length = 3 * n := by
  intro n
  induction n with
  | zero => intro A; simp
  | succ n ih =>
    intro A
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, List.length_append,
      List.length_ofFn]
    have := ih (fun v => A v.succ)
    rw [this]; ring

theorem flat_get : ∀ (n : Nat) (A : Fin n → Fin 3 → Bool) (v : Fin n) (c : Fin 3),
    ((List.finRange n).flatMap (fun v => List.ofFn (A v))).getD (3 * v.val + c.val) false
      = A v c := by
  intro n
  induction n with
  | zero => intro A v; exact v.elim0
  | succ n ih =>
    intro A v c
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    refine Fin.cases ?_ ?_ v
    · simp only [Fin.val_zero, Nat.mul_zero, Nat.zero_add]
      rw [List.getD_append _ _ _ _ (by simp)]
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    · intro v'
      rw [List.getD_append_right _ _ _ _ (by simp; omega)]
      simp only [List.length_ofFn, Fin.val_succ]
      have h := ih (fun v => A v.succ) v' c
      rw [show 3 * (v'.val + 1) + c.val - 3 = 3 * v'.val + c.val by omega]
      exact h

theorem input_eq (n : Nat) (A : Fin n → Fin 3 → Bool) :
    let L := (List.finRange n).flatMap (fun v => List.ofFn (A v)) ++ [false, true]
    L = List.ofFn (fun i : Fin (3 * n + 2) => L.getD i.val false) ∧
      dec (fun i : Fin (3 * n + 2) => L.getD i.val false) = A := by
  intro L
  have hlen : L.length = 3 * n + 2 := by simp [L, Nat.mul_comm]
  refine ⟨?_, ?_⟩
  · apply List.ext_getElem (by simp [hlen])
    intro i h1 h2
    simp only [List.getElem_ofFn]
    rw [List.getD_eq_getElem _ _ h1]
  · funext v c
    simp only [dec, L]
    rw [List.getD_append _ _ _ _ (by rw [flat_len]; omega), flat_get]

end PEqualNP.Outside.L_lib_1964

theorem PEqualNP.Outside.L_lib_1964 : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ (n : Nat) (edge : Fin n → Fin n → Prop),
  let I := 3*n+2
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin n → Fin 3 → Fin n → Fin 3 → Nat),
    PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack I C ∧
    C.size ≤ 1000*(n+1)^3 ∧ C.output < I+C.size ∧
    (∀ u a v b, tap u a v b < I+C.size) ∧
    ∀ A : Fin n → Fin 3 → Bool,
      (∀ v, ∃ c, A v c = false) →
      let ws := C.wires (((List.finRange n).flatMap (fun v => List.ofFn (A v))) ++ [false,true])
      let fits := fun (f : Fin n → Fin 3) =>
        (∀ u v, edge u v → f u ≠ f v) ∧ ∀ v, A v (f v) = true
      (ws.getD C.output false = true ↔ ∃ f, fits f) ∧
      ∀ u a v b, (ws.getD (tap u a v b) false = true ↔ ∃ f, fits f ∧ f u = a ∧ f v = b) := by
  open PEqualNP.Outside.L_lib_1964 in
  intro n edge I
  have S0 := start (3 * n + 2)
  have H1 : BuildN (Set.range (inputSig (3 * n + 2)))
      ({fun _ => false} ∪ {fun _ => true}) 2 :=
    relax (seq (constG false) (constG true)) le_rfl le_rfl le_rfl
  obtain ⟨c1, hc1, S1⟩ := H1 _ _ S0 le_rfl
  obtain ⟨c2, hc2, S2⟩ := layer_build edge (allL n) _ _ S1 le_rfl
  let RF := Set.range (fun pq : Lit n × Lit n => sigW edge (allL n) pq.1 pq.2)
  have hT : (fun _ => true) ∈ A0 n ∪ RF := Or.inl (Or.inr (Or.inr rfl))
  have hF : ∀ p q, finS edge p q ∈ A0 n ∪ RF := fun p q => Or.inr ⟨(p, q), rfl⟩
  have H3 : BuildN (A0 n ∪ RF) (Set.range (orS edge)) (Fintype.card (Lit n) * 1) :=
    univBuild _ 1 (fun l => orG (hF l (neg l)) (hF (neg l) l))
  obtain ⟨c3, hc3, S3⟩ := H3 _ _ S2 le_rfl
  have H4 : BuildN (A0 n ∪ RF ∪ Set.range (orS edge)) {okS edge} (Fintype.card (Lit n)) := by
    have := chainG (A := A0 n ∪ RF ∪ Set.range (orS edge)) (Or.inl hT)
      ((allL n).map (orS edge)) (by
        intro g hg
        obtain ⟨l, _, rfl⟩ := List.mem_map.mp hg
        exact Or.inr ⟨l, rfl⟩)
    refine relax this le_rfl le_rfl ?_
    simp [allL]
  obtain ⟨c4, hc4, S4⟩ := H4 _ _ S3 le_rfl
  have H5 : BuildN (A0 n ∪ RF ∪ Set.range (orS edge) ∪ {okS edge}) (Set.range (tapS edge))
      (Fintype.card (Fin n × Fin 3 × Fin n × Fin 3) * 4) := by
    refine univBuild _ 4 ?_
    intro t
    have := chainG (A := A0 n ∪ RF ∪ Set.range (orS edge) ∪ {okS edge})
      (Or.inl (Or.inl hT)) [okS edge, finS edge (t.1, t.2.1, true) (neg (t.1, t.2.1, true)),
        finS edge (t.2.2.1, t.2.2.2, true) (neg (t.2.2.1, t.2.2.2, true)),
        finS edge (t.1, t.2.1, true) (neg (t.2.2.1, t.2.2.2, true))] (by
        intro g hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl
        · exact Or.inr rfl
        all_goals exact Or.inl (Or.inl (hF _ _)))
    exact relax this le_rfl le_rfl (by simp)
  obtain ⟨c5, hc5, S5⟩ := H5 _ _ S4 le_rfl
  obtain ⟨gs, hlen, hrb, hmono, hw⟩ := S5
  obtain ⟨i0, hi0, hv0⟩ := hw (okS edge) (Or.inl (Or.inr rfl))
  choose tp htp hvt using fun t => hw (tapS edge t) (Or.inr ⟨t, rfl⟩)
  have hsize : gs.length ≤ 1000 * (n + 1) ^ 3 := by
    rw [hlen]
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hc2 hc3 hc4 hc5
    simp only [allL, Finset.length_toList, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool] at hc2
    nlinarith
  refine ⟨⟨gs, i0⟩, fun u a v b => tp (u, a, v, b), hmono, hrb, hsize, ?_, ?_, ?_⟩
  · show i0 < 3 * n + 2 + gs.length
    rw [hlen]; exact hi0
  · intro u a v b
    show tp (u, a, v, b) < 3 * n + 2 + gs.length
    rw [hlen]; exact htp _
  · intro A hA
    obtain ⟨hx, hdec⟩ := input_eq n A
    have hwire : ∀ x, (PEqualNP.CircuitLowerBounds.Circuit.mk gs i0).wires x = (PEqualNP.CircuitLowerBounds.Circuit.mk gs 0).wires x := fun x => rfl
    dsimp only
    rw [hx, hwire]
    refine ⟨?_, ?_⟩
    · rw [hv0, okS_iff, hdec, sat_iff edge A hA]
      exact Iff.rfl
    · intro u a v b
      rw [hvt, tapS_iff, hdec, tap_iff edge A hA u a v b]
      exact Iff.rfl

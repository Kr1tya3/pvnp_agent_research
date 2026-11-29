
theorem PEqualNP.Outside.L_lib_1456 : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
let valid := fun (k : Nat) (D : PEqualNP.CircuitLowerBounds.Circuit) => PEqualNP.MetaComplexity.FanInTwo D ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack (k+2) D ∧ D.output < k+2+D.size
let run := fun {k : Nat} (D : PEqualNP.CircuitLowerBounds.Circuit) (Y : Finset (Fin k)) =>
  ((D.wires (List.ofFn (fun j : Fin k => decide (j ∈ Y)) ++ [false,true])).getD D.output false)
let delay := fun (k c e : Nat) (D : PEqualNP.CircuitLowerBounds.Circuit) =>
  let times := D.gates.foldl (fun (ts : List Nat) g =>
    let mx := g.inputs.foldl (fun v j => max v (ts.getD j 0)) 0
    ts ++ [if g.op=PEqualNP.CircuitLowerBounds.GateOp.not then ((g.inputs.head?.map (fun j => ts.getD j 0)).getD 0)
      else mx+(if g.op=PEqualNP.CircuitLowerBounds.GateOp.and then c else e)]) (List.replicate (k+2) 0)
  times.getD D.output 0
∀ (n k : Nat) (R : Fin n → Fin n → Prop) (S : Finset (Fin n)) (u v : Fin n → Nat),
  (∀ i, R i i) → (∀ i j l, R i j → R j l → R i l) → (∀ i j, R i j → R j i → i=j) →
  let ideal := fun (A : Finset (Fin n)) => ∀ i j, j ∈ A → R i j → i ∈ A
  let p := fun i => 2^(u i)
  let q := fun i => 2^(v i)
  let mono := fun (g : Finset (Fin n) → Finset (Fin k)) => ∀ A B, ideal A → ideal B → A ⊆ B → g A ⊆ g B
  let recovers := fun (g : Finset (Fin n) → Finset (Fin k)) (D : Fin n → PEqualNP.CircuitLowerBounds.Circuit) =>
    (∀ i, valid k (D i)) ∧ ∀ A, ideal A → ∀ Y i, (Y \ g A).card < p i → (g A \ Y).card < q i →
      run (D i) Y=decide (i ∈ A)
  (∀ i ∈ S, 0 < u i ∧ 0 < v i) →
  let fast := fun (D : Fin n → PEqualNP.CircuitLowerBounds.Circuit) => ∀ i ∈ S, delay k 1 1 (D i) ≤ u i+v i
  let fit := ∃ g D, mono g ∧ recovers g D ∧ fast D
  let baseWidth := Finset.univ.sum (fun i => p i+q i-1)
  (∀ g D, mono g → recovers g D → fast D →
    ∀ i ∈ S, ∀ A, ideal A → i ∉ A → ideal (insert i A) →
      p i+q i ≤ (g (insert i A) \ g A).card) ∧
  (fit → baseWidth+S.card ≤ k) ∧
  (Finset.univ.sum (fun i => if i ∈ S then p i*q i else p i+q i-1) ≤ k → fit) ∧
  ((∀ i ∈ S, u i=1 ∧ v i=1) → (fit ↔ baseWidth+S.card ≤ k)) := by
  intro valid run delay n k R S u v hrefl htrans hanti ideal p q mono recovers hpos fast fit baseWidth
  letI dK : DecidableEq (Fin k) := fun a b => Classical.propDecidable (a = b)
  letI dN : DecidableEq (Fin n) := fun a b => Classical.propDecidable (a = b)
  have hrun : ∀ (D : PEqualNP.CircuitLowerBounds.Circuit) (Y : Finset (Fin k)), run D Y =
      @PEqualNP.Outside.L_lib_1456.valX k _ D D.output Y := by
    intro D Y
    simp only [run, PEqualNP.Outside.L_lib_1456.valX, PEqualNP.Outside.L_lib_1456.inpX]
    congr
    funext j
    exact decide_eq_decide.mpr Iff.rfl
  have hp1 : ∀ i, 1 ≤ p i := fun i => Nat.one_le_two_pow
  have hq1 : ∀ i, 1 ≤ q i := fun i => Nat.one_le_two_pow
  have edge : ∀ g D, mono g → recovers g D → ∀ i A, ideal A → i ∉ A → ideal (insert i A) →
      p i + q i - 1 ≤ (g (insert i A) \ g A).card ∧
      (∀ d, delay k 1 1 (D i) ≤ d → 2^d = p i * q i → ¬ (p i + q i - 1) ∣ p i * q i →
        p i + q i ≤ (g (insert i A) \ g A).card) := by
    intro g D hmono hrec i A hA hiA hA'
    obtain ⟨hval, hr⟩ := hrec
    obtain ⟨hf, hrb, _⟩ := hval i
    exact @PEqualNP.Outside.L_lib_1456.edge_lower k _
      (D i) hf hrb (g A) (g (insert i A)) (hmono _ _ hA hA' (Finset.subset_insert _ _))
      (p i) (q i) (hp1 i) (hq1 i)
      (fun Y h1 h2 => by rw [← hrun, hr A hA Y i h1 h2]; simp [hiA])
      (fun Y h1 h2 => by
        rw [← hrun, hr _ hA' Y i h1 h2]; simp)
  have part1 : ∀ g D, mono g → recovers g D → fast D →
      ∀ i ∈ S, ∀ A, ideal A → i ∉ A → ideal (insert i A) → p i + q i ≤ (g (insert i A) \ g A).card := by
    intro g D hm hr hfast i hi A hA hiA hA'
    obtain ⟨u1, v1⟩ := hpos i hi
    exact (edge g D hm hr i A hA hiA hA').2 (u i + v i) (hfast i hi) (by simp [p, q, pow_add])
      (PEqualNP.Outside.L_lib_1456.ndvd_pow _ _ u1 v1)
  have part2 : fit → baseWidth + S.card ≤ k := by
    rintro ⟨g, D, hm, hr, hfast⟩
    have hc := @PEqualNP.Outside.L_lib_1456.chain_sum k n _ _ R hrefl htrans hanti g
      (fun i => p i + q i - 1 + if i ∈ S then 1 else 0) hm
      (by
        intro i A hA hiA hA'
        have e := edge g D hm hr i A hA hiA hA'
        by_cases hiS : i ∈ S
        · rw [if_pos hiS]
          have := part1 g D hm hr hfast i hiS A hA hiA hA'
          calc p i + q i - 1 + 1 = p i + q i := by have := hp1 i; omega
            _ ≤ _ := this
        · rw [if_neg hiS]
          calc p i + q i - 1 + 0 = p i + q i - 1 := by omega
            _ ≤ _ := e.1)
      Finset.univ (fun _ _ _ _ => Finset.mem_univ _)
    have hk : (g Finset.univ).card ≤ k := by
      have := Finset.card_le_univ (g Finset.univ)
      simpa using this
    have hs : (∑ i, (p i + q i - 1 + if i ∈ S then 1 else 0)) = baseWidth + S.card := by
      rw [Finset.sum_add_distrib]
      simp [baseWidth]
    omega
  have part3 : (∑ i, @ite ℕ (i ∈ S) (Classical.propDecidable (i ∈ S)) (p i * q i) (p i + q i - 1)) ≤ k → fit := by
    intro hk
    let w : Fin n → ℕ := fun i => if i ∈ S then p i * q i else p i + q i - 1
    have hcard : Fintype.card (Σ i : Fin n, Fin (w i)) ≤ Fintype.card (Fin k) := by
      simp only [Fintype.card_sigma, Fintype.card_fin]
      convert hk using 3
    obtain ⟨φ⟩ := Function.Embedding.nonempty_of_card_le hcard
    have hinj : ∀ i, Function.Injective (fun x : Fin (w i) => φ ⟨i, x⟩) := by
      intro i x y h
      exact eq_of_heq (Sigma.mk.inj_iff.1 (φ.injective h)).2
    let B : Fin n → Finset (Fin k) := fun i => (Finset.univ : Finset (Fin (w i))).map ⟨_, hinj i⟩
    have hBc : ∀ i, (B i).card = w i := by intro i; simp [B]
    have hdisj : ∀ i i', i ≠ i' → Disjoint (B i) (B i') := by
      intro i i' hii
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [B, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk] at hx hx'
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, hb⟩ := hx'
      have := congrArg Sigma.fst (φ.injective hb)
      exact hii this.symm
    have hC : ∀ i, ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
        PEqualNP.MetaComplexity.NestedCover.ReadsBack (k+2) C ∧ C.output < k+2+C.size ∧
        (i ∈ S → delay k 1 1 C ≤ u i + v i) ∧
        ∀ Z Y : Finset (Fin k), (B i ⊆ Z → (Z \ Y).card < q i →
          @PEqualNP.Outside.L_lib_1456.valX k _ C C.output Y = true) ∧
          (Disjoint (B i) Z → (Y \ Z).card < p i →
          @PEqualNP.Outside.L_lib_1456.valX k _ C C.output Y = false) := by
      intro i
      by_cases hiS : i ∈ S
      · obtain ⟨C, c1, c2, c3, c4, c5⟩ := @PEqualNP.Outside.L_lib_1456.build_S k
          _ (B i) (p i) (q i) (hp1 i) (hq1 i)
          (by rw [hBc]; simp [w, hiS])
        refine ⟨C, c1, c2, c3, fun _ => ?_, c5⟩
        have e1 : Nat.clog 2 (p i) = u i := Nat.clog_pow 2 (u i) (by norm_num)
        have e2 : Nat.clog 2 (q i) = v i := Nat.clog_pow 2 (v i) (by norm_num)
        rw [e1, e2] at c4
        exact c4
      · obtain ⟨C, c1, c2, c3, c5⟩ := @PEqualNP.Outside.L_lib_1456.build_T k
          _ (B i) (p i) (q i) (hp1 i) (hq1 i)
          (by rw [hBc]; simp [w, hiS])
        exact ⟨C, c1, c2, c3, fun h => absurd h hiS, c5⟩
    choose D hD1 hD2 hD3 hD4 hD5 using hC
    refine ⟨fun A => A.biUnion B, D, ?_, ⟨fun i => ⟨hD1 i, hD2 i, hD3 i⟩, ?_⟩, ?_⟩
    · intro A A' _ _ h
      exact Finset.biUnion_subset_biUnion_of_subset_left B h
    · intro A hA Y i h1 h2
      rw [hrun]
      by_cases hiA : i ∈ A
      · rw [(hD5 i (A.biUnion B) Y).1 (Finset.subset_biUnion_of_mem B hiA) h2]
        simp [hiA]
      · have hd : Disjoint (B i) (A.biUnion B) := by
          rw [Finset.disjoint_biUnion_right]
          intro i' hi'
          exact hdisj i i' (fun h => hiA (h ▸ hi'))
        rw [(hD5 i (A.biUnion B) Y).2 hd h1]
        simp [hiA]
    · intro i hi
      exact hD4 i hi
  refine ⟨part1, part2, part3, ?_⟩
  intro h11
  have hsum : (∑ i, @ite ℕ (i ∈ S) (Classical.propDecidable (i ∈ S)) (p i * q i) (p i + q i - 1)) = baseWidth + S.card := by
    have : ∀ i, (@ite ℕ (i ∈ S) (Classical.propDecidable (i ∈ S)) (p i * q i) (p i + q i - 1)) = p i + q i - 1 + if i ∈ S then 1 else 0 := by
      intro i
      by_cases hiS : i ∈ S
      · obtain ⟨e1, e2⟩ := h11 i hiS
        simp [hiS, p, q, e1, e2]
      · simp [hiS]
    rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib]
    simp [baseWidth]
  exact ⟨part2, fun h => part3 (by rw [hsum]; exact h)⟩

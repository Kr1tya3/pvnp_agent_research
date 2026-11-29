
section Parts

variable {k : ℕ}

theorem union_facts (X X' T : Finset (Fin k)) (hXX : X ⊆ X') (hT : T ⊆ X' \ X) :
    (X ∪ T) \ X = T ∧ X \ (X ∪ T) = ∅ ∧ (X ∪ T) \ X' = ∅ ∧ X' \ (X ∪ T) = (X' \ X) \ T := by
  have h1 : ∀ x ∈ T, x ∈ X' ∧ x ∉ X := fun x hx => Finset.mem_sdiff.1 (hT hx)
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact absurd h h'
      · exact h
    · intro h
      exact ⟨Or.inr h, (h1 x h).2⟩
  · exact Finset.sdiff_eq_empty_iff_subset.2 Finset.subset_union_left
  · ext x
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.notMem_empty, iff_false, not_and,
      not_not]
    rintro (h | h)
    · exact hXX h
    · exact (h1 x h).1
  · ext x
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
    tauto

theorem edge_lower [dk : DecidableEq (Fin k)] (C : Circuit) (hf : FanInTwo C)
    (hr : ReadsBack (k+2) C) (X X' : Finset (Fin k)) (hXX : X ⊆ X') (p q : ℕ) (hp : 1 ≤ p)
    (hq : 1 ≤ q)
    (h0 : ∀ Y, (Y \ X).card < p → (X \ Y).card < q → valX C C.output Y = false)
    (h1 : ∀ Y, (Y \ X').card < p → (X' \ Y).card < q → valX C C.output Y = true) :
    p + q - 1 ≤ (X' \ X).card ∧
      (∀ d, delayX k 1 1 C ≤ d → 2^d = p*q → ¬ (p+q-1) ∣ p*q → p + q ≤ (X' \ X).card) := by
  obtain rfl : dk = instDecidableEqFin k := Subsingleton.elim _ _
  have Hf : ∀ T ⊆ X' \ X, T.card < p → valX C C.output (X ∪ T) = false := by
    intro T hT hc
    obtain ⟨e1, e2, _, _⟩ := union_facts X X' T hXX hT
    exact h0 _ (by rw [e1]; exact hc) (by rw [e2]; simp; omega)
  have Ht : ∀ T ⊆ X' \ X, ((X' \ X) \ T).card < q → valX C C.output (X ∪ T) = true := by
    intro T hT hc
    obtain ⟨_, _, e3, e4⟩ := union_facts X X' T hXX hT
    exact h1 _ (by rw [e3]; simp; omega) (by rw [e4]; exact hc)
  have partA : p + q - 1 ≤ (X' \ X).card := by
    by_contra hcon
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq (show min (p-1) (X' \ X).card ≤ (X' \ X).card
      from min_le_right _ _)
    have a1 := Hf T hT (by omega)
    have hd := Finset.card_sdiff_add_card_eq_card hT
    have a2 := Ht T hT (by omega)
    rw [a1] at a2
    exact Bool.false_ne_true a2
  refine ⟨partA, ?_⟩
  intro d hdel hd hndvd
  by_contra hcon
  have hW : (X' \ X).card = p + q - 1 := by omega
  apply fast_contra C hf hr X (X' \ X) p q d hp hq hW hd hndvd hdel
  · intro T hT
    obtain ⟨hT1, hT2⟩ := Finset.mem_powersetCard.1 hT
    exact Hf T hT1 (by omega)
  · intro T hT
    obtain ⟨hT1, hT2⟩ := Finset.mem_powersetCard.1 hT
    have := Finset.card_sdiff_add_card_eq_card hT1
    exact Ht T hT1 (by omega)

theorem ndvd_pow (u v : ℕ) (hu : 1 ≤ u) (hv : 1 ≤ v) : ¬ (2^u + 2^v - 1) ∣ 2^u * 2^v := by
  intro h
  have hu' : 2 ≤ 2^u := by
    calc 2 = 2^1 := by norm_num
      _ ≤ 2^u := Nat.pow_le_pow_right (by norm_num) hu
  have hv' : 2 ≤ 2^v := by
    calc 2 = 2^1 := by norm_num
      _ ≤ 2^v := Nat.pow_le_pow_right (by norm_num) hv
  have hodd : Odd (2^u + 2^v - 1) := by
    obtain ⟨a, ha⟩ : ∃ a, 2^u = 2 * a := ⟨2^(u-1), by rw [← pow_succ']; congr 1; omega⟩
    obtain ⟨b, hb⟩ : ∃ b, 2^v = 2 * b := ⟨2^(v-1), by rw [← pow_succ']; congr 1; omega⟩
    exact ⟨a + b - 1, by omega⟩
  have hcop : Nat.Coprime (2^u + 2^v - 1) 2 := Nat.coprime_two_right.2 hodd
  rw [← pow_add] at h
  have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_right (u+v) hcop) h
  omega

theorem chain_sum {n : ℕ} [dn : DecidableEq (Fin n)] [dk : DecidableEq (Fin k)]
    (R : Fin n → Fin n → Prop) (hrefl : ∀ i, R i i)
    (htrans : ∀ i j l, R i j → R j l → R i l) (hanti : ∀ i j, R i j → R j i → i = j)
    (g : Finset (Fin n) → Finset (Fin k)) (w : Fin n → ℕ)
    (hmono : ∀ A B : Finset (Fin n), (∀ i j, j ∈ A → R i j → i ∈ A) → (∀ i j, j ∈ B → R i j → i ∈ B) →
      A ⊆ B → g A ⊆ g B)
    (hedge : ∀ i (A : Finset (Fin n)), (∀ i j, j ∈ A → R i j → i ∈ A) → i ∉ A →
      (∀ i' j, j ∈ insert i A → R i' j → i' ∈ insert i A) → w i ≤ (g (insert i A) \ g A).card) :
    ∀ A : Finset (Fin n), (∀ i j, j ∈ A → R i j → i ∈ A) → ∑ i ∈ A, w i ≤ (g A).card := by
  obtain rfl : dn = instDecidableEqFin n := Subsingleton.elim _ _
  obtain rfl : dk = instDecidableEqFin k := Subsingleton.elim _ _
  classical
  intro A
  induction hA : A.card generalizing A with
  | zero =>
    intro _
    rw [Finset.card_eq_zero] at hA
    simp [hA]
  | succ c ih =>
    intro hid
    have hne : A.Nonempty := by
      rw [← Finset.card_pos]; omega
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image A (fun i => (A.filter (fun j => R i j)).card) hne
    have hmax : ∀ j ∈ A, R i j → j = i := by
      intro j hj hij
      by_contra hji
      have hsub : A.filter (fun l => R j l) ⊂ A.filter (fun l => R i l) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨i, Finset.mem_filter.2 ⟨hi, ?_⟩, ?_⟩
          · exact hrefl i
          · intro h
            exact hji (hanti j i (Finset.mem_filter.1 h).2 hij)
        · intro l hl
          obtain ⟨hl1, hl2⟩ := Finset.mem_filter.1 hl
          exact Finset.mem_filter.2 ⟨hl1, htrans i j l hij hl2⟩
      have := Finset.card_lt_card hsub
      have := hmin j hj
      omega
    have hid' : ∀ x y, y ∈ A.erase i → R x y → x ∈ A.erase i := by
      intro x y hy hxy
      obtain ⟨hy1, hy2⟩ := Finset.mem_erase.1 hy
      refine Finset.mem_erase.2 ⟨?_, hid x y hy2 hxy⟩
      rintro rfl
      exact hy1 (hmax y hy2 hxy)
    have hins : insert i (A.erase i) = A := Finset.insert_erase hi
    have IH := ih (A.erase i) (by rw [Finset.card_erase_of_mem hi]; omega) hid'
    have hE := hedge i (A.erase i) hid' (Finset.notMem_erase i A) (by rw [hins]; exact hid)
    rw [hins] at hE
    have hsub : g (A.erase i) ⊆ g A := hmono _ _ hid' hid (Finset.erase_subset i A)
    have := Finset.card_sdiff_add_card_eq_card hsub
    rw [← Finset.add_sum_erase A w hi]
    omega

theorem grp_flatten {α : Type} (f : ℕ) : ∀ (Ls : List (List α)), (∀ l ∈ Ls, l.length = f+1) →
    ∀ i (hi : i < Ls.length), (Ls.flatten.drop (i*(f+1))).take (f+1) = Ls[i]
  | [], _, i, hi => by simp at hi
  | l :: Ls, h, 0, _ => by
    simp only [List.flatten_cons, zero_mul, List.drop_zero, List.getElem_cons_zero]
    exact List.take_left' (h l (by simp))
  | l :: Ls, h, i+1, hi => by
    simp only [List.flatten_cons, List.getElem_cons_succ]
    have hl := h l (by simp)
    rw [show (i+1)*(f+1) = l.length + i*(f+1) by rw [hl]; ring, ← List.drop_drop,
      List.drop_left]
    exact grp_flatten f Ls (fun l' hl' => h l' (by simp [hl'])) i (by simp at hi; omega)

theorem build_S [dk : DecidableEq (Fin k)] (B : Finset (Fin k)) (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hB : B.card = p*q) :
    ∃ C : Circuit, FanInTwo C ∧ ReadsBack (k+2) C ∧ C.output < k+2+C.size ∧
      delayX k 1 1 C ≤ Nat.clog 2 p + Nat.clog 2 q ∧
      ∀ Z Y : Finset (Fin k), (B ⊆ Z → (Z \ Y).card < q → valX C C.output Y = true) ∧
        (Disjoint B Z → (Y \ Z).card < p → valX C C.output Y = false) := by
  obtain rfl : dk = instDecidableEqFin k := Subsingleton.elim _ _
  have hnd := B.nodup_toList
  have hlen : (q-1+1)*(p-1+1) ≤ B.toList.length := by
    rw [Finset.length_toList, hB, Nat.sub_add_cancel hp, Nat.sub_add_cancel hq, mul_comm]
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := mainC_spec hlen 1 1
  refine ⟨mainC B.toList (q-1) (p-1), s1, s2, s3, ?_, ?_⟩
  · simp only [Nat.sub_add_cancel hp, Nat.sub_add_cancel hq, one_mul] at s6
    exact s6
  · intro Z Y
    constructor
    · intro hBZ hc
      apply (s5 Y).2
      apply comb_true (A := ∅) (B := B) hnd (fun x hx => by simpa using hx) hlen
      have : (B \ Y).card ≤ (Z \ Y).card := Finset.card_le_card (Finset.sdiff_subset_sdiff hBZ le_rfl)
      omega
    · intro hBZ hc
      cases hv : valX (mainC B.toList (q-1) (p-1)) (mainC B.toList (q-1) (p-1)).output Y with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨i, hi, hall⟩ := (s5 Y).1 hv
        obtain ⟨x, hx, hxY⟩ := comb_false (A := Z) (B := Finset.univ) hnd
          (fun x hx => Finset.mem_sdiff.2 ⟨Finset.mem_univ _,
            Finset.disjoint_left.1 hBZ (Finset.mem_toList.1 hx)⟩) hlen (by
              show (Y \ Z).card ≤ p - 1
              omega) hi
        exact hxY (hall x hx)

theorem build_T [dk : DecidableEq (Fin k)] (B : Finset (Fin k)) (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hB : B.card = p+q-1) :
    ∃ C : Circuit, FanInTwo C ∧ ReadsBack (k+2) C ∧ C.output < k+2+C.size ∧
      ∀ Z Y : Finset (Fin k), (B ⊆ Z → (Z \ Y).card < q → valX C C.output Y = true) ∧
        (Disjoint B Z → (Y \ Z).card < p → valX C C.output Y = false) := by
  obtain rfl : dk = instDecidableEqFin k := Subsingleton.elim _ _
  set Ts := (B.powersetCard p).toList with hTs
  set Ls := Ts.map Finset.toList with hLsd
  have hLs : ∀ l ∈ Ls, l.length = (p-1)+1 := by
    intro l hl
    obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hl
    rw [Finset.length_toList]
    have := (Finset.mem_powersetCard.1 (Finset.mem_toList.1 hT)).2
    omega
  have hN : 1 ≤ Ts.length := by
    rw [hTs, Finset.length_toList, Finset.card_powersetCard]
    exact Nat.choose_pos (by omega)
  have hlt : Ls.flatten.length = Ts.length * p := by
    rw [List.length_flatten]
    have : Ls.map List.length = Ts.map (fun _ => p) := by
      rw [hLsd, List.map_map]
      apply List.map_congr_left
      intro T hT
      simp only [Function.comp_apply, Finset.length_toList]
      exact (Finset.mem_powersetCard.1 (Finset.mem_toList.1 hT)).2
    rw [this, List.map_const', List.sum_replicate, smul_eq_mul]
  have hlen : (Ts.length - 1 + 1) * (p-1+1) ≤ Ls.flatten.length := by
    rw [hlt, Nat.sub_add_cancel hN, Nat.sub_add_cancel hp]
  have hgrp : ∀ i (hi : i < Ts.length), grp Ls.flatten (p-1) i = (Ts[i]).toList := by
    intro i hi
    unfold grp
    rw [grp_flatten (p-1) Ls hLs i (by simpa [hLsd] using hi)]
    simp [hLsd]
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := mainC_spec hlen 1 1
  refine ⟨mainC Ls.flatten (Ts.length - 1) (p-1), s1, s2, s3, ?_⟩
  intro Z Y
  constructor
  · intro hBZ hc
    apply (s5 Y).2
    have hc1 : (B \ Y).card < q :=
      lt_of_le_of_lt (Finset.card_le_card (Finset.sdiff_subset_sdiff hBZ le_rfl)) hc
    have hc2 : p ≤ (B ∩ Y).card := by
      have := Finset.card_sdiff_add_card_inter B Y
      omega
    obtain ⟨T, hTs', hTc⟩ := Finset.exists_subset_card_eq hc2
    have hTmem : T ∈ Ts := Finset.mem_toList.2
      (Finset.mem_powersetCard.2 ⟨hTs'.trans Finset.inter_subset_left, hTc⟩)
    obtain ⟨i, hi, hTi⟩ := List.mem_iff_getElem.1 hTmem
    refine ⟨i, by omega, ?_⟩
    rw [hgrp i hi, hTi]
    intro x hx
    exact (Finset.mem_inter.1 (hTs' (Finset.mem_toList.1 hx))).2
  · intro hBZ hc
    cases hv : valX (mainC Ls.flatten (Ts.length - 1) (p-1))
        (mainC Ls.flatten (Ts.length - 1) (p-1)).output Y with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨i, hi, hall⟩ := (s5 Y).1 hv
      have hi' : i < Ts.length := by omega
      rw [hgrp i hi'] at hall
      have hT := Finset.mem_powersetCard.1 (Finset.mem_toList.1 (List.getElem_mem hi'))
      have hsub : Ts[i] ⊆ Y \ Z := fun x hx => Finset.mem_sdiff.2
        ⟨hall x (Finset.mem_toList.2 hx), Finset.disjoint_left.1 hBZ (hT.1 hx)⟩
      have := Finset.card_le_card hsub
      omega

end Parts

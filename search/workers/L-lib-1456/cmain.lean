
section CountMain

variable {k : ℕ}

theorem erase_sub_iff (W a : Finset (Fin k)) (j : Fin k) : a ⊆ W.erase j ↔ a ⊆ W ∧ j ∉ a := by
  constructor
  · intro h
    refine ⟨fun x hx => Finset.mem_of_mem_erase (h hx), fun hj => ?_⟩
    have := h hj
    simp at this
  · rintro ⟨h1, h2⟩ x hx
    rw [Finset.mem_erase]
    exact ⟨fun e => h2 (e ▸ hx), h1 hx⟩

theorem count_main (W : Finset (Fin k)) (p q d : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hW : W.card = p + q - 1) (hd : 2^d = p*q) (hndvd : ¬ (p+q-1) ∣ p*q)
    (hG : Good d (W.powersetCard (p-1)) (W.powersetCard p)) : False := by
  obtain ⟨L, hlen, hdir, hcov, hsum⟩ := hG
  obtain ⟨a', rfl⟩ : ∃ a', p = a' + 1 := ⟨p - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', q = b' + 1 := ⟨q - 1, by omega⟩
  have hW' : W.card = a' + b' + 1 := by omega
  simp only [Nat.add_sub_cancel] at hsum hcov
  set A0 := W.powersetCard a' with hA0
  set B0 := W.powersetCard (a'+1) with hB0
  have fact : ∀ a ∈ A0, ∀ j, (j ∉ a ∧ insert j a ∈ B0) ↔ j ∈ W \ a := by
    intro a ha j
    rw [hA0, Finset.mem_powersetCard] at ha
    rw [hB0, Finset.mem_powersetCard, Finset.mem_sdiff, Finset.insert_subset_iff]
    constructor
    · rintro ⟨h1, ⟨h2, _⟩, _⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h2, ⟨h1, ha.1⟩, ?_⟩
      rw [Finset.card_insert_of_notMem h2, ha.2]
  set Ed := (A0 ×ˢ (Finset.univ : Finset (Fin k))).filter
    (fun x => x.2 ∉ x.1 ∧ insert x.2 x.1 ∈ B0) with hEd
  have hEdc : Ed.card = A0.card * (b'+1) := by
    rw [hEd, Finset.card_filter, Finset.sum_product]
    apply Finset.sum_const_nat
    intro a ha
    rw [← Finset.card_filter]
    have e1 : (Finset.univ.filter fun j => j ∉ a ∧ insert j a ∈ B0) = W \ a := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fact a ha j
    rw [e1]
    have hs : a ⊆ W := (Finset.mem_powersetCard.1 ha).1
    have hc : a.card = a' := (Finset.mem_powersetCard.1 ha).2
    have := Finset.card_sdiff_add_card_eq_card hs
    omega
  have hEj : ∀ j ∈ W, (Ed.filter (fun x => x.2 = j)).card = Nat.choose (a'+b') a' := by
    intro j hj
    have e1 : Ed.filter (fun x => x.2 = j) = ((W.erase j).powersetCard a') ×ˢ {j} := by
      ext ⟨a, j'⟩
      simp only [hEd, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
        Finset.mem_singleton, Finset.mem_powersetCard, erase_sub_iff]
      constructor
      · rintro ⟨⟨ha, h1, _⟩, rfl⟩
        rw [hA0, Finset.mem_powersetCard] at ha
        exact ⟨⟨⟨ha.1, h1⟩, ha.2⟩, rfl⟩
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, rfl⟩
        have ha : a ∈ A0 := by rw [hA0, Finset.mem_powersetCard]; exact ⟨h1, h3⟩
        exact ⟨⟨ha, (fact a ha j').2 (Finset.mem_sdiff.2 ⟨hj, h2⟩)⟩, rfl⟩
    rw [e1, Finset.card_product, Finset.card_singleton, mul_one, Finset.card_powersetCard,
      Finset.card_erase_of_mem hj, hW']
    rfl
  have hA0c : A0.card = Nat.choose (a'+b'+1) a' := by rw [hA0, Finset.card_powersetCard, hW']
  have hB0c : B0.card = Nat.choose (a'+b'+1) (a'+1) := by rw [hB0, Finset.card_powersetCard, hW']
  have id1 : A0.card * (b'+1) = (a'+b'+1) * Nat.choose (a'+b') a' := by
    have := Nat.add_one_mul_choose_eq (a'+b') b'
    rw [hA0c, Nat.choose_symm_of_eq_add (show a'+b'+1 = a' + (b'+1) by omega)]
    rw [show Nat.choose (a'+b') a' = Nat.choose (a'+b') b' from Nat.choose_symm_add]
    simpa [Nat.succ_eq_add_one] using this.symm
  have id2 : B0.card * (a'+1) = (a'+b'+1) * Nat.choose (a'+b') a' := by
    have := Nat.add_one_mul_choose_eq (a'+b') a'
    rw [hB0c]
    simpa [Nat.succ_eq_add_one] using this.symm
  -- per-direction bound
  have hdirb : ∀ j, (Ed.filter (fun x => x.2 = j)).card ≤
      (L.map (fun l => if l.2.2 = j then (edges l).card else 0)).sum := by
    intro j
    have := card_le_list_sum L (fun l => if l.2.2 = j then edges l else ∅)
      (Ed.filter (fun x => x.2 = j)) (by
        intro x hx
        simp only [hEd, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hx
        obtain ⟨⟨hx1, hx2, hx3⟩, hx4⟩ := hx
        obtain ⟨l, hl, h1, h2⟩ := hcov x.1 hx1 x.2 hx2 hx3
        have h5 := hdir l hl x.1 h1 x.2 hx2 h2
        refine ⟨l, hl, ?_⟩
        rw [if_pos (h5.symm.trans hx4)]
        simp only [edges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
        exact ⟨h1, hx2, h2⟩)
    refine le_trans this (le_of_eq ?_)
    congr 1
    apply List.map_congr_left
    intro l _
    split_ifs <;> simp
  have hsq : (L.map (fun l => (edges l).card ^ 2)).sum ≤ A0.card * B0.card :=
    le_trans (List.sum_le_sum (fun l hl => edges_sq l (hdir l hl))) hsum
  -- convert to Fin sums
  have c1 : ∀ f : Lf k → ℕ, (L.map f).sum = ∑ i : Fin L.length, f L[i.1] :=
    fun f => (Fin.sum_univ_fun_getElem L f).symm
  rw [c1] at hsq
  have hS1 : Ed.card ≤ ∑ i : Fin L.length, (edges L[i.1]).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ)
      (fun x _ => Finset.mem_univ _)]
    calc _ ≤ ∑ j, ∑ i : Fin L.length, (if L[i.1].2.2 = j then (edges L[i.1]).card else 0) := by
          apply Finset.sum_le_sum
          intro j _
          have := hdirb j
          rw [c1] at this
          exact this
      _ = _ := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          simp
  apply numeric L.length ((a'+1)*(b'+1)) Ed.card (a'+b'+1) (Nat.choose (a'+b') a')
    (fun i => (edges L[i.1]).card) (fun i => L[i.1].2.2) W
  · rw [← hd]; exact hlen
  · have : (a'+1)*(b'+1) * (A0.card * B0.card) = Ed.card ^ 2 := by
      have e2 : Ed.card = B0.card * (a'+1) := by rw [hEdc, id1, id2]
      have e3 : Ed.card ^ 2 = (A0.card * (b'+1)) * (B0.card * (a'+1)) := by
        rw [sq]; nth_rewrite 1 [hEdc]; rw [← e2]
      rw [e3]; ring
    rw [← this]
    exact Nat.mul_le_mul_left _ hsq
  · rw [hEdc, id1]
  · exact Nat.choose_pos (by omega)
  · omega
  · exact hW'
  · intro j hj
    have := hdirb j
    rw [c1, hEj j hj] at this
    exact this
  · exact hS1
  · have : a' + 1 + (b' + 1) - 1 = a' + b' + 1 := by omega
    rw [this] at hndvd
    exact hndvd

end CountMain

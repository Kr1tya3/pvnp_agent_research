
theorem bitsOf_equiv {d : Nat} (β : Fin d → Fin 2) : bitsOf (finFunctionFinEquiv β) = β := by
  simp [bitsOf]

theorem fin2_cases (c : Fin 2) : c = 0 ∨ c = 1 := by
  rcases c with ⟨c, hc⟩
  interval_cases c <;> simp

theorem fin3_cases (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by
  rcases c with ⟨c, hc⟩
  interval_cases c <;> simp

theorem sum_split_v {d : Nat} (g : Fin (2^d) → Nat) (v : Fin (2^d)) :
    ∑ w, g w = g v + ∑ w ∈ Finset.univ.erase v, g w :=
  (Finset.add_sum_erase _ _ (Finset.mem_univ v)).symm

theorem wt_port {p d : Nat} (shore : Finset (Fin p)) (f : Fin (2^d) → Fin p → Fin p) (W : Nat)
    (i : Fin p) : wt shore f W (port i) = 1 := rfl

theorem wt_sel {p d : Nat} (shore : Finset (Fin p)) (f : Fin (2^d) → Fin p → Fin p) (W : Nat)
    (k : Fin d) (c : Fin 3) : wt shore f W (sel k c) = if c = 0 then 2 * W else W := rfl

theorem wt_gad {p d : Nat} (shore : Finset (Fin p)) (f : Fin (2^d) → Fin p → Fin p) (W : Nat)
    (v : Fin (2^d)) (i : Fin p) (c : Fin 2) :
    wt shore f W (gad v i c) = if c = 0 then 1 else if pl shore f v i then 1 else 0 := rfl

theorem vio_pair (a b g0 g1 : Prop) [Decidable a] [Decidable b] [Decidable g0] [Decidable g1] (e1 : a ∨ g0) (e2 : g0 ∨ g1) (e3 : g1 ∨ b) :
    1 + (if ¬ a ∧ ¬ b then 1 else 0) ≤ (if g0 then 1 else 0) + (if g1 then 1 else 0) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases h0 : g0 <;> by_cases h1 : g1 <;> simp_all

theorem vio_pend (a g0 : Prop) [Decidable a] [Decidable g0] (e1 : a ∨ g0) :
    (if ¬ a then 1 else 0) ≤ (if g0 then 1 else 0) := by
  by_cases ha : a <;> by_cases h0 : g0 <;> simp_all

theorem ports_card {p d : Nat} (w : Vt p d → Nat) (hw : ∀ i, w (port i) = 1) (C : Finset (Vt p d)) :
    (∑ i : Fin p, if port i ∈ C then w (port i) else 0) =
      (Finset.univ.filter (fun i => port i ∈ C)).card := by
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : port i ∈ C <;> simp [h, hw]

set_option maxHeartbeats 4000000 in
theorem sum_off_ge {p d : Nat} (shore : Finset (Fin p)) (f : Fin (2^d) → Fin p → Fin p) :
    p ≤ ∑ v : Fin (2^d), off shore f v := by
  have := sum_split_v (off shore f) ⟨0, pow_pos (by norm_num) d⟩
  rw [off_ge] at this
  omega

theorem Kc_add {p d : Nat} (shore : Finset (Fin p)) (f : Fin (2^d) → Fin p → Fin p) :
    Kc shore f + p = 2 * Wb p d * d + ∑ v : Fin (2^d), off shore f v := by
  have := sum_off_ge shore f
  unfold Kc
  omega

set_option maxHeartbeats 4000000 in
theorem gadget_up {p d t : Nat} (shore : Finset (Fin p)) (f : Fin (2^d) → Fin p → Fin p)
    (anchor : Fin (2^d) → Finset (Fin p))
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (b : Nat)
    (v : Fin (2^d)) (X : Finset (Fin p)) (c : Nat) (hX : pat (f v) (anchor v) X)
    (hm : mr p X A F c) (hb : Kc shore f + c ≤ b) :
    joinedA p (adj shore f anchor) port (wt shore f (Wb p d)) A F b := by
  obtain ⟨C0, L0, I0, hI0, hXc, hA0, hc0⟩ := hm
  set Y := C0 ∪ L0 with hY
  let memC : Vt p d → Prop := fun a => match a with
    | Sum.inl i => i ∈ Y
    | Sum.inr (Sum.inl (k, c)) => if bitsOf v k = 1 then c = 0 else c ≠ 0
    | Sum.inr (Sum.inr (w', i, c)) => w' ≠ v ∨ (pl shore f v i ∧ (if i ∈ Y then c = 1 else c = 0))
  let Cα : Finset (Vt p d) := Finset.univ.filter memC
  have mport : ∀ i, port i ∈ Cα ↔ i ∈ Y := by intro i; simp [Cα, memC, port]
  have msel : ∀ k c, sel k c ∈ Cα ↔ (if bitsOf v k = 1 then c = 0 else c ≠ 0) := by
    intro k c; simp [Cα, memC, sel]
  have mgad : ∀ w' i c, gad w' i c ∈ Cα ↔
      (w' ≠ v ∨ (pl shore f v i ∧ (if i ∈ Y then c = 1 else c = 0))) := by
    intro w' i c; simp [Cα, memC, gad]
  have hnotX : ∀ i, i ∉ X → i ∈ Y := by
    intro i hi; rcases hXc i hi with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ h
  refine ⟨Cα, I0, ?_, hI0, ?_, ?_⟩
  · intro a b hab
    rcases hab with ⟨v', i, hpl, rfl, rfl⟩ | ⟨v', i, hpl, rfl, rfl⟩ | ⟨v', i, hpl, rfl, rfl⟩ |
      ⟨v', i, hfix, hanc, rfl, rfl⟩ | ⟨k, c, hc, rfl, rfl⟩ | ⟨v', i, c, k, rfl, rfl⟩
    · by_cases hv : v' = v
      · subst hv
        by_cases hiY : i ∈ Y
        · exact Or.inl ((mport i).mpr hiY)
        · right; rw [mgad]; right; exact ⟨hpl, by simp [hiY]⟩
      · right; rw [mgad]; exact Or.inl hv
    · by_cases hv : v' = v
      · subst hv
        by_cases hiY : i ∈ Y
        · right; rw [mgad]; right; exact ⟨hpl, by simp [hiY]⟩
        · left; rw [mgad]; right; exact ⟨hpl, by simp [hiY]⟩
      · left; rw [mgad]; exact Or.inl hv
    · by_cases hv : v' = v
      · subst hv
        by_cases hiY : i ∈ Y
        · left; rw [mgad]; right; exact ⟨hpl, by simp [hiY]⟩
        · right; rw [mport]
          have hiX : i ∈ X := by
            by_contra h; exact hiY (hnotX i h)
          have := hX i
          rw [if_neg hpl.1] at this
          exact hnotX _ (this.mp hiX)
      · left; rw [mgad]; exact Or.inl hv
    · by_cases hv : v' = v
      · subst hv
        left; rw [mport]
        apply hnotX
        have := hX i
        rw [if_pos hfix] at this
        intro h; exact hanc (this.mp h)
      · right; rw [mgad]; exact Or.inl hv
    · by_cases hbit : bitsOf v k = 1
      · left; rw [msel, if_pos hbit]
      · right; rw [msel, if_neg hbit]; exact hc
    · by_cases hv : v' = v
      · subst hv
        right
        unfold sw
        by_cases hbit : bitsOf v' k = 1
        · rw [if_pos hbit, msel, if_pos hbit]
        · rw [if_neg hbit, msel, if_neg hbit]
          split_ifs <;> decide
      · left; rw [mgad]; exact Or.inl hv
  · intro e he
    rcases hA0 e he with h | h
    · left; rw [mport]; exact Finset.mem_union_left _ h
    · right; exact h
  · -- cost
    have hsum := sum_decomp (wt shore f (Wb p d)) Cα
    have hports : (∑ i : Fin p, if port i ∈ Cα then wt shore f (Wb p d) (port i) else 0) =
        Y.card := by
      rw [ports_card _ (wt_port shore f _)]
      congr 1
      ext i; simp [mport]
    have hsel : (∑ k : Fin d, ∑ c : Fin 3, if sel k c ∈ Cα then wt shore f (Wb p d) (sel k c)
        else 0) = 2 * Wb p d * d := by
      have : ∀ k : Fin d, (∑ c : Fin 3, if sel k c ∈ Cα then wt shore f (Wb p d) (sel k c)
          else 0) = 2 * Wb p d := by
        intro k
        rw [Fin.sum_univ_three]
        simp only [msel]
        by_cases hbit : bitsOf v k = 1
        · simp [hbit, sel, wt]
        · simp [hbit, sel, wt]; ring
      rw [Finset.sum_congr rfl (fun k _ => this k)]
      simp [mul_comm]
    have hgad : (∑ w' : Fin (2^d), ∑ i : Fin p, ∑ c : Fin 2,
        if gad w' i c ∈ Cα then wt shore f (Wb p d) (gad w' i c) else 0) + p =
        ∑ w', off shore f w' := by
      rw [sum_split_v _ v, sum_split_v (off shore f) v, off_ge shore f v]
      have hrest : ∀ w' ∈ Finset.univ.erase v, (∑ i : Fin p, ∑ c : Fin 2,
          if gad w' i c ∈ Cα then wt shore f (Wb p d) (gad w' i c) else 0) = off shore f w' := by
        intro w' hw'
        have hne : w' ≠ v := Finset.ne_of_mem_erase hw'
        unfold off
        apply Finset.sum_congr rfl
        intro i _
        rw [Fin.sum_univ_two]
        simp only [mgad, hne, ne_eq, not_false_eq_true, true_or, if_true]
        simp [gad, wt]
      have hv : (∑ i : Fin p, ∑ c : Fin 2,
          if gad v i c ∈ Cα then wt shore f (Wb p d) (gad v i c) else 0) =
          ∑ i : Fin p, (if pl shore f v i then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Fin.sum_univ_two]
        simp only [mgad, ne_eq, not_true_eq_false, false_or]
        by_cases hp : pl shore f v i
        · by_cases hiY : i ∈ Y
          · simp [hp, hiY, gad, wt]
          · simp [hp, hiY, gad, wt]
        · simp [hp]
      rw [Finset.sum_congr rfl hrest, hv]
      ring
    have hY : Y.card ≤ C0.card + L0.card := Finset.card_union_le _ _
    have hoffv : p ≤ ∑ w', off shore f w' := by
      rw [sum_split_v (off shore f) v, off_ge shore f v]; omega
    unfold Kc at hb
    omega

set_option maxHeartbeats 4000000 in
theorem gadget_down {p q d t : Nat} (hp : 0 < p) (shore : Finset (Fin p))
    (f : Fin (2^d) → Fin p → Fin p) (anchor : Fin (2^d) → Finset (Fin p))
    (hf : ∀ v i, f v (f v i) = i)
    (hsh : ∀ v i, f v i ≠ i → (i ∈ shore ↔ f v i ∉ shore))
    (ha : ∀ v i, f v i ≠ i → (i ∈ anchor v ↔ f v i ∉ anchor v))
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (b : Nat)
    (hj : joinedA p (adj shore f anchor) port (wt shore f (Wb p d)) A F b) :
    ∃ v X c, pat (f v) (anchor v) X ∧ mr p X A F c ∧ Kc shore f + c ≤ b := by
  obtain ⟨C, I, hC, hI, hA, hcost⟩ := hj
  set W := Wb p d with hW
  have hsum := sum_decomp (wt shore f W) C
  set Y := Finset.univ.filter (fun i => port i ∈ C) with hY
  have hports : (∑ i : Fin p, if port i ∈ C then wt shore f W (port i) else 0) = Y.card := by
    exact ports_card _ (wt_port shore f _) C
  have hselk : ∀ k : Fin d, 2 * W ≤ ∑ c : Fin 3, if sel k c ∈ C then wt shore f W (sel k c)
      else 0 := by
    intro k
    rw [Fin.sum_univ_three]
    have e1 := hC (sel k 0) (sel k 1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, 1, by decide, rfl, rfl⟩)))))
    have e2 := hC (sel k 0) (sel k 2) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, 2, by decide, rfl, rfl⟩)))))
    simp only [wt_sel]
    by_cases h0 : sel k 0 ∈ C
    · simp only [h0, if_true]
      split_ifs <;> simp_all <;> omega
    · have h1 : sel k 1 ∈ C := e1.resolve_left h0
      have h2 : sel k 2 ∈ C := e2.resolve_left h0
      simp only [h0, h1, h2, if_true, if_false]
      simp; omega
  have hoffsum := sum_off_le shore f
  have hgad_nonneg : 0 ≤ (∑ w' : Fin (2^d), ∑ i : Fin p, ∑ c : Fin 2,
      if gad w' i c ∈ C then wt shore f W (gad w' i c) else 0) := Nat.zero_le _
  by_cases himp : ∃ k, sel k 0 ∈ C ∧ (sel k 1 ∈ C ∨ sel k 2 ∈ C)
  · obtain ⟨k0, hk0, hk1⟩ := himp
    have hselk0 : 3 * W ≤ ∑ c : Fin 3, if sel k0 c ∈ C then wt shore f W (sel k0 c) else 0 := by
      rw [Fin.sum_univ_three]
      simp only [hk0, if_true, wt_sel]
      rcases hk1 with h | h
      · simp only [h, if_true]; split_ifs <;> simp_all <;> omega
      · simp only [h, if_true]; split_ifs <;> simp_all <;> omega
    have hseltot : 2 * W * d + W ≤ ∑ k : Fin d, ∑ c : Fin 3,
        if sel k c ∈ C then wt shore f W (sel k c) else 0 := by
      calc 2 * W * d + W = ∑ k : Fin d, (2 * W + if k = k0 then W else 0) := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp [mul_comm]
        _ ≤ _ := by
            apply Finset.sum_le_sum
            intro k _
            by_cases hk : k = k0
            · subst hk; simp only [if_true]; omega
            · simp only [hk, if_false]; have := hselk k; omega
    refine ⟨⟨0, pow_pos (by norm_num) d⟩, anchor _, p + I.card,
      pat_self _ _ (ha _), ⟨Finset.univ, ∅, I, hI, fun i _ => Or.inl (Finset.mem_univ i),
        fun e _ => Or.inl (Finset.mem_univ _), by simp⟩, ?_⟩
    unfold Kc
    rw [← hW]
    have : W = 2^d * (2 * p) + 1 := rfl
    have : p ≤ 2^d * (2 * p) := by
      have : 1 ≤ 2^d := Nat.one_le_two_pow
      nlinarith
    omega
  · push Not at himp
    let β : Fin d → Fin 2 := fun k => if sel k 0 ∈ C then 1 else 0
    let v : Fin (2^d) := finFunctionFinEquiv β
    have hbits : bitsOf v = β := bitsOf_equiv β
    have hseltot : 2 * W * d ≤ ∑ k : Fin d, ∑ c : Fin 3,
        if sel k c ∈ C then wt shore f W (sel k c) else 0 := by
      calc 2 * W * d = ∑ _k : Fin d, 2 * W := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum (fun k _ => hselk k)
    -- off masks are fully covered
    have hforced : ∀ w', w' ≠ v → ∀ i c, gad w' i c ∈ C := by
      intro w' hw' i c
      have hk : ∃ k, bitsOf w' k ≠ β k := by
        by_contra h
        push Not at h
        apply hw'
        apply finFunctionFinEquiv.symm.injective
        rw [show finFunctionFinEquiv.symm v = β from hbits]
        exact funext h
      obtain ⟨k, hk⟩ := hk
      have e := hC (gad w' i c) (sw shore f w' i c k)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨w', i, c, k, rfl, rfl⟩)))))
      rcases e with e | e
      · exact e
      · exfalso
        unfold sw at e
        by_cases hb1 : bitsOf w' k = 1
        · rw [if_pos hb1] at e
          have : β k = 1 := by simp only [β, e, if_true]
          exact hk (hb1.trans this.symm)
        · rw [if_neg hb1] at e
          have hb0 : β k ≠ 0 := by
            intro h0; apply hk; rw [h0]
            rcases fin2_cases (bitsOf w' k) with h | h
            · exact h
            · exact absurd h hb1
          have hs0 : sel k 0 ∈ C := by
            by_contra hs; exact hb0 (by simp only [β, hs, if_false])
          have := himp k hs0
          split_ifs at e
          · exact this.1 e
          · exact this.2 e
    have hrest : ∀ w' ∈ Finset.univ.erase v, (∑ i : Fin p, ∑ c : Fin 2,
        if gad w' i c ∈ C then wt shore f W (gad w' i c) else 0) = off shore f w' := by
      intro w' hw'
      have hne : w' ≠ v := Finset.ne_of_mem_erase hw'
      unfold off
      apply Finset.sum_congr rfl
      intro i _
      rw [Fin.sum_univ_two]
      simp only [hforced w' hne, if_true]
      simp [gad, wt]
    -- violations at the selected mask
    let viol : Fin p → Nat := fun i =>
      if pl shore f v i then (if port i ∉ C ∧ port (f v i) ∉ C then 1 else 0)
      else if f v i = i ∧ i ∉ anchor v then (if port i ∉ C then 1 else 0) else 0
    have hvgad : ∑ i : Fin p, ((if pl shore f v i then 1 else 0) + viol i) ≤
        ∑ i : Fin p, ∑ c : Fin 2, if gad v i c ∈ C then wt shore f W (gad v i c) else 0 := by
      apply Finset.sum_le_sum
      intro i _
      rw [Fin.sum_univ_two]
      by_cases hp : pl shore f v i
      · have e1 := hC (port i) (gad v i 0) (Or.inl ⟨v, i, hp, rfl, rfl⟩)
        have e2 := hC (gad v i 0) (gad v i 1) (Or.inr (Or.inl ⟨v, i, hp, rfl, rfl⟩))
        have e3 := hC (gad v i 1) (port (f v i)) (Or.inr (Or.inr (Or.inl ⟨v, i, hp, rfl, rfl⟩)))
        have hw0 : wt shore f W (gad v i 0) = 1 := by rw [wt_gad]; simp
        have hw1 : wt shore f W (gad v i 1) = 1 := by rw [wt_gad]; simp [hp]
        simp only [viol, if_pos hp]
        have := vio_pair _ _ _ _ e1 e2 e3
        split_ifs at this ⊢ <;> simp_all
      · simp only [viol, hp, if_false]
        by_cases hfx : f v i = i ∧ i ∉ anchor v
        · have e1 := hC (port i) (gad v i 0) (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, i, hfx.1, hfx.2, rfl, rfl⟩))))
          have hw0 : wt shore f W (gad v i 0) = 1 := by rw [wt_gad]; simp
          rw [if_pos hfx]
          have := vio_pend _ _ e1
          have h2 : 0 ≤ (if gad v i 1 ∈ C then wt shore f W (gad v i 1) else 0) := Nat.zero_le _
          rw [hw0]
          omega
        · simp only [hfx, if_false]
          omega
    -- the mask set
    let X : Finset (Fin p) := Finset.univ.filter (fun i =>
      if f v i = i then i ∈ anchor v else if i ∈ shore then (i ∉ Y ∧ f v i ∈ Y)
      else ¬ (f v i ∉ Y ∧ i ∈ Y))
    have hmemX : ∀ i, i ∈ X ↔ (if f v i = i then i ∈ anchor v else if i ∈ shore then
        (i ∉ Y ∧ f v i ∈ Y) else ¬ (f v i ∉ Y ∧ i ∈ Y)) := by
      intro i; simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
    have hXpat : pat (f v) (anchor v) X := by
      intro i
      by_cases hfi : f v i = i
      · rw [if_pos hfi, hmemX, if_pos hfi]
      · rw [if_neg hfi]
        have hffi : f v (f v i) = i := hf v i
        have hfne : f v (f v i) ≠ f v i := by rw [hffi]; exact fun h => hfi h.symm
        have hs := hsh v i hfi
        rw [hmemX, hmemX, if_neg hfi, if_neg hfne, hffi]
        by_cases hi : i ∈ shore
        · have : f v i ∉ shore := hs.mp hi
          rw [if_pos hi, if_neg this]
          exact not_not.symm
        · have : f v i ∈ shore := by by_contra h; exact hi (hs.mpr h)
          rw [if_neg hi, if_pos this]
    obtain ⟨Z, hZ⟩ : ∃ Z : Finset (Fin p), Z = (Finset.univ \ X) \ Y := ⟨_, rfl⟩
    have hZviol : Z.card ≤ ∑ i : Fin p, viol i := by
      have hsub : Z ⊆ Finset.univ.filter (fun i => viol i = 1) := by
        intro i hi
        rw [hZ, Finset.mem_sdiff, Finset.mem_sdiff, hmemX] at hi
        have hiY' : port i ∉ C := by
          intro h; exact hi.2 (by simp [Y, h])
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        obtain ⟨⟨_, hiX⟩, hiY⟩ := hi
        by_cases hfi : f v i = i
        · rw [if_pos hfi] at hiX
          have hp : ¬ pl shore f v i := fun h => h.1 hfi
          simp only [viol, hp, if_false, hfi, hiX, not_false_eq_true, and_self, if_true, hiY']
        · rw [if_neg hfi] at hiX
          by_cases hs : i ∈ shore
          · rw [if_pos hs] at hiX
            have hp : pl shore f v i := ⟨hfi, hs⟩
            have : port (f v i) ∉ C := by
              intro h; exact hiX ⟨hiY, by simp [Y, h]⟩
            simp only [viol, hp, if_true, hiY', this, not_false_eq_true, and_self]
          · rw [if_neg hs] at hiX
            exfalso
            exact hiX (fun h => hiY h.2)
      refine (Finset.card_le_card hsub).trans ?_
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      apply Finset.sum_le_sum
      intro i _
      split_ifs with h
      · omega
      · omega
    have hmr : mr p X A F ((Y ∪ Z).card + I.card) := by
      refine ⟨Y ∪ Z, ∅, I, hI, ?_, ?_, by simp⟩
      · intro i hi
        left
        by_cases hiY : i ∈ Y
        · exact Finset.mem_union_left _ hiY
        · exact Finset.mem_union_right _ (by simp [hZ, hi, hiY])
      · intro e he
        rcases hA e he with h | h
        · left; exact Finset.mem_union_left _ (by simp [Y, h])
        · right; exact h
    refine ⟨v, X, _, hXpat, hmr, ?_⟩
    have hU := Finset.card_union_le Y Z
    have hgsplit : (∑ w' : Fin (2^d), ∑ i : Fin p, ∑ c : Fin 2,
        if gad w' i c ∈ C then wt shore f W (gad w' i c) else 0) =
        (∑ i : Fin p, ∑ c : Fin 2, if gad v i c ∈ C then wt shore f W (gad v i c) else 0) +
        ∑ w' ∈ Finset.univ.erase v, off shore f w' := by
      rw [sum_split_v _ v, Finset.sum_congr rfl hrest]
    have hoffs : (∑ w' : Fin (2^d), off shore f w') =
        off shore f v + ∑ w' ∈ Finset.univ.erase v, off shore f w' := sum_split_v _ v
    rw [off_ge shore f v] at hoffs
    have hsplit2 : ∑ i : Fin p, ((if pl shore f v i then 1 else 0) + viol i) =
        ∑ i : Fin p, (if pl shore f v i then 1 else 0) + ∑ i : Fin p, viol i :=
      Finset.sum_add_distrib
    have hK := Kc_add shore f
    rw [← hW] at hK
    omega

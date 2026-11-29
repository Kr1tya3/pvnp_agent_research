
section Induct

variable {k : ℕ}

def Sep (f : Finset (Fin k) → Bool) (A B : Finset (Finset (Fin k))) : Prop :=
  ∃ c, (∀ a ∈ A, f a = c) ∧ (∀ b ∈ B, f b = !c)

theorem sep_of {f f' : Finset (Fin k) → Bool} {A B : Finset (Finset (Fin k))}
    (h : ∀ T, f T = f' T) (hs : Sep f A B) : Sep f' A B := by
  obtain ⟨c, h1, h2⟩ := hs
  exact ⟨c, fun a ha => (h a).symm.trans (h1 a ha), fun b hb => (h b).symm.trans (h2 b hb)⟩

theorem sep_not {f : Finset (Fin k) → Bool} {A B : Finset (Finset (Fin k))}
    (hs : Sep (fun T => !f T) A B) : Sep f A B := by
  obtain ⟨c, h1, h2⟩ := hs
  refine ⟨!c, fun a ha => ?_, fun b hb => ?_⟩
  · have := h1 a ha; cases c <;> cases h : f a <;> simp_all
  · have := h2 b hb; cases c <;> cases h : f b <;> simp_all

theorem good_empty {t : ℕ} {A B : Finset (Finset (Fin k))} (h : ∀ a ∈ A, ∀ b ∈ B, False) :
    Good t A B :=
  ⟨[], by simp, by simp, fun a ha _ _ hb => (h a ha _ hb).elim, by simp⟩

theorem good_const {t : ℕ} {A B : Finset (Finset (Fin k))} (f : Finset (Fin k) → Bool) (c0 : Bool)
    (hf : ∀ T, f T = c0) (hs : Sep f A B) : Good t A B := by
  obtain ⟨c, h1, h2⟩ := hs
  apply good_empty
  intro a ha b hb
  have e1 := h1 a ha
  have e2 := h2 b hb
  rw [hf] at e1 e2
  revert e1 e2
  cases c <;> cases c0 <;> simp

theorem good_mono {t t' : ℕ} {A B : Finset (Finset (Fin k))} (h : Good t A B) (ht : t ≤ t') :
    Good t' A B := by
  obtain ⟨L, h1, h2, h3, h4⟩ := h
  exact ⟨L, le_trans h1 (Nat.pow_le_pow_right (by norm_num) ht), h2, h3, h4⟩

theorem good_leaf {t : ℕ} {A B : Finset (Finset (Fin k))} (f : Finset (Fin k) → Bool) (j : Fin k)
    (hf : ∀ T j', j' ∉ T → f (insert j' T) ≠ f T → j' = j) (hs : Sep f A B) : Good t A B := by
  obtain ⟨c, h1, h2⟩ := hs
  refine ⟨[(A, B, j)], by simpa using Nat.one_le_two_pow, ?_, ?_, by simp [area]⟩
  · intro l hl
    simp only [List.mem_singleton] at hl
    subst hl
    intro a ha j' hj' hb
    apply hf a j' hj'
    rw [h1 a ha, h2 _ hb]
    cases c <;> simp
  · intro a ha j' _ hb
    exact ⟨(A, B, j), by simp, ha, hb⟩

theorem good_splitA {t1 t2 : ℕ} {A B : Finset (Finset (Fin k))} (P : Finset (Fin k) → Prop)
    [DecidablePred P] (h1 : Good t1 (A.filter P) B) (h2 : Good t2 (A.filter (fun a => ¬ P a)) B) :
    Good (max t1 t2 + 1) A B := by
  obtain ⟨L1, a1, b1, c1, d1⟩ := h1
  obtain ⟨L2, a2, b2, c2, d2⟩ := h2
  refine ⟨L1 ++ L2, ?_, ?_, ?_, ?_⟩
  · rw [List.length_append, pow_succ]
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (le_max_left t1 t2)
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (le_max_right t1 t2)
    omega
  · intro l hl
    rcases List.mem_append.1 hl with h | h
    · exact b1 l h
    · exact b2 l h
  · intro a ha j hj hb
    by_cases hP : P a
    · obtain ⟨l, hl, x⟩ := c1 a (Finset.mem_filter.2 ⟨ha, hP⟩) j hj hb
      exact ⟨l, List.mem_append_left _ hl, x⟩
    · obtain ⟨l, hl, x⟩ := c2 a (Finset.mem_filter.2 ⟨ha, hP⟩) j hj hb
      exact ⟨l, List.mem_append_right _ hl, x⟩
  · rw [List.map_append, List.sum_append]
    have e := Finset.card_filter_add_card_filter_not (s := A) P
    calc _ ≤ (A.filter P).card * B.card + (A.filter (fun a => ¬ P a)).card * B.card :=
          Nat.add_le_add d1 d2
      _ = A.card * B.card := by rw [← Nat.add_mul, e]

theorem good_splitB {t1 t2 : ℕ} {A B : Finset (Finset (Fin k))} (P : Finset (Fin k) → Prop)
    [DecidablePred P] (h1 : Good t1 A (B.filter P)) (h2 : Good t2 A (B.filter (fun a => ¬ P a))) :
    Good (max t1 t2 + 1) A B := by
  obtain ⟨L1, a1, b1, c1, d1⟩ := h1
  obtain ⟨L2, a2, b2, c2, d2⟩ := h2
  refine ⟨L1 ++ L2, ?_, ?_, ?_, ?_⟩
  · rw [List.length_append, pow_succ]
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (le_max_left t1 t2)
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (le_max_right t1 t2)
    omega
  · intro l hl
    rcases List.mem_append.1 hl with h | h
    · exact b1 l h
    · exact b2 l h
  · intro a ha j hj hb
    by_cases hP : P (insert j a)
    · obtain ⟨l, hl, x⟩ := c1 a ha j hj (Finset.mem_filter.2 ⟨hb, hP⟩)
      exact ⟨l, List.mem_append_left _ hl, x⟩
    · obtain ⟨l, hl, x⟩ := c2 a ha j hj (Finset.mem_filter.2 ⟨hb, hP⟩)
      exact ⟨l, List.mem_append_right _ hl, x⟩
  · rw [List.map_append, List.sum_append]
    have e := Finset.card_filter_add_card_filter_not (s := B) P
    calc _ ≤ A.card * (B.filter P).card + A.card * (B.filter (fun a => ¬ P a)).card :=
          Nat.add_le_add d1 d2
      _ = A.card * B.card := by rw [← Nat.mul_add, e]

theorem good_gate (g : Gate) (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : g.inputs.length ≤ 2) (v : ℕ → Finset (Fin k) → Bool) (τ : ℕ → ℕ)
    (hIH : ∀ i ∈ g.inputs, ∀ A B, Sep (v i) A B → Good (τ i) A B)
    (W : List ℕ) (hW : ∀ i ∈ g.inputs, W.getD i 0 = τ i)
    (A B : Finset (Finset (Fin k)))
    (hs : Sep (fun T => g.op.eval (g.inputs.map fun i => v i T)) A B) :
    Good (Ftime 1 1 W g) A B := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases ins with _ | ⟨i1, _ | ⟨i2, _ | ⟨i3, rest⟩⟩⟩
  · exact good_const _ (op.eval []) (fun T => rfl) hs
  · have t1 := hW i1 (by simp)
    have t1' : W[i1]?.getD 0 = τ i1 := by simpa [List.getD_eq_getElem?_getD] using t1
    have IH1 := hIH i1 (by simp)
    rcases hop with rfl | rfl | rfl
    · have e : Ftime 1 1 W ⟨GateOp.and, [i1]⟩ = τ i1 + 1 := by simp [Ftime, t1, t1']
      rw [e]
      exact good_mono (IH1 A B (sep_of (fun T => by simp [GateOp.eval]) hs)) (by omega)
    · have e : Ftime 1 1 W ⟨GateOp.or, [i1]⟩ = τ i1 + 1 := by simp [Ftime, t1, t1']
      rw [e]
      exact good_mono (IH1 A B (sep_of (fun T => by simp [GateOp.eval]) hs)) (by omega)
    · have e : Ftime 1 1 W ⟨GateOp.not, [i1]⟩ = τ i1 := by simp [Ftime, t1, t1']
      rw [e]
      exact IH1 A B (sep_not (sep_of (fun T => by simp [GateOp.eval]) hs))
  · have t1 := hW i1 (by simp)
    have t1' : W[i1]?.getD 0 = τ i1 := by simpa [List.getD_eq_getElem?_getD] using t1
    have t2 := hW i2 (by simp)
    have t2' : W[i2]?.getD 0 = τ i2 := by simpa [List.getD_eq_getElem?_getD] using t2
    have IH1 := hIH i1 (by simp)
    have IH2 := hIH i2 (by simp)
    rcases hop with rfl | rfl | rfl
    · have e : Ftime 1 1 W ⟨GateOp.and, [i1, i2]⟩ = max (τ i1) (τ i2) + 1 := by simp [Ftime, t1, t2, t1', t2']
      rw [e]
      obtain ⟨c, h1, h2⟩ := hs
      simp only [List.map_cons, List.map_nil, GateOp.eval] at h1 h2
      cases c
      · apply good_splitA (fun a => v i1 a = false)
        · apply IH1
          refine ⟨false, fun a ha => (Finset.mem_filter.1 ha).2, fun b hb => ?_⟩
          have := h2 b hb; simp_all
        · apply IH2
          refine ⟨false, fun a ha => ?_, fun b hb => ?_⟩
          · obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
            have := h1 a ha1; simp_all
          · have := h2 b hb; simp_all
      · apply good_splitB (fun b => v i1 b = false)
        · apply IH1
          refine ⟨true, fun a ha => ?_, fun b hb => (Finset.mem_filter.1 hb).2⟩
          have := h1 a ha; simp_all
        · apply IH2
          refine ⟨true, fun a ha => ?_, fun b hb => ?_⟩
          · have := h1 a ha; simp_all
          · obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
            have := h2 b hb1; simp_all
    · have e : Ftime 1 1 W ⟨GateOp.or, [i1, i2]⟩ = max (τ i1) (τ i2) + 1 := by simp [Ftime, t1, t2, t1', t2']
      rw [e]
      obtain ⟨c, h1, h2⟩ := hs
      simp only [List.map_cons, List.map_nil, GateOp.eval] at h1 h2
      cases c
      · apply good_splitB (fun b => v i1 b = true)
        · apply IH1
          refine ⟨false, fun a ha => ?_, fun b hb => (Finset.mem_filter.1 hb).2⟩
          have := h1 a ha; simp_all
        · apply IH2
          refine ⟨false, fun a ha => ?_, fun b hb => ?_⟩
          · have := h1 a ha; simp_all
          · obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
            have := h2 b hb1; simp_all
      · apply good_splitA (fun a => v i1 a = true)
        · apply IH1
          refine ⟨true, fun a ha => (Finset.mem_filter.1 ha).2, fun b hb => ?_⟩
          have := h2 b hb; simp_all
        · apply IH2
          refine ⟨true, fun a ha => ?_, fun b hb => ?_⟩
          · obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
            have := h1 a ha1; simp_all
          · have := h2 b hb; simp_all
    · have e : Ftime 1 1 W ⟨GateOp.not, [i1, i2]⟩ = τ i1 := by simp [Ftime, t1, t1']
      rw [e]
      exact IH1 A B (sep_not (sep_of (fun T => by simp [GateOp.eval]) hs))
  · simp at hlen

noncomputable def tmW (D : Circuit) (k w : ℕ) : ℕ := (sfold (Ftime 1 1) (List.replicate (k+2) 0) D.gates).getD w 0

theorem wire_good (D : Circuit) (hf : FanInTwo D) (hr : ReadsBack (k+2) D) (X : Finset (Fin k)) :
    ∀ w A B, Sep (fun T => valX D w (X ∪ T)) A B → Good (tmW D k w) A B := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
  intro A B hs
  by_cases hw : w < k
  · apply good_leaf _ ⟨w, hw⟩ _ hs
    intro T j' hj' hne
    have e : ∀ Y : Finset (Fin k), valX D w Y = decide ((⟨w, hw⟩ : Fin k) ∈ Y) := by
      intro Y
      show value D (inpX Y) w = _
      rw [value_input _ _ (by rw [inpX_length]; omega), inpX_lt]
    rw [e, e] at hne
    by_contra hc
    apply hne
    have : (⟨w, hw⟩ : Fin k) ≠ j' := fun h => hc h.symm
    simp [Finset.mem_union, Finset.mem_insert, this]
  by_cases hw2 : w < k + 2
  · apply good_const _ (decide (w = k+1)) _ hs
    intro T
    show value D (inpX (X ∪ T)) w = _
    rw [value_input _ _ (by rw [inpX_length]; omega)]
    rcases (show w = k ∨ w = k+1 by omega) with rfl | rfl
    · rw [inpX_k]; simp
    · rw [inpX_k1]; simp
  by_cases hm : w - (k+2) < D.gates.length
  · obtain ⟨m, rfl⟩ : ∃ m, w = (k+2) + m := ⟨w - (k+2), by omega⟩
    have hm' : m < D.gates.length := by omega
    have hreads : ∀ m' (hm : m' < D.gates.length), ∀ j ∈ D.gates[m'].inputs, j < (k+2) + m' :=
      reads_get hr
    have hval : ∀ T, valX D (k+2+m) (X ∪ T) = Fval (D.wires (inpX (X ∪ T))) D.gates[m] := by
      intro T
      unfold valX
      rw [wires_sfold]
      have := sfold_gate Fval false Fval_loc (inpX (X ∪ T)) D.gates
        (by intro m' hm'' j hj; rw [inpX_length]; exact hreads m' hm'' j hj) m hm'
      rw [inpX_length] at this
      exact this
    have htm : tmW D k (k+2+m) =
        Ftime 1 1 (sfold (Ftime 1 1) (List.replicate (k+2) 0) D.gates) D.gates[m] := by
      unfold tmW
      have := sfold_gate (Ftime 1 1) 0 (Ftime_loc 1 1) (List.replicate (k+2) 0) D.gates
        (by intro m' hm'' j hj; simp only [List.length_replicate]; exact hreads m' hm'' j hj) m hm'
      simpa using this
    rw [htm]
    obtain ⟨hop, hl⟩ := hf _ (List.getElem_mem hm')
    apply good_gate D.gates[m] hop hl (fun i T => valX D i (X ∪ T)) (tmW D k)
    · intro i hi A' B' hs'
      exact ih i (hreads m hm' i hi) A' B' hs'
    · intro i _
      rfl
    · refine sep_of ?_ hs
      intro T
      rw [hval]
      rfl
  · apply good_const _ false _ hs
    intro T
    unfold valX
    rw [wires_sfold]
    exact sfold_beyond _ _ _ _ (by rw [inpX_length]; omega)

theorem fast_contra (D : Circuit) (hf : FanInTwo D) (hr : ReadsBack (k+2) D)
    (X W : Finset (Fin k)) (p q d : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (hW : W.card = p + q - 1)
    (hd : 2^d = p*q) (hndvd : ¬ (p+q-1) ∣ p*q) (hdel : delayX k 1 1 D ≤ d)
    (h0 : ∀ T ∈ W.powersetCard (p-1), valX D D.output (X ∪ T) = false)
    (h1 : ∀ T ∈ W.powersetCard p, valX D D.output (X ∪ T) = true) : False :=
  count_main W p q d hp hq hW hd hndvd
    (good_mono (wire_good D hf hr X D.output _ _ ⟨false, h0, h1⟩) hdel)

end Induct

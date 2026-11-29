
/-! ## the adaptive reading algorithm -/

abbrev St (k : Nat) := (Fin k → Nat) × (Fin k → Nat) × Nat × Nat

noncomputable def am {k : Nat} (hk : 0 < k) (score : Fin k → Nat → Nat) (cur : Fin k → Nat) :
    Fin k :=
  Classical.choose (Finset.exists_max_image Finset.univ (fun j => score j (cur j))
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩)

theorem am_spec {k : Nat} (hk : 0 < k) (score : Fin k → Nat → Nat) (cur : Fin k → Nat)
    (j : Fin k) : score j (cur j) ≤ score (am hk score cur) (cur (am hk score cur)) :=
  (Classical.choose_spec (Finset.exists_max_image Finset.univ (fun j => score j (cur j))
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩)).2 j (Finset.mem_univ _)

noncomputable def tgt {k : Nat} (hk : 0 < k) (score : Fin k → Nat → Nat) (st : St k) : Fin k :=
  if h : st.2.2.1 < k then ⟨st.2.2.1, h⟩ else am hk score st.1

noncomputable def step {k : Nat} (hk : 0 < k) (score : Fin k → Nat → Nat) (st : St k) :
    Option Nat → St k
  | none => (st.1, st.2.1, st.2.2.1, st.2.2.2 + 1)
  | some b => (Function.update st.1 (tgt hk score st) b,
      Function.update st.2.1 (tgt hk score st) st.2.2.2, st.2.2.1 + 1, st.2.2.2 + 1)

def init (k : Nat) : St k := (fun _ => 0, fun _ => 0, 0, 0)

noncomputable def stOf {k : Nat} (hk : 0 < k) (score : Fin k → Nat → Nat)
    (h : List (Option Nat)) : St k :=
  h.foldl (step hk score) (init k)

noncomputable def maxsc {k : Nat} (hk : 0 < k) (score : Fin k → Nat → Nat) (st : St k) : Nat :=
  score (am hk score st.1) (st.1 (am hk score st.1))

def pre (m : Nat) (o : Fin m → Option Nat) (i : Nat) : List (Option Nat) :=
  ((List.finRange m).take i).map o

noncomputable def decA {k : Nat} (hk : 0 < k) (score : Fin k → Nat → Nat) (m L : Nat)
    (o : Fin m → Option Nat) : Nat :=
  if h : ((Finset.range (m+1)).filter (fun i => k ≤ (stOf hk score (pre m o i)).2.2.1 ∧
      (stOf hk score (pre m o i)).2.2.1 ≤ k + L)).Nonempty then
    ((Finset.range (m+1)).filter (fun i => k ≤ (stOf hk score (pre m o i)).2.2.1 ∧
      (stOf hk score (pre m o i)).2.2.1 ≤ k + L)).inf' h
      (fun i => maxsc hk score (stOf hk score (pre m o i)))
  else 0

def oN (m : Nat) (o : Fin m → Option Nat) (j : Nat) : Option Nat :=
  if h : j < m then o ⟨j, h⟩ else none

theorem pre_succ (m : Nat) (o : Fin m → Option Nat) (i : Nat) (hi : i < m) :
    pre m o (i + 1) = pre m o i ++ [oN m o i] := by
  unfold pre oN
  rw [dif_pos hi, List.take_succ]
  have hl : i < (List.finRange m).length := by simpa using hi
  rw [List.getElem?_eq_getElem hl]
  simp

theorem st_succ {k : Nat} (hk : 0 < k) (score : Fin k → Nat → Nat) (m : Nat)
    (o : Fin m → Option Nat) (i : Nat) (hi : i < m) :
    stOf hk score (pre m o (i + 1)) = step hk score (stOf hk score (pre m o i)) (oN m o i) := by
  rw [pre_succ m o i hi]
  unfold stOf
  rw [List.foldl_append]
  rfl


theorem ivt (g : Nat → Nat) (h0 : g 0 = 0) (hs : ∀ i, g (i + 1) ≤ g i + 1) (M c : Nat)
    (hM : c ≤ g M) : ∃ i ≤ M, g i = c := by
  induction M with
  | zero => exact ⟨0, le_rfl, by omega⟩
  | succ M ih =>
    by_cases h : c ≤ g M
    · obtain ⟨i, hi, hgi⟩ := ih h
      exact ⟨i, by omega, hgi⟩
    · have := hs M
      exact ⟨M + 1, le_rfl, by omega⟩


noncomputable def sg {k : Nat} (hk : 0 < k) (score : Fin k → Nat → Nat) (m : Nat)
    (o : Fin m → Option Nat) (i : Nat) : St k := stOf hk score (pre m o i)

theorem sg_none {k : Nat} (hk : 0 < k) (score : Fin k → Nat → Nat) (m : Nat)
    (o : Fin m → Option Nat) (i : Nat) (hi : i < m) (h : oN m o i = none) :
    sg hk score m o (i+1) = ((sg hk score m o i).1, (sg hk score m o i).2.1,
      (sg hk score m o i).2.2.1, (sg hk score m o i).2.2.2 + 1) := by
  unfold sg; rw [st_succ hk score m o i hi, h]; rfl

theorem sg_some {k : Nat} (hk : 0 < k) (score : Fin k → Nat → Nat) (m : Nat)
    (o : Fin m → Option Nat) (i : Nat) (hi : i < m) (b : Nat) (h : oN m o i = some b) :
    sg hk score m o (i+1) =
      (Function.update (sg hk score m o i).1 (tgt hk score (sg hk score m o i)) b,
       Function.update (sg hk score m o i).2.1 (tgt hk score (sg hk score m o i))
         (sg hk score m o i).2.2.2,
       (sg hk score m o i).2.2.1 + 1, (sg hk score m o i).2.2.2 + 1) := by
  unfold sg; rw [st_succ hk score m o i hi, h]; rfl

theorem sg_big {k : Nat} (hk : 0 < k) (score : Fin k → Nat → Nat) (m : Nat)
    (o : Fin m → Option Nat) (i : Nat) (hi : m ≤ i) :
    sg hk score m o i = sg hk score m o m := by
  unfold sg pre
  rw [List.take_of_length_le (by simpa using hi), List.take_of_length_le (by simp)]

theorem sg_zero {k : Nat} (hk : 0 < k) (score : Fin k → Nat → Nat) (m : Nat)
    (o : Fin m → Option Nat) : sg hk score m o 0 = init k := by
  unfold sg pre stOf; simp

theorem cnt_step {k : Nat} (hk : 0 < k) (score : Fin k → Nat → Nat) (m : Nat)
    (o : Fin m → Option Nat) (i : Nat) :
    (sg hk score m o (i+1)).2.2.1 = (sg hk score m o i).2.2.1 +
      (if i < m ∧ oN m o i ≠ none then 1 else 0) := by
  by_cases hi : i < m
  · cases h : oN m o i with
    | none => rw [sg_none hk score m o i hi h]; simp
    | some b => rw [sg_some hk score m o i hi b h]; simp [hi]
  · rw [sg_big hk score m o (i+1) (by omega), sg_big hk score m o i (by omega)]
    simp [hi]

theorem cnt_mono {k : Nat} (hk : 0 < k) (score : Fin k → Nat → Nat) (m : Nat)
    (o : Fin m → Option Nat) (i i' : Nat) (h : i ≤ i') :
    (sg hk score m o i).2.2.1 ≤ (sg hk score m o i').2.2.1 := by
  induction i' with
  | zero => have : i = 0 := by omega
            subst this; exact le_rfl
  | succ i' ih =>
    rcases Nat.lt_or_eq_of_le h with h' | h'
    · have := ih (by omega); rw [cnt_step]; omega
    · subst h'; exact le_rfl

theorem len_eq {k : Nat} (hk : 0 < k) (score : Fin k → Nat → Nat) (m : Nat)
    (o : Fin m → Option Nat) (i : Nat) (hi : i ≤ m) : (sg hk score m o i).2.2.2 = i := by
  induction i with
  | zero => rw [sg_zero]; rfl
  | succ i ih =>
    cases h : oN m o i with
    | none => rw [sg_none hk score m o i (by omega) h]; simp [ih (by omega)]
    | some b => rw [sg_some hk score m o i (by omega) b h]; simp [ih (by omega)]

theorem cnt_total {k : Nat} (hk : 0 < k) (score : Fin k → Nat → Nat) (m : Nat)
    (o : Fin m → Option Nat) (i : Nat) (hi : i ≤ m) :
    (sg hk score m o i).2.2.1 = (Finset.univ.filter (fun j : Fin m => j.val < i ∧ o j ≠ none)).card := by
  induction i with
  | zero => rw [sg_zero]; simp [init]
  | succ i ih =>
    rw [cnt_step, ih (by omega)]
    have hi' : i < m := by omega
    have : Finset.univ.filter (fun j : Fin m => j.val < i + 1 ∧ o j ≠ none) =
        Finset.univ.filter (fun j : Fin m => j.val < i ∧ o j ≠ none) ∪
        (if o ⟨i, hi'⟩ ≠ none then {⟨i, hi'⟩} else ∅) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      split_ifs with hh
      · simp only [Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h1) with h3 | h3
          · exact Or.inl ⟨h3, h2⟩
          · exact Or.inr (Fin.ext h3)
        · rintro (⟨h1, h2⟩ | rfl)
          · exact ⟨by omega, h2⟩
          · exact ⟨by simp, hh⟩
      · simp only [Finset.notMem_empty, or_false]
        constructor
        · rintro ⟨h1, h2⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h1) with h3 | h3
          · exact ⟨h3, h2⟩
          · exfalso; apply hh
            have : j = ⟨i, hi'⟩ := Fin.ext h3
            rw [← this]; exact h2
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    rw [this, Finset.card_union_of_disjoint]
    · have hoN : oN m o i = o ⟨i, hi'⟩ := by simp [oN, hi']
      rw [hoN]
      split_ifs with h1 h2 h2 <;> simp_all
    · split_ifs
      · rw [Finset.disjoint_singleton_right]
        simp
      · exact Finset.disjoint_empty_right _

theorem inv_pos {k : Nat} (hk : 0 < k) (score : Fin k → Nat → Nat) (m : Nat)
    (o : Fin m → Option Nat) (i : Nat) (hi : i ≤ m) :
    ∀ g : Fin k, g.val < (sg hk score m o i).2.2.1 →
      (sg hk score m o i).2.1 g < i ∧
      oN m o ((sg hk score m o i).2.1 g) = some ((sg hk score m o i).1 g) ∧
      tgt hk score (sg hk score m o ((sg hk score m o i).2.1 g)) = g := by
  induction i with
  | zero => intro g hg; rw [sg_zero] at hg; simp [init] at hg
  | succ i ih =>
    intro g hg
    have hi' : i < m := by omega
    cases h : oN m o i with
    | none =>
      rw [sg_none hk score m o i hi' h] at hg ⊢
      simp only at hg ⊢
      obtain ⟨a1, a2, a3⟩ := ih (by omega) g hg
      exact ⟨by omega, a2, a3⟩
    | some b =>
      rw [sg_some hk score m o i hi' b h] at hg ⊢
      simp only at hg ⊢
      by_cases hgt : g = tgt hk score (sg hk score m o i)
      · subst hgt
        simp only [Function.update_self]
        rw [len_eq hk score m o i (by omega)]
        exact ⟨by omega, h, rfl⟩
      · rw [Function.update_of_ne hgt, Function.update_of_ne hgt]
        have hg' : g.val < (sg hk score m o i).2.2.1 := by
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hg) with h3 | h3
          · exact h3
          · exfalso; apply hgt
            unfold tgt
            rw [dif_pos (by omega)]
            exact Fin.ext h3
        obtain ⟨a1, a2, a3⟩ := ih (by omega) g hg'
        exact ⟨by omega, a2, a3⟩

theorem pos_mono {k : Nat} (hk : 0 < k) (score : Fin k → Nat → Nat) (m : Nat)
    (o : Fin m → Option Nat) (i i' : Nat) (hii : i ≤ i') (hi' : i' ≤ m) (g : Fin k)
    (hg : g.val < (sg hk score m o i).2.2.1) :
    (sg hk score m o i).2.1 g ≤ (sg hk score m o i').2.1 g := by
  induction i' with
  | zero => have : i = 0 := by omega
            subst this; exact le_rfl
  | succ i' ih =>
    rcases Nat.lt_or_eq_of_le hii with h' | h'
    · have hi2 : i' < m := by omega
      have := ih (by omega) (by omega)
      have hg2 : g.val < (sg hk score m o i').2.2.1 :=
        lt_of_lt_of_le hg (cnt_mono hk score m o i i' (by omega))
      have hp := (inv_pos hk score m o i' (by omega) g hg2).1
      cases h : oN m o i' with
      | none => rw [sg_none hk score m o i' hi2 h]; exact this
      | some b =>
        rw [sg_some hk score m o i' hi2 b h]
        simp only
        by_cases hgt : g = tgt hk score (sg hk score m o i')
        · subst hgt; simp only [Function.update_self]
          rw [len_eq hk score m o i' (by omega)]; omega
        · rw [Function.update_of_ne hgt]; exact this
    · subst h'; exact le_rfl

theorem const_run {k : Nat} (hk : 0 < k) (score : Fin k → Nat → Nat) (m : Nat)
    (o : Fin m → Option Nat) (i i' : Nat) (hii : i ≤ i') (hi' : i' ≤ m)
    (hn : ∀ j, i ≤ j → j < i' → oN m o j = none) :
    (sg hk score m o i').1 = (sg hk score m o i).1 ∧
      (sg hk score m o i').2.2.1 = (sg hk score m o i).2.2.1 := by
  induction i' with
  | zero => have : i = 0 := by omega
            subst this; exact ⟨rfl, rfl⟩
  | succ i' ih =>
    rcases Nat.lt_or_eq_of_le hii with h' | h'
    · have hi2 : i' < m := by omega
      obtain ⟨a1, a2⟩ := ih (by omega) (by omega) (fun j h1 h2 => hn j h1 (by omega))
      rw [sg_none hk score m o i' hi2 (hn i' (by omega) (by omega))]
      exact ⟨a1, a2⟩
    · subst h'; exact ⟨rfl, rfl⟩

theorem tgt_eq_am {k : Nat} (hk : 0 < k) (score : Fin k → Nat → Nat) (st : St k)
    (h : k ≤ st.2.2.1) : tgt hk score st = am hk score st.1 := by
  unfold tgt; rw [dif_neg (by omega)]

theorem alg_correct {k : Nat} (hk : 0 < k) (score : Fin k → Nat → Nat)
    (hanti : ∀ j b b', b ≤ b' → score j b' ≤ score j b)
    (m L Hh z : Nat) (hm : k + L + z ≤ m)
    (o : Fin m → Option Nat) (val : Fin k → Nat) (v : Fin m → Nat)
    (hv : ∀ j : Fin m, v j = val (tgt hk score (stOf hk score (pre m o j.val))))
    (Rt : Nat) (h1 : ∀ g, score g (val g) ≤ Rt)
    (h2 : 0 < Rt → ∃ Dg : Finset (Fin k), Hh + 1 ≤ Dg.card ∧ ∀ g ∈ Dg, Rt ≤ score g (val g))
    (hz : (Finset.univ.filter (fun j => o j = none)).card ≤ z)
    (hhigh : (Finset.univ.filter (fun j => ∃ b, o j = some b ∧ v j < b)).card ≤ Hh)
    (hlow : (Finset.univ.filter (fun j => ∃ b, o j = some b ∧ b < v j)).card ≤ L) :
    decA hk score m L o = Rt := by
  have hv' : ∀ j (hj : j < m), v ⟨j, hj⟩ = val (tgt hk score (sg hk score m o j)) :=
    fun j hj => hv ⟨j, hj⟩
  have hoN : ∀ j (hj : j < m), oN m o j = o ⟨j, hj⟩ := fun j hj => by simp [oN, hj]
  have hcntm : k + L ≤ (sg hk score m o m).2.2.1 := by
    rw [cnt_total hk score m o m le_rfl]
    have h1 : (Finset.univ.filter (fun j : Fin m => j.val < m ∧ o j ≠ none)) =
        Finset.univ.filter (fun j => ¬ (o j = none)) := by
      ext j; simp [j.isLt]
    rw [h1]
    have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (fun j : Fin m => o j = none)
    simp only [Finset.card_univ, Fintype.card_fin] at h2
    omega
  have hcs : ∀ i, (sg hk score m o (i+1)).2.2.1 ≤ (sg hk score m o i).2.2.1 + 1 := by
    intro i; rw [cnt_step]; split_ifs <;> omega
  have hc0 : (sg hk score m o 0).2.2.1 = 0 := by rw [sg_zero]; rfl
  let highN : Finset Nat := (Finset.univ.filter (fun j => ∃ b, o j = some b ∧ v j < b)).image
    Fin.val
  let lowN : Finset Nat := (Finset.univ.filter (fun j => ∃ b, o j = some b ∧ b < v j)).image
    Fin.val
  have hhighN : highN.card ≤ Hh := Finset.card_image_le.trans hhigh
  have hlowN : lowN.card ≤ L := Finset.card_image_le.trans hlow
  -- (a)
  have hA : ∀ i ≤ m, k ≤ (sg hk score m o i).2.2.1 → Rt ≤ maxsc hk score (sg hk score m o i) := by
    intro i hi hki
    rcases Nat.eq_zero_or_pos Rt with h0 | hpos
    · omega
    obtain ⟨Dg, hDc, hDg⟩ := h2 hpos
    by_contra hlt
    push Not at hlt
    have hall : ∀ g ∈ Dg, (sg hk score m o i).2.1 g ∈ highN := by
      intro g hg
      obtain ⟨a1, a2, a3⟩ := inv_pos hk score m o i hi g (by have := g.isLt; omega)
      have hp : (sg hk score m o i).2.1 g < m := by omega
      simp only [highN, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨_, hp⟩, ?_, rfl⟩
      rw [hoN _ hp] at a2
      refine ⟨_, a2, ?_⟩
      rw [hv' _ hp, a3]
      by_contra hle
      push Not at hle
      have e1 := hanti g _ _ hle
      have e2 := am_spec hk score (sg hk score m o i).1 g
      have e3 := hDg g hg
      unfold maxsc at hlt
      omega
    have hcard : Dg.card ≤ highN.card := by
      apply Finset.card_le_card_of_injOn (fun g => (sg hk score m o i).2.1 g)
      · intro g hg; exact hall g hg
      · intro g hg g' hg' heq
        have e1 := (inv_pos hk score m o i hi g (by have := g.isLt; omega)).2.2
        have e2 := (inv_pos hk score m o i hi g' (by have := g'.isLt; omega)).2.2
        simp only at heq
        rw [heq] at e1
        exact e1.symm.trans e2
    omega
  -- (b)
  have hB : ∃ i ≤ m, (k ≤ (sg hk score m o i).2.2.1 ∧ (sg hk score m o i).2.2.1 ≤ k + L) ∧
      maxsc hk score (sg hk score m o i) ≤ Rt := by
    by_contra hcon
    push Not at hcon
    have hex : ∀ s : Fin (L+1), ∃ i ≤ m, (sg hk score m o i).2.2.1 = k + s.val :=
      fun s => ivt (fun i => (sg hk score m o i).2.2.1) hc0 hcs m _ (by have := s.isLt; omega)
    choose I hIm hIc using hex
    let g : Fin (L+1) → Fin k := fun s => am hk score (sg hk score m o (I s)).1
    let π : Fin (L+1) → Nat := fun s => (sg hk score m o (I s)).2.1 (g s)
    have hπ : ∀ s, π s < I s ∧ oN m o (π s) = some ((sg hk score m o (I s)).1 (g s)) ∧
        tgt hk score (sg hk score m o (π s)) = g s := by
      intro s
      exact inv_pos hk score m o (I s) (hIm s) (g s) (by have := (g s).isLt; rw [hIc s]; omega)
    have hlowmem : ∀ s, π s ∈ lowN := by
      intro s
      obtain ⟨a1, a2, a3⟩ := hπ s
      have hp : π s < m := by have := hIm s; omega
      simp only [lowN, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨_, hp⟩, ?_, rfl⟩
      rw [hoN _ hp] at a2
      refine ⟨_, a2, ?_⟩
      rw [hv' _ hp, a3]
      have hlt := hcon (I s) (hIm s) ⟨by rw [hIc s]; omega, by rw [hIc s]; omega⟩
      unfold maxsc at hlt
      have e3 := h1 (g s)
      by_contra hle
      push Not at hle
      have e1 := hanti (g s) _ _ hle
      simp only [g] at e1 e3
      omega
    have hI_lt : ∀ s s' : Fin (L+1), s < s' → I s < I s' := by
      intro s s' hss
      by_contra h
      push Not at h
      have := cnt_mono hk score m o (I s') (I s) h
      rw [hIc s, hIc s'] at this
      have : s.val < s'.val := hss
      omega
    have hne : ∀ s s' : Fin (L+1), s < s' → π s ≠ π s' := by
      intro s s' hss heq
      have hlt := hI_lt s s' hss
      by_cases hg : g s = g s'
      · -- find the first reading after I s
        have hexj : ∃ j, I s ≤ j ∧ j < I s' ∧ oN m o j ≠ none := by
          by_contra hnone
          push Not at hnone
          have := (const_run hk score m o (I s) (I s') hlt.le (hIm s')
            (fun j h1 h2 => hnone j h1 h2)).2
          rw [hIc s, hIc s'] at this
          have : s.val < s'.val := hss
          omega
        let τ := Nat.find hexj
        have hτ : I s ≤ τ ∧ τ < I s' ∧ oN m o τ ≠ none := Nat.find_spec hexj
        have hτmin : ∀ j, I s ≤ j → j < τ → oN m o j = none := by
          intro j h1 h2
          by_contra hc
          exact Nat.find_min hexj h2 ⟨h1, by omega, hc⟩
        have hcr := const_run hk score m o (I s) τ hτ.1 (by have := hIm s'; omega) hτmin
        have htg : tgt hk score (sg hk score m o τ) = g s := by
          rw [tgt_eq_am hk score _ (by rw [hcr.2, hIc s]; omega), hcr.1]
        obtain ⟨b, hb⟩ : ∃ b, oN m o τ = some b := Option.ne_none_iff_exists'.mp hτ.2.2
        have hτm : τ < m := by have := hIm s'; omega
        have hpos1 : (sg hk score m o (τ+1)).2.1 (g s) = τ := by
          rw [sg_some hk score m o τ hτm b hb]
          simp only
          rw [← htg, Function.update_self, len_eq hk score m o τ hτm.le]
        have hcnt1 : (g s).val < (sg hk score m o (τ+1)).2.2.1 := by
          have := cnt_mono hk score m o (I s) (τ+1) (by omega)
          have := (g s).isLt
          rw [hIc s] at *
          omega
        have hmono := pos_mono hk score m o (τ+1) (I s') (by omega) (hIm s') (g s) hcnt1
        rw [hpos1] at hmono
        have e1 := (hπ s).1
        have : π s' = (sg hk score m o (I s')).2.1 (g s) := by simp only [π, hg]
        omega
      · apply hg
        have e1 := (hπ s).2.2
        have e2 := (hπ s').2.2
        rw [heq] at e1
        exact e1.symm.trans e2
    have hcard : (Finset.univ : Finset (Fin (L+1))).card ≤ lowN.card := by
      apply Finset.card_le_card_of_injOn π
      · intro s _; exact hlowmem s
      · intro s _ s' _ heq
        by_contra hss
        rcases lt_or_gt_of_ne hss with h | h
        · exact hne s s' h heq
        · exact hne s' s h heq.symm
    simp at hcard
    omega
  -- conclusion
  obtain ⟨i0, hi0, hi0c⟩ := ivt (fun i => (sg hk score m o i).2.2.1) hc0 hcs m k (by omega)
  have hne : ((Finset.range (m+1)).filter (fun i => k ≤ (stOf hk score (pre m o i)).2.2.1 ∧
      (stOf hk score (pre m o i)).2.2.1 ≤ k + L)).Nonempty := by
    refine ⟨i0, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by change k ≤ (sg hk score m o i0).2.2.1; omega,
      by change (sg hk score m o i0).2.2.1 ≤ k + L; omega⟩
  unfold decA
  rw [dif_pos hne]
  apply le_antisymm
  · obtain ⟨i, hi, hic, hmx⟩ := hB
    refine le_trans (Finset.inf'_le _ ?_) hmx
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hic⟩
  · apply Finset.le_inf'
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    exact hA i (by omega) hi.2.1

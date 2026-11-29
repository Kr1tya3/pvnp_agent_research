
/-! ## pair lemma -/

def opM {p : Nat} (T X Y : Finset (Fin p)) : Finset (Fin p) := (X ∩ Y) ∪ ((X ∪ Y) \ T)
def opJ {p : Nat} (T X Y : Finset (Fin p)) : Finset (Fin p) := (X ∩ Y) ∪ ((X ∪ Y) ∩ T)

def ple {p : Nat} (T X Y : Finset (Fin p)) : Prop := X ∩ T ⊆ Y ∩ T ∧ Y \ T ⊆ X \ T

def pat {p : Nat} (f : Fin p → Fin p) (anchor X : Finset (Fin p)) : Prop :=
  ∀ i, if f i = i then (i ∈ X ↔ i ∈ anchor) else (i ∈ X ↔ f i ∉ X)

theorem opM_le_left {p : Nat} (T X Y : Finset (Fin p)) : ple T (opM T X Y) X := by
  constructor
  · intro i hi; simp only [opM, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hi ⊢; tauto
  · intro i hi; simp only [opM, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hi ⊢; tauto

theorem opM_le_right {p : Nat} (T X Y : Finset (Fin p)) : ple T (opM T X Y) Y := by
  constructor
  · intro i hi; simp only [opM, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hi ⊢; tauto
  · intro i hi; simp only [opM, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hi ⊢; tauto

theorem ple_refl {p : Nat} (T X : Finset (Fin p)) : ple T X X := ⟨le_rfl, le_rfl⟩

theorem ple_eq {p : Nat} (T X Y : Finset (Fin p)) (h : ple T X Y) (hc : X.card = Y.card)
    (hm : (X ∩ T).card = (Y ∩ T).card) : X = Y := by
  have h1 : X ∩ T = Y ∩ T := Finset.eq_of_subset_of_card_le h.1 (by omega)
  have hX := Finset.card_inter_add_card_sdiff X T
  have hY := Finset.card_inter_add_card_sdiff Y T
  have h2 : Y \ T = X \ T := Finset.eq_of_subset_of_card_le h.2 (by omega)
  ext i
  by_cases hi : i ∈ T
  · have := congrArg (fun S => i ∈ S) h1
    simp [hi] at this; exact this
  · have := congrArg (fun S => i ∈ S) h2
    simp [hi] at this; exact this.symm

theorem ple_lt {p : Nat} (T X Y : Finset (Fin p)) (h : ple T X Y) (hc : X.card = Y.card)
    (hne : X ≠ Y) : (X ∩ T).card < (Y ∩ T).card := by
  have := Finset.card_le_card h.1
  rcases Nat.lt_or_eq_of_le this with h' | h'
  · exact h'
  · exact absurd (ple_eq T X Y h hc h') hne

/-- least element of a meet-closed nonempty family of q-sets -/
theorem exists_least {p q : Nat} (T : Finset (Fin p)) (S : Finset (Finset (Fin p)))
    (hne : S.Nonempty) (hcard : ∀ X ∈ S, X.card = q)
    (hM : ∀ X ∈ S, ∀ Y ∈ S, opM T X Y ∈ S) : ∃ m ∈ S, ∀ Y ∈ S, ple T m Y := by
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image S (fun X => (X ∩ T).card) hne
  refine ⟨m, hm, fun Y hY => ?_⟩
  have h1 := hM m hm Y hY
  have h2 : opM T m Y = m := by
    apply ple_eq T _ _ (opM_le_left T m Y) (by rw [hcard _ h1, hcard _ hm])
    have := hmin _ h1
    have := Finset.card_le_card (opM_le_left T m Y).1
    omega
  rw [← h2]; exact opM_le_right T m Y

theorem prop3 {a b c d e : Prop} (h1 : a ↔ (c ↔ d)) (h2 : b ↔ (c ↔ e)) (h3 : d ↔ ¬ e) :
    (a ↔ ¬ b) := by tauto

theorem prop_iff_not {a b : Prop} (ha : a) (hb : ¬ b) : (a ↔ ¬ b) := by tauto

theorem prop_iff_not' {a b : Prop} (ha : ¬ a) (hb : b) : (a ↔ ¬ b) := by tauto

theorem pair_lemma {p q : Nat} (T : Finset (Fin p)) (S : Finset (Finset (Fin p)))
    (hne : S.Nonempty) (hcard : ∀ X ∈ S, X.card = q)
    (hM : ∀ X ∈ S, ∀ Y ∈ S, opM T X Y ∈ S) :
    ∃ (f : Fin p → Fin p) (anchor : Finset (Fin p)), anchor.card = q ∧ (∀ i, f (f i) = i) ∧
      (∀ i, f i ≠ i → (i ∈ T ↔ f i ∉ T) ∧ (i ∈ anchor ↔ f i ∉ anchor)) ∧
      ∀ X ∈ S, pat f anchor X := by
  -- signatures
  let sig : Fin p → Finset (Finset (Fin p)) := fun i => S.filter (fun X => (i ∈ X ↔ i ∈ T))
  let vary : Fin p → Prop := fun i => ∃ X ∈ S, ∃ Y ∈ S, i ∈ X ∧ i ∉ Y
  have hsigM : ∀ i, ∀ X ∈ sig i, ∀ Y ∈ sig i, opM T X Y ∈ sig i := by
    intro i X hX Y hY
    simp only [sig, Finset.mem_filter] at hX hY ⊢
    refine ⟨hM X hX.1 Y hY.1, ?_⟩
    simp only [opM, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hsigU : ∀ i, ∀ X ∈ sig i, ∀ Y ∈ S, ple T X Y → Y ∈ sig i := by
    intro i X hX Y hY hle
    simp only [sig, Finset.mem_filter] at hX ⊢
    refine ⟨hY, ?_⟩
    by_cases hi : i ∈ T
    · have : i ∈ X := hX.2.mpr hi
      have : i ∈ Y ∩ T := hle.1 (Finset.mem_inter.mpr ⟨this, hi⟩)
      simp only [Finset.mem_inter] at this
      exact ⟨fun _ => hi, fun _ => this.1⟩
    · have : i ∉ X := fun h => hi (hX.2.mp h)
      have : i ∉ Y := fun h => this (Finset.mem_sdiff.mp (hle.2 (Finset.mem_sdiff.mpr ⟨h, hi⟩))).1
      tauto
  have hsigne : ∀ i, vary i → (sig i).Nonempty := by
    intro i ⟨X, hX, Y, hY, hiX, hiY⟩
    by_cases hi : i ∈ T
    · exact ⟨X, by simp [sig, hX, hiX, hi]⟩
    · exact ⟨Y, by simp [sig, hY, hiY, hi]⟩
  have hsigcard : ∀ i, ∀ X ∈ sig i, X.card = q := fun i X hX =>
    hcard X (Finset.mem_filter.mp hX).1
  -- least element of each signature
  have hleast : ∀ i, vary i → ∃ m ∈ sig i, ∀ Y ∈ sig i, ple T m Y := fun i hi =>
    exists_least T (sig i) (hsigne i hi) (hsigcard i) (hsigM i)
  let mm : Fin p → Finset (Fin p) := fun i =>
    if h : vary i then Classical.choose (hleast i h) else ∅
  have hmm_mem : ∀ i, vary i → mm i ∈ sig i := by
    intro i hi
    simp only [mm, dif_pos hi]
    exact (Classical.choose_spec (hleast i hi)).1
  have hmm_le : ∀ i, vary i → ∀ Y ∈ sig i, ple T (mm i) Y := by
    intro i hi
    simp only [mm, dif_pos hi]
    exact (Classical.choose_spec (hleast i hi)).2
  have hsig_iff : ∀ i, vary i → ∀ Y ∈ S, (Y ∈ sig i ↔ ple T (mm i) Y) := by
    intro i hi Y hY
    exact ⟨fun h => hmm_le i hi Y h, fun h => hsigU i _ (hmm_mem i hi) Y hY h⟩
  have hmmS : ∀ i, vary i → mm i ∈ S := fun i hi => (Finset.mem_filter.mp (hmm_mem i hi)).1
  -- membership through signatures
  have hmemsig : ∀ i, vary i → ∀ Y ∈ S, (i ∈ Y ↔ (ple T (mm i) Y ↔ i ∈ T)) := by
    intro i hi Y hY
    rw [← hsig_iff i hi Y hY]
    simp only [sig, Finset.mem_filter, hY, true_and]
    tauto
  -- global least element
  obtain ⟨bot, hbot, hbotle⟩ := exists_least T S hne hcard hM
  -- counting
  let V : Finset (Fin p) := Finset.univ.filter vary
  let eps : Fin p → ℤ := fun i => if i ∈ T then 1 else -1
  let Phi : Finset (Fin p) → ℤ := fun X => ∑ i ∈ V, if ple T (mm i) X then eps i else 0
  have hcardX : ∀ X ∈ S, (X.card : ℤ) =
      ((Finset.univ.filter (fun i => ¬ vary i ∧ i ∈ bot)).card : ℤ) +
      ((V.filter (fun i => i ∉ T)).card : ℤ) + Phi X := by
    intro X hX
    have h1 : (X.card : ℤ) = ∑ i : Fin p, (if i ∈ X then (1 : ℤ) else 0) := by
      rw [Finset.sum_boole]; simp
    have h2 : ∀ i, (if i ∈ X then (1 : ℤ) else 0) =
        (if ¬ vary i ∧ i ∈ bot then 1 else 0) + (if vary i ∧ i ∉ T then 1 else 0) +
        (if vary i then (if ple T (mm i) X then eps i else 0) else 0) := by
      intro i
      by_cases hv : vary i
      · have := hmemsig i hv X hX
        by_cases hT : i ∈ T <;> by_cases hp : ple T (mm i) X <;> simp_all [eps]
      · have hconst : i ∈ X ↔ i ∈ bot := by
          constructor
          · intro h; by_contra h'; exact hv ⟨X, hX, bot, hbot, h, h'⟩
          · intro h; by_contra h'; exact hv ⟨bot, hbot, X, hX, h, h'⟩
        simp [hv, hconst]
    rw [h1, Finset.sum_congr rfl (fun i _ => h2 i), Finset.sum_add_distrib,
      Finset.sum_add_distrib]
    congr 1
    · congr 1
      · rw [Finset.sum_boole]
      · rw [Finset.sum_boole]
        simp only [V, Finset.filter_filter]
    · simp only [Phi, V, Finset.sum_filter]
  have hPhi_const : ∀ X ∈ S, Phi X = Phi bot := by
    intro X hX
    have := hcardX X hX
    have h2 := hcardX bot hbot
    rw [hcard X hX] at this
    rw [hcard bot hbot] at h2
    linarith
  have hPhi_bot : Phi bot = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hv : vary i := (Finset.mem_filter.mp hi).2
    split_ifs with hp
    · exfalso
      have hall : ∀ Y ∈ S, Y ∈ sig i := fun Y hY =>
        hsigU i bot ((hsig_iff i hv bot hbot).mpr hp) Y hY (hbotle Y hY)
      obtain ⟨X, hX, Y, hY, hiX, hiY⟩ := hv
      have h1 := (Finset.mem_filter.mp (hall X hX)).2
      have h2 := (Finset.mem_filter.mp (hall Y hY)).2
      tauto
    · rfl
  -- fibre decomposition
  let delta : Finset (Fin p) → ℤ := fun m => ∑ i ∈ V.filter (fun i => mm i = m), eps i
  have hPhi_fib : ∀ X, Phi X = ∑ m ∈ S.filter (fun m => ple T m X), delta m := by
    intro X
    have hmaps : ∀ i ∈ V.filter (fun i => ple T (mm i) X), mm i ∈ S.filter (fun m => ple T m X) := by
      intro i hi
      simp only [V, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_filter]
      exact ⟨hmmS i hi.1, hi.2⟩
    calc Phi X = ∑ i ∈ V.filter (fun i => ple T (mm i) X), eps i := by
          simp only [Phi]; exact (Finset.sum_filter _ _).symm
      _ = ∑ m ∈ S.filter (fun m => ple T m X),
            ∑ i ∈ (V.filter (fun i => ple T (mm i) X)).filter (fun i => mm i = m), eps i :=
          (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      _ = _ := by
          apply Finset.sum_congr rfl
          intro m hm
          have hm' := (Finset.mem_filter.mp hm).2
          simp only [delta]
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext i
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
          · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3 ▸ hm'⟩, h3⟩
  have hdelta : ∀ m ∈ S, delta m = 0 := by
    intro m hm
    induction hk : (m ∩ T).card using Nat.strong_induction_on generalizing m with
    | _ k ih =>
      have h0 : Phi m = 0 := by rw [hPhi_const m hm, hPhi_bot]
      rw [hPhi_fib m] at h0
      have hmem : m ∈ S.filter (fun m' => ple T m' m) := Finset.mem_filter.mpr ⟨hm, ple_refl T m⟩
      rw [← Finset.add_sum_erase _ _ hmem] at h0
      have hz : ∑ x ∈ (S.filter (fun m' => ple T m' m)).erase m, delta x = 0 := by
        apply Finset.sum_eq_zero
        intro m' hm'
        simp only [Finset.mem_erase, Finset.mem_filter] at hm'
        exact ih _ (hk ▸ ple_lt T m' m hm'.2.2 (by rw [hcard _ hm'.2.1, hcard _ hm]) hm'.1)
          m' hm'.2.1 rfl
      linarith
  -- equal fibres
  let P : Finset (Fin p) := V.filter (fun i => i ∈ T)
  let N : Finset (Fin p) := V.filter (fun i => i ∉ T)
  have hfib : ∀ m : Finset (Fin p), (P.filter (fun i => mm i = m)).card =
      (N.filter (fun i => mm i = m)).card := by
    intro m
    by_cases hm : m ∈ S
    · have h := hdelta m hm
      simp only [delta, eps] at h
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const] at h
      simp only [nsmul_eq_mul, mul_one, mul_neg] at h
      have e1 : ((V.filter (fun i => mm i = m)).filter (fun i => i ∈ T)) =
          P.filter (fun i => mm i = m) := by
        ext i; simp only [P, Finset.mem_filter]; tauto
      have e2 : ((V.filter (fun i => mm i = m)).filter (fun i => ¬ i ∈ T)) =
          N.filter (fun i => mm i = m) := by
        ext i; simp only [N, Finset.mem_filter]; tauto
      rw [e1, e2] at h
      omega
    · have e : ∀ R : Finset (Fin p), R ⊆ V → R.filter (fun i => mm i = m) = ∅ := by
        intro R hR
        apply Finset.filter_eq_empty_iff.mpr
        intro i hi heq
        have : vary i := (Finset.mem_filter.mp (hR hi)).2
        exact hm (heq ▸ hmmS i this)
      rw [e P (Finset.filter_subset _ _), e N (Finset.filter_subset _ _)]
  -- the bijection
  let gP : {i // i ∈ P} → Finset (Fin p) := fun x => mm x.val
  let gN : {i // i ∈ N} → Finset (Fin p) := fun x => mm x.val
  have hcardfib : ∀ m, Fintype.card {x : {i // i ∈ P} // gP x = m} =
      Fintype.card {x : {i // i ∈ N} // gN x = m} := by
    intro m
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have h1 : (Finset.univ.filter (fun x : {i // i ∈ P} => gP x = m)).card =
        (P.filter (fun i => mm i = m)).card := by
      rw [← Finset.card_map (Function.Embedding.subtype _)]
      congr 1
      ext i
      simp [gP, and_comm]
    have h2 : (Finset.univ.filter (fun x : {i // i ∈ N} => gN x = m)).card =
        (N.filter (fun i => mm i = m)).card := by
      rw [← Finset.card_map (Function.Embedding.subtype _)]
      congr 1
      ext i
      simp [gN, and_comm]
    rw [h1, h2, hfib m]
  let E : {i // i ∈ P} ≃ {i // i ∈ N} :=
    (Equiv.sigmaFiberEquiv gP).symm.trans
      ((Equiv.sigmaCongrRight (fun m => Fintype.equivOfCardEq (hcardfib m))).trans
        (Equiv.sigmaFiberEquiv gN))
  have hE : ∀ x, mm (E x).val = mm x.val := by
    intro x
    simp only [E, Equiv.trans_apply, Equiv.sigmaFiberEquiv_symm_apply_fst]
    exact ((Fintype.equivOfCardEq (hcardfib (gP x))) ⟨x, rfl⟩).property
  have hE' : ∀ y, mm (E.symm y).val = mm y.val := by
    intro y
    have := hE (E.symm y)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  have hPN : ∀ i, i ∈ P → i ∉ N := by
    intro i hi hn
    exact (Finset.mem_filter.mp hn).2 (Finset.mem_filter.mp hi).2
  have hNP : ∀ i, i ∈ N → i ∉ P := fun i hn hi => hPN i hi hn
  let f : Fin p → Fin p := fun i =>
    if h : i ∈ P then (E ⟨i, h⟩).val else if h' : i ∈ N then (E.symm ⟨i, h'⟩).val else i
  have hfP : ∀ i (h : i ∈ P), f i = (E ⟨i, h⟩).val := by
    intro i h; simp only [f, dif_pos h]
  have hfN : ∀ i (h : i ∈ N), f i = (E.symm ⟨i, h⟩).val := by
    intro i h; simp only [f, dif_neg (hNP i h), dif_pos h]
  have hPv : ∀ i, i ∈ P → vary i ∧ i ∈ T := by
    intro i hi; simp only [P, V, Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi
  have hNv : ∀ i, i ∈ N → vary i ∧ i ∉ T := by
    intro i hi; simp only [N, V, Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi
  have hvPN : ∀ i, vary i → i ∈ P ∨ i ∈ N := by
    intro i hv
    by_cases hT : i ∈ T
    · left; simp [P, V, hv, hT]
    · right; simp [N, V, hv, hT]
  have hpair : ∀ i, i ∈ P ∨ i ∈ N →
      vary i ∧ vary (f i) ∧ mm (f i) = mm i ∧ (i ∈ T ↔ f i ∉ T) ∧ f (f i) = i := by
    intro i hi
    rcases hi with hi | hi
    · rw [hfP i hi]
      have h1 := (E ⟨i, hi⟩).property
      refine ⟨(hPv i hi).1, (hNv _ h1).1, hE _, ?_, ?_⟩
      · exact prop_iff_not (hPv i hi).2 (hNv _ h1).2
      · rw [hfN _ h1]; simp
    · rw [hfN i hi]
      have h1 := (E.symm ⟨i, hi⟩).property
      refine ⟨(hNv i hi).1, (hPv _ h1).1, hE' _, ?_, ?_⟩
      · exact prop_iff_not' (hNv i hi).2 (hPv _ h1).2
      · rw [hfP _ h1]; simp
  have hfix : ∀ i, ¬ (i ∈ P ∨ i ∈ N) → f i = i := by
    intro i hi
    push Not at hi
    simp only [f, dif_neg hi.1, dif_neg hi.2]
  have hswap : ∀ i, i ∈ P ∨ i ∈ N → ∀ Y ∈ S, (i ∈ Y ↔ f i ∉ Y) := by
    intro i hi Y hY
    obtain ⟨hv, hv', hm, hT, _⟩ := hpair i hi
    have h1 := hmemsig i hv Y hY
    have h2 := hmemsig (f i) hv' Y hY
    rw [hm] at h2
    exact prop3 h1 h2 hT
  have hne_fix : ∀ i, i ∈ P ∨ i ∈ N → f i ≠ i := by
    intro i hi heq
    have := (hpair i hi).2.2.2.1
    rw [heq] at this
    by_cases h : i ∈ T
    · exact this.mp h h
    · exact h (this.mpr h)
  have hnv : ∀ i, ¬ (i ∈ P ∨ i ∈ N) → ∀ Y ∈ S, (i ∈ Y ↔ i ∈ bot) := by
    intro i hi Y hY
    have hv : ¬ vary i := fun h => hi (hvPN i h)
    constructor
    · intro h; by_contra h'; exact hv ⟨Y, hY, bot, hbot, h, h'⟩
    · intro h; by_contra h'; exact hv ⟨bot, hbot, Y, hY, h, h'⟩
  refine ⟨f, bot, hcard bot hbot, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ P ∨ i ∈ N
    · exact (hpair i hi).2.2.2.2
    · rw [hfix i hi, hfix i hi]
  · intro i hi
    have hi' : i ∈ P ∨ i ∈ N := by
      by_contra h; exact hi (hfix i h)
    exact ⟨(hpair i hi').2.2.2.1, hswap i hi' bot hbot⟩
  · intro X hX i
    by_cases hi : i ∈ P ∨ i ∈ N
    · rw [if_neg (hne_fix i hi)]
      exact hswap i hi X hX
    · rw [if_pos (hfix i hi)]
      exact hnv i hi X hX

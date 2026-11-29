

theorem PEqualNP.Outside.L_lib_1679 : letI : ∀ a : Prop, Decidable a := Classical.propDecidable
let hit := fun {n : Nat} (G : Finset (Fin n × Fin n)) (C : Finset (Fin n)) =>
  ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
∀ (p q : Nat), 0 < q →
let joined := fun {n t : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (b : Nat) =>
  ∃ C I, hit G C ∧ hit F I ∧ (∀ e ∈ A, s e.1 ∈ C ∨ e.2 ∈ I) ∧ C.sum w+I.card ≤ b
let ideal := fun {n : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (b : Nat) =>
  (∃ C, hit G C ∧ (∀ i, s i ∈ C) ∧ C.sum w ≤ b) ∨
  (∃ C, hit G C ∧ C.sum w+q ≤ b)
let eligible := fun {n : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (a : Fin p → Nat) =>
  (∀ e ∈ G, e.1 < e.2) ∧ Function.Injective s ∧ ∀ i, w (s i)=a i
q ≤ p →
let safeOn := fun {n t : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n) (w : Fin n → Nat)
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (r : Nat) =>
  ∀ b, joined G s w A F b → ideal G s w (b+r)
∀ (m d e high low z : Nat),
let Hist := List (Option Nat)
let noisy := fun (v : Fin m → Nat) (o : Fin m → Option Nat) =>
  (Finset.univ.filter (fun j => o j = none)).card ≤ z ∧
  (Finset.univ.filter (fun j => o j ≠ none ∧ o j ≠ some (v j))).card ≤ e ∧
  (Finset.univ.filter (fun j => ∃ b, o j = some b ∧ v j < b)).card ≤ high ∧
  (Finset.univ.filter (fun j => ∃ b, o j = some b ∧ b < v j)).card ≤ low
let physical := fun (bounded : Bool) =>
  ∃ (n : Hist → Nat) (G : (h : Hist) → Finset (Fin (n h) × Fin (n h)))
    (s : (h : Hist) → Fin p → Fin (n h)) (w : (h : Hist) → Fin (n h) → Nat)
    (dec : (Fin m → Option Nat) → Nat),
    (∀ h, eligible (G h) (s h) (w h) (fun _ => 1)) ∧
    (bounded = true → ∀ h, n h ≤ 5*d+4*p+2+(3*p+1)*2^d) ∧
    (∀ h, ∃ D S : Finset (Fin (n h)), D.card ≤ d ∧ ∀ edge ∈ G h,
      edge.1 ∉ D → edge.2 ∉ D → (edge.1 ∈ S ↔ edge.2 ∉ S)) ∧
    ∀ (t : Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)),
      (∀ edge ∈ F, edge.1 < edge.2) →
      ∀ (o : Fin m → Option Nat) (v : Fin m → Nat),
        let hist := fun (j : Fin m) => ((List.finRange m).take j.val).map o
        (∀ j b, joined (G (hist j)) (s (hist j)) (w (hist j)) A F b ↔ v j ≤ b) →
        noisy v o → ∀ r : Nat,
          (dec o ≤ r ↔ ∀ (h : Nat) (H : Finset (Fin h × Fin h)) (ports : Fin p → Fin h)
            (c : Fin h → Nat), eligible H ports c (fun _ => 1) → safeOn H ports c A F r)
let grouped := fun (k : Nat) =>
  ∃ (shore : Fin k → Finset (Fin p)) (f : Fin k → Fin (2^d) → Fin p → Fin p)
    (anchor : Fin k → Fin (2^d) → Finset (Fin p)),
    (∀ j v, (anchor j v).card = q) ∧
    (∀ j v i, f j v (f j v i) = i) ∧
    (∀ j v i, f j v i ≠ i →
      (i ∈ shore j ↔ f j v i ∉ shore j) ∧ (i ∈ anchor j v ↔ f j v i ∉ anchor j v)) ∧
    ∀ X : Finset (Fin p), X.card = q →
      min e high + 1 ≤ (Finset.univ.filter (fun j => ∃ v, ∀ i : Fin p,
        if f j v i = i then (i ∈ X ↔ i ∈ anchor j v) else (i ∈ X ↔ f j v i ∉ X))).card
let fitsBudget := ∃ k : Nat, k + min e low + z ≤ m ∧ grouped k
(physical false ↔ fitsBudget) ∧ (fitsBudget → physical true) := by
  intro hit p q hq joined ideal eligible hqp safeOn m d e high low z Hist noisy physical
    grouped fitsBudget
  have hnoisy : ∀ v o, noisy v o ↔ PEqualNP.Outside.L_lib_1679.noisyP m e high low z v o := by
    intro v o
    simp only [noisy, PEqualNP.Outside.L_lib_1679.noisyP]
    convert Iff.rfl
  have hgrouped : ∀ k, grouped k ↔ PEqualNP.Outside.L_lib_1679.groupedP p q d e high k := by
    intro k
    constructor
    · rintro ⟨sh, f, an, a1, a2, a3, a4⟩
      refine ⟨sh, f, an, a1, a2, a3, fun X hX => (a4 X hX).trans (le_of_eq ?_)⟩
      apply PEqualNP.Outside.L_lib_1679.card_filter_iff
      intro j
      exact exists_congr (fun v => forall_congr' (fun i =>
        PEqualNP.Outside.L_lib_1679.ite_inst _ _ _ _ _))
    · rintro ⟨sh, f, an, a1, a2, a3, a4⟩
      refine ⟨sh, f, an, a1, a2, a3, fun X hX => (a4 X hX).trans (le_of_eq ?_)⟩
      apply PEqualNP.Outside.L_lib_1679.card_filter_iff
      intro j
      exact exists_congr (fun v => forall_congr' (fun i =>
        PEqualNP.Outside.L_lib_1679.ite_inst _ _ _ _ _))
  have hup : fitsBudget → physical true := by
    rintro ⟨k, hk1, hk2⟩
    obtain ⟨n, G, s, w, dec, h1, h2, h3, h4⟩ :=
      PEqualNP.Outside.L_lib_1679.upper p q m d e high low z hq hqp k hk1 ((hgrouped k).mp hk2)
    exact ⟨n, G, s, w, dec, h1, fun _ => h2, h3,
      fun t A F hF o v hex hno r => h4 t A F hF o v hex ((hnoisy v o).mp hno) r⟩
  have hlow : physical false → fitsBudget := by
    rintro ⟨n, G, s, w, dec, h1, _, h3, h4⟩
    obtain ⟨k, hk1, hk2⟩ := PEqualNP.Outside.L_lib_1679.lower p q m d e high low z hq hqp n G s w
      dec h1 h3 (fun t A F hF o v hex hno r => h4 t A F hF o v hex ((hnoisy v o).mpr hno) r)
    exact ⟨k, hk1, (hgrouped k).mpr hk2⟩
  have htf : physical true → physical false := by
    rintro ⟨n, G, s, w, dec, h1, _, h3, h4⟩
    exact ⟨n, G, s, w, dec, h1, fun h => absurd h (by simp), h3, h4⟩
  exact ⟨⟨hlow, fun h => htf (hup h)⟩, hup⟩

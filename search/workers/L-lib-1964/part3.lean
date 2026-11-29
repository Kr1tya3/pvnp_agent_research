
noncomputable def fwN (A : Fin n → Fin 3 → Bool) : List (Lit n) → Lit n → Lit n → Bool
  | [], p, q => noArc edge A p q
  | w :: ws, p, q => fwN A ws p q && (fwN A ws p w || fwN A ws w q)

inductive PK (A : Fin n → Fin 3 → Bool) (S : List (Lit n)) : Lit n → Lit n → Prop
  | base {p q} : Arc edge A p q → PK A S p q
  | step {p w q} : w ∈ S → PK A S p w → PK A S w q → PK A S p q

theorem PK.mono {A : Fin n → Fin 3 → Bool} {S T : List (Lit n)} (hST : ∀ x ∈ S, x ∈ T)
    {p q : Lit n} (h : PK edge A S p q) : PK edge A T p q := by
  induction h with
  | base h0 => exact PK.base h0
  | step hw _ _ ih1 ih2 => exact PK.step (hST _ hw) ih1 ih2

theorem PK_cons_elim {A : Fin n → Fin 3 → Bool} {w : Lit n} {ws : List (Lit n)}
    {p q : Lit n} (h : PK edge A (w :: ws) p q) :
    PK edge A ws p q ∨ (PK edge A ws p w ∧ PK edge A ws w q) := by
  induction h with
  | base h0 => exact Or.inl (PK.base h0)
  | @step p x q hx _ _ ih1 ih2 =>
    rcases List.mem_cons.mp hx with rfl | hx
    · rcases ih1 with h1 | ⟨h1a, _⟩ <;> rcases ih2 with h2 | ⟨_, h2b⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2b⟩
      · exact Or.inr ⟨h1a, h2⟩
      · exact Or.inr ⟨h1a, h2b⟩
    · rcases ih1 with h1 | ⟨h1a, h1b⟩ <;> rcases ih2 with h2 | ⟨h2a, h2b⟩
      · exact Or.inl (PK.step hx h1 h2)
      · exact Or.inr ⟨PK.step hx h1 h2a, h2b⟩
      · exact Or.inr ⟨h1a, PK.step hx h1b h2⟩
      · exact Or.inr ⟨h1a, h2b⟩

theorem fwN_false_iff (A : Fin n → Fin 3 → Bool) :
    ∀ (ws : List (Lit n)) (p q : Lit n), fwN edge A ws p q = false ↔ PK edge A ws p q := by
  intro ws
  induction ws with
  | nil =>
    intro p q
    constructor
    · intro h; exact PK.base h
    · intro h
      cases h with
      | base h0 => exact h0
      | step hw _ _ => simp at hw
  | cons w ws ih =>
    intro p q
    simp only [fwN, Bool.and_eq_false_iff, Bool.or_eq_false_iff, ih]
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact PK.mono edge (fun x hx => List.mem_cons_of_mem w hx) h
      · exact PK.step List.mem_cons_self
          (PK.mono edge (fun x hx => List.mem_cons_of_mem w hx) h1)
          (PK.mono edge (fun x hx => List.mem_cons_of_mem w hx) h2)
    · exact PK_cons_elim edge

theorem arc_refl (A : Fin n → Fin 3 → Bool) (p : Lit n) : Arc edge A p p := by
  obtain ⟨v, c, b⟩ := p
  rw [arc_iff]; exact Or.inl rfl

noncomputable def allL (n : Nat) : List (Lit n) := (Finset.univ : Finset (Lit n)).toList

theorem mem_allL (l : Lit n) : l ∈ allL n := by simp [allL]

theorem PK_iff_reach (A : Fin n → Fin 3 → Bool) (p q : Lit n) :
    PK edge A (allL n) p q ↔ Reach edge A p q := by
  constructor
  · intro h
    induction h with
    | base h0 => exact Relation.ReflTransGen.single h0
    | step _ _ _ ih1 ih2 => exact ih1.trans ih2
  · intro h
    induction h with
    | refl => exact PK.base (arc_refl edge A p)
    | @tail b c _ hbc ih => exact PK.step (mem_allL b) ih (PK.base hbc)

theorem fin_true_iff (A : Fin n → Fin 3 → Bool) (p q : Lit n) :
    fwN edge A (allL n) p q = true ↔ ¬ Reach edge A p q := by
  rw [← PK_iff_reach, ← fwN_false_iff]
  simp

-- circuit side

def dec (x : Fin (3 * n + 2) → Bool) : Fin n → Fin 3 → Bool :=
  fun v c => x ⟨3 * v.val + c.val, by omega⟩

noncomputable def sigW (ws : List (Lit n)) (p q : Lit n) : Sig (3 * n + 2) :=
  fun x => fwN edge (dec x) ws p q

def A0 (n : Nat) : Set (Sig (3 * n + 2)) :=
  Set.range (inputSig (3 * n + 2)) ∪ ({fun _ => false} ∪ {fun _ => true})

theorem base_mem (p q : Lit n) : sigW edge [] p q ∈ A0 n := by
  unfold sigW fwN noArc
  rcases h : code edge p q with ⟨b, o⟩
  cases o with
  | none =>
    right
    cases b
    · left; rfl
    · right; rfl
  | some vc =>
    left
    refine ⟨⟨3 * vc.1.val + vc.2.val, by omega⟩, ?_⟩
    funext x
    simp [inputSig, dec]

theorem layer_build : ∀ ws : List (Lit n),
    BuildN (A0 n) (Set.range (fun pq : Lit n × Lit n => sigW edge ws pq.1 pq.2))
      (ws.length * (Fintype.card (Lit n × Lit n) * 2)) := by
  intro ws
  induction ws with
  | nil =>
    refine relax (idle (A := A0 n) (B := A0 n) le_rfl) le_rfl ?_ (by simp)
    rintro _ ⟨pq, rfl⟩
    exact base_mem edge pq.1 pq.2
  | cons w ws ih =>
    let R := Set.range (fun pq : Lit n × Lit n => sigW edge ws pq.1 pq.2)
    have hR : ∀ p q, sigW edge ws p q ∈ A0 n ∪ R := fun p q => Or.inr ⟨(p, q), rfl⟩
    have J : BuildN (A0 n ∪ R)
        (Set.range (fun pq : Lit n × Lit n => sigW edge (w :: ws) pq.1 pq.2))
        (Fintype.card (Lit n × Lit n) * 2) := by
      refine univBuild _ 2 ?_
      rintro ⟨p, q⟩
      have h1 := orG (A := A0 n ∪ R) (hR p w) (hR w q)
      have h2 := andG (A := A0 n ∪ R ∪ {bor (sigW edge ws p w) (sigW edge ws w q)})
        (Or.inl (hR p q)) (Or.inr rfl)
      refine relax (seq h1 h2) le_rfl ?_ le_rfl
      intro f hf
      rw [Set.mem_singleton_iff.mp hf]
      right
      show sigW edge (w :: ws) p q = ban (sigW edge ws p q) (bor (sigW edge ws p w) (sigW edge ws w q))
      rfl
    refine relax (seq ih J) le_rfl Set.subset_union_right ?_
    simp only [List.length_cons]
    rw [Nat.succ_mul]

noncomputable def finS (p q : Lit n) : Sig (3 * n + 2) := sigW edge (allL n) p q

noncomputable def orS (l : Lit n) : Sig (3 * n + 2) := bor (finS edge l (neg l)) (finS edge (neg l) l)

noncomputable def okS : Sig (3 * n + 2) := allSig ((allL n).map (orS edge))

noncomputable def tapS (t : Fin n × Fin 3 × Fin n × Fin 3) : Sig (3 * n + 2) :=
  allSig [okS edge, finS edge (t.1, t.2.1, true) (neg (t.1, t.2.1, true)),
    finS edge (t.2.2.1, t.2.2.2, true) (neg (t.2.2.1, t.2.2.2, true)),
    finS edge (t.1, t.2.1, true) (neg (t.2.2.1, t.2.2.2, true))]

theorem okS_iff (x : Fin (3 * n + 2) → Bool) : okS edge x = true ↔ Consistent edge (dec x) := by
  simp only [okS, allSig, List.all_map, List.all_eq_true, Function.comp, orS, bor, finS, sigW,
    Bool.or_eq_true, fin_true_iff]
  constructor
  · intro h l hl
    rcases h l (mem_allL l) with h1 | h1
    · exact h1 hl.1
    · exact h1 hl.2
  · intro h l _
    by_contra hc
    push Not at hc
    exact h l ⟨hc.1, hc.2⟩

theorem tapS_iff (x : Fin (3 * n + 2) → Bool) (u : Fin n) (a : Fin 3) (v : Fin n) (b : Fin 3) :
    tapS edge (u, a, v, b) x = true ↔
      (Consistent edge (dec x) ∧ ¬ Reach edge (dec x) (u, a, true) (neg (u, a, true)) ∧
      ¬ Reach edge (dec x) (v, b, true) (neg (v, b, true)) ∧
      ¬ Reach edge (dec x) (u, a, true) (neg (v, b, true))) := by
  simp only [tapS, allSig, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    okS_iff]
  simp only [finS, sigW, fin_true_iff]

end PEqualNP.Outside.L_lib_1964

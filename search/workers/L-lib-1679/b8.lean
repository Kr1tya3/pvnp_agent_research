
/-! ## transport to Fin n -/

def orient {n : Nat} (x y : Fin n) : Fin n × Fin n := if x < y then (x, y) else (y, x)

theorem orient_mem {n : Nat} (x y : Fin n) (C : Finset (Fin n)) :
    ((orient x y).1 ∈ C ∨ (orient x y).2 ∈ C) ↔ (x ∈ C ∨ y ∈ C) := by
  unfold orient; split_ifs <;> simp [or_comm]

theorem orient_lt {n : Nat} (x y : Fin n) (h : x ≠ y) : (orient x y).1 < (orient x y).2 := by
  unfold orient; split_ifs with h'
  · exact h'
  · simp only; exact lt_of_le_of_ne (not_lt.mp h') (Ne.symm h)

noncomputable def tG {α : Type*} [Fintype α] (R : α → α → Prop) :
    Finset (Fin (Fintype.card α) × Fin (Fintype.card α)) :=
  (Finset.univ.filter (fun ab : α × α => R ab.1 ab.2)).image
    (fun ab => orient (Fintype.equivFin α ab.1) (Fintype.equivFin α ab.2))

theorem mem_tG {α : Type*} [Fintype α] (R : α → α → Prop) (edge) :
    edge ∈ tG R ↔ ∃ a b, R a b ∧ edge = orient (Fintype.equivFin α a) (Fintype.equivFin α b) := by
  simp only [tG, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨a, b, h, rfl⟩; exact ⟨a, b, h, rfl⟩
  · rintro ⟨a, b, h, rfl⟩; exact ⟨a, b, h, rfl⟩

theorem transport {p t : Nat} {α : Type*} [Fintype α] (R : α → α → Prop) (sα : Fin p → α)
    (wα : α → Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (b : Nat) :
    joined p (tG R) (fun i => Fintype.equivFin α (sα i)) (fun x => wα ((Fintype.equivFin α).symm x))
      A F b ↔ joinedA p R sα wα A F b := by
  set e := Fintype.equivFin α with he
  constructor
  · rintro ⟨C, I, hC, hI, hA, hb⟩
    refine ⟨C.map e.symm.toEmbedding, I, ?_, hI, ?_, ?_⟩
    · intro a b hab
      have := hC _ ((mem_tG R _).mpr ⟨a, b, hab, rfl⟩)
      rw [orient_mem] at this
      simp only [Finset.mem_map_equiv, Equiv.symm_symm]
      exact this
    · intro x hx
      rcases hA x hx with h | h
      · left; simp only [Finset.mem_map_equiv, Equiv.symm_symm]; exact h
      · right; exact h
    · rw [Finset.sum_map]; exact hb
  · rintro ⟨C, I, hC, hI, hA, hb⟩
    refine ⟨C.map e.toEmbedding, I, ?_, hI, ?_, ?_⟩
    · intro edge hedge
      obtain ⟨a, b, hab, rfl⟩ := (mem_tG R _).mp hedge
      rw [orient_mem]
      simp only [Finset.mem_map_equiv, he, Equiv.symm_apply_apply]
      exact hC a b hab
    · intro x hx
      rcases hA x hx with h | h
      · left; simp only [Finset.mem_map_equiv]; simpa using h
      · right; exact h
    · rw [Finset.sum_map]; simpa using hb

theorem transport_elig {p : Nat} {α : Type*} [Fintype α] (R : α → α → Prop) (sα : Fin p → α)
    (wα : α → Nat) (hloop : ∀ a b, R a b → a ≠ b) (hs : Function.Injective sα)
    (hw : ∀ i, wα (sα i) = 1) :
    elig p (tG R) (fun i => Fintype.equivFin α (sα i))
      (fun x => wα ((Fintype.equivFin α).symm x)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro edge hedge
    obtain ⟨a, b, hab, rfl⟩ := (mem_tG R _).mp hedge
    apply orient_lt
    intro h
    exact hloop a b hab ((Fintype.equivFin α).injective h)
  · intro i j h
    exact hs ((Fintype.equivFin α).injective h)
  · intro i; simp [hw]

theorem transport_bip {α : Type*} [Fintype α] (R : α → α → Prop) (D S : Finset α)
    (hb : ∀ a b, R a b → a ∉ D → b ∉ D → (a ∈ S ↔ b ∉ S)) :
    ∀ edge ∈ tG R, edge.1 ∉ D.map (Fintype.equivFin α).toEmbedding →
      edge.2 ∉ D.map (Fintype.equivFin α).toEmbedding →
      (edge.1 ∈ S.map (Fintype.equivFin α).toEmbedding ↔
        edge.2 ∉ S.map (Fintype.equivFin α).toEmbedding) := by
  intro edge hedge
  obtain ⟨a, b, hab, rfl⟩ := (mem_tG R _).mp hedge
  simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply]
  unfold orient
  split_ifs
  · simp only [Equiv.symm_apply_apply]
    exact hb a b hab
  · simp only [Equiv.symm_apply_apply]
    intro h1 h2
    have := hb a b hab h2 h1
    tauto

/-! ## gadget host properties -/

def gSA {p d : Nat} (shore : Finset (Fin p)) (f : Fin (2^d) → Fin p → Fin p) : Vt p d → Prop
  | Sum.inl i => i ∈ shore
  | Sum.inr (Sum.inl (_, c)) => c = 2
  | Sum.inr (Sum.inr (v, i, c)) => gS shore f v i c

theorem adj_loop {p d : Nat} (shore : Finset (Fin p)) (f : Fin (2^d) → Fin p → Fin p)
    (anchor : Fin (2^d) → Finset (Fin p)) (a b : Vt p d) (h : adj shore f anchor a b) : a ≠ b := by
  rcases h with ⟨v, i, _, rfl, rfl⟩ | ⟨v, i, _, rfl, rfl⟩ | ⟨v, i, _, rfl, rfl⟩ |
    ⟨v, i, _, _, rfl, rfl⟩ | ⟨k, c, hc, rfl, rfl⟩ | ⟨v, i, c, k, rfl, rfl⟩
  · simp [port, gad]
  · simp [gad]
  · simp [port, gad]
  · simp [port, gad]
  · simp [sel]; exact fun h => hc h.symm
  · unfold sw; split_ifs <;> simp [sel, gad]

theorem adj_bip {p d : Nat} (shore : Finset (Fin p)) (f : Fin (2^d) → Fin p → Fin p)
    (anchor : Fin (2^d) → Finset (Fin p))
    (hsh : ∀ v i, f v i ≠ i → (i ∈ shore ↔ f v i ∉ shore)) (a b : Vt p d)
    (h : adj shore f anchor a b)
    (ha : a ∉ Finset.univ.image (fun k : Fin d => (sel k 0 : Vt p d)))
    (hb : b ∉ Finset.univ.image (fun k : Fin d => (sel k 0 : Vt p d))) :
    (a ∈ Finset.univ.filter (gSA shore f) ↔ b ∉ Finset.univ.filter (gSA shore f)) := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases h with ⟨v, i, hpl, rfl, rfl⟩ | ⟨v, i, hpl, rfl, rfl⟩ | ⟨v, i, hpl, rfl, rfl⟩ |
    ⟨v, i, hfix, _, rfl, rfl⟩ | ⟨k, c, hc, rfl, rfl⟩ | ⟨v, i, c, k, rfl, rfl⟩
  · simp only [gSA, port, gad, gS]
    have := hpl.2
    simp [hpl, this]
  · simp only [gSA, gad, gS]; simp [hpl]
  · simp only [gSA, gad, gS, port]
    have := (hsh v i hpl.1).mp hpl.2
    simp [this]
  · simp only [gSA, gad, gS, port, pl]
    simp [hfix]
  · exfalso; apply ha; simp
  · unfold sw at hb ⊢
    split_ifs at hb ⊢ with h1 h2
    · exfalso; apply hb; simp
    · simp only [gSA, gad, sel]; simp [h2]
    · simp only [gSA, gad, sel]; simp [h2]

theorem card_Vt (p d : Nat) : Fintype.card (Vt p d) ≤ 5*d+4*p+2+(3*p+1)*2^d := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  nlinarith [Nat.one_le_two_pow (n := d)]

theorem group_host {p d : Nat} (hp : 0 < p) (shore : Finset (Fin p))
    (f : Fin (2^d) → Fin p → Fin p) (anchor : Fin (2^d) → Finset (Fin p))
    (hf : ∀ v i, f v (f v i) = i)
    (hsh : ∀ v i, f v i ≠ i → (i ∈ shore ↔ f v i ∉ shore))
    (ha : ∀ v i, f v i ≠ i → (i ∈ anchor v ↔ f v i ∉ anchor v)) :
    ∃ (n : Nat) (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n) (w : Fin n → Nat),
      elig p G s w ∧ n ≤ 5*d+4*p+2+(3*p+1)*2^d ∧
      (∃ D S : Finset (Fin n), D.card ≤ d ∧ ∀ edge ∈ G,
        edge.1 ∉ D → edge.2 ∉ D → (edge.1 ∈ S ↔ edge.2 ∉ S)) ∧
      ∀ (t : Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (b : Nat),
        joined p G s w A F b ↔ ∃ v X c, pat (f v) (anchor v) X ∧ mr p X A F c ∧
          Kc shore f + c ≤ b := by
  let R := adj shore f anchor
  let wα := wt shore f (Wb p d)
  refine ⟨Fintype.card (Vt p d), tG R, fun i => Fintype.equivFin _ (port i),
    fun x => wα ((Fintype.equivFin _).symm x), ?_, card_Vt p d, ?_, ?_⟩
  · apply transport_elig R port wα (adj_loop shore f anchor)
    · intro i j h; simpa [port] using h
    · intro i; rfl
  · refine ⟨(Finset.univ.image (fun k : Fin d => (sel k 0 : Vt p d))).map
      (Fintype.equivFin _).toEmbedding,
      (Finset.univ.filter (gSA shore f)).map (Fintype.equivFin _).toEmbedding, ?_, ?_⟩
    · rw [Finset.card_map]
      exact Finset.card_image_le.trans (by simp)
    · exact transport_bip R _ _ (adj_bip shore f anchor hsh)
  · intro t A F b
    rw [transport]
    constructor
    · exact gadget_down (q := 0) hp shore f anchor hf hsh ha A F b
    · rintro ⟨v, X, c, h1, h2, h3⟩
      exact gadget_up shore f anchor A F b v X c h1 h2 h3

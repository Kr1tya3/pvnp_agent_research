import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_53212

abbrev X (m : Nat) := Fin (m+m) → Bool
abbrev Wd (m : Nat) := Finset (Fin (m+m))

def loc {m : Nat} (i : Fin m) (φ : Bool → Bool → Bool) : X m → Bool :=
  fun x => φ (x (Fin.castAdd m i)) (x (Fin.natAdd m i))

def T0 (φ : Bool → Bool → Bool) : Prop :=
  φ = (fun a _ => !a) ∨ φ = (fun _ b => !b) ∨ φ = (fun a b => !a && !b) ∨
  φ = (fun a b => a && !b) ∨ φ = (fun a b => !a && b)

def R0 (φ : Bool → Bool → Bool) : Prop :=
  φ = (fun _ _ => false) ∨ φ = (fun _ _ => true) ∨ φ = (fun a _ => a) ∨ φ = (fun _ b => b) ∨
  φ = (fun a b => a == b) ∨ φ = (fun a b => xor a b)

def IsT {m : Nat} (f : X m → Bool) : Prop := ∃ i φ, T0 φ ∧ f = loc i φ
def IsR {m : Nat} (f : X m → Bool) : Prop := ∃ i φ, R0 φ ∧ f = loc i φ

def ev {m : Nat} (u : Wd m) : X m := fun v => decide (v ∈ u)

def Fl {m : Nat} (A : Finset (Wd m)) : Prop := ∀ i : Fin m, ∃ x ∈ A, Fin.castAdd m i ∉ x ∧
  Fin.natAdd m i ∉ x ∧ insert (Fin.castAdd m i) (insert (Fin.natAdd m i) x) ∈ A

def SepT {m : Nat} (A : Finset (Wd m)) : Prop :=
  ∀ f g : X m → Bool, IsT f → IsT g → f ≠ g → ∃ u ∈ A, f (ev u) ≠ g (ev u)
def SepR {m : Nat} (A : Finset (Wd m)) : Prop :=
  ∀ f g : X m → Bool, IsT f → IsR g → ∃ u ∈ A, f (ev u) ≠ g (ev u)

def kode : Bool → Bool → Fin 3
  | true, false => 1
  | false, true => 2
  | _, _ => 0

def pat {m : Nat} (x : Wd m) (i : Fin m) : Fin 3 :=
  kode (decide (Fin.castAdd m i ∈ x)) (decide (Fin.natAdd m i ∈ x))

def cc (b : Bool) : Fin 3 := if b then 2 else 1

def ind (b : Bool) : Bool → Bool → Bool := if b then (fun a b => !a && b) else (fun a b => a && !b)

theorem ind_eq (b p q : Bool) : ind b p q = decide (kode p q = cc b) := by
  cases b <;> cases p <;> cases q <;> decide

theorem T0ind (b : Bool) : T0 (ind b) := by
  cases b
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

theorem locEv {m : Nat} (i : Fin m) (φ : Bool → Bool → Bool) (u : Wd m) :
    loc i φ (ev u) = φ (decide (Fin.castAdd m i ∈ u)) (decide (Fin.natAdd m i ∈ u)) := rfl

def pt {m : Nat} (i : Fin m) (p q : Bool) : X m :=
  Fin.addCases (fun k => if k = i then p else false) (fun k => if k = i then q else false)

theorem locPt {m : Nat} (i j : Fin m) (p q : Bool) (φ : Bool → Bool → Bool) :
    loc j φ (pt i p q) = if j = i then φ p q else φ false false := by
  by_cases h : j = i <;> simp [-Fin.natAdd_eq_addNat, loc, pt, h]

theorem distinct {m : Nat} (a a' : Fin m × Bool) (h : a ≠ a') :
    loc a.1 (ind a.2) ≠ loc a'.1 (ind a'.2) := by
  intro e
  obtain ⟨i, b⟩ := a
  obtain ⟨j, b'⟩ := a'
  by_cases hij : i = j
  · subst hij
    have hb : b ≠ b' := fun hb => h (by rw [hb])
    have := congrFun e (pt i (!b) b)
    rw [locPt, locPt] at this
    cases b <;> cases b' <;> simp_all [ind]
  · have := congrFun e (pt i (!b) b)
    rw [locPt, locPt] at this
    have hji : j ≠ i := fun h' => hij h'.symm
    cases b <;> cases b' <;> simp_all [ind]


open Classical in
def Adm {m : Nat} (P : Finset (Fin m → Fin 3)) : Prop :=
  let f := fun a : Fin m × Bool => P.filter (fun z => z a.1 = if a.2 then 2 else 1)
  Function.Injective f ∧ (∀ a, (f a).Nonempty) ∧
  (∀ i, ∃ z ∈ P, z i = 0) ∧
  ∀ a i, let u := f (i,false) ∪ f (i,true)
    f a ≠ u ∧ f a ≠ P \ u

def UAdm {m : Nat} (A : Finset (Wd m)) : Prop :=
  (∀ a a' : Fin m × Bool, a ≠ a' → ∃ u ∈ A, ¬(pat u a.1 = cc a.2 ↔ pat u a'.1 = cc a'.2)) ∧
  (∀ a : Fin m × Bool, ∃ u ∈ A, pat u a.1 = cc a.2) ∧ (∀ i, ∃ u ∈ A, pat u i = 0) ∧
  ∀ (a : Fin m × Bool) (i : Fin m),
    (∃ u ∈ A, ¬(pat u a.1 = cc a.2 ↔ (pat u i = 1 ∨ pat u i = 2))) ∧
    ∃ u ∈ A, ¬(pat u a.1 = cc a.2 ↔ ¬(pat u i = 1 ∨ pat u i = 2))

theorem fne {α : Type} (P T : Finset α) (Q : α → Prop) [DecidablePred Q] :
    P.filter Q ≠ T ↔ ∃ z, ¬ ((z ∈ P ∧ Q z) ↔ z ∈ T) := by
  rw [Ne, Finset.ext_iff]
  simp only [Finset.mem_filter, not_forall]

theorem admA {m : Nat} (A : Finset (Wd m)) : Adm (A.image pat) ↔ UAdm A := by
  classical
  unfold Adm UAdm
  dsimp only
  have hinj : (Function.Injective fun a : Fin m × Bool =>
      (A.image pat).filter (fun z => z a.1 = if a.2 then 2 else 1)) ↔
      ∀ a a' : Fin m × Bool, a ≠ a' → ∃ u ∈ A, ¬(pat u a.1 = cc a.2 ↔ pat u a'.1 = cc a'.2) := by
    constructor
    · intro h a a' ne
      have h2 := mt (@h a a') ne
      beta_reduce at h2
      rw [← ne_eq, fne] at h2
      obtain ⟨z, hz⟩ := h2
      simp only [Finset.mem_filter, Finset.mem_image] at hz
      by_contra hc
      push_neg at hc
      apply hz
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, h1⟩
        exact ⟨⟨u, hu, rfl⟩, (hc u hu).1 (by simpa [cc] using h1) |> fun t => by simpa [cc] using t⟩
      · rintro ⟨⟨u, hu, rfl⟩, h1⟩
        exact ⟨⟨u, hu, rfl⟩, (hc u hu).2 (by simpa [cc] using h1) |> fun t => by simpa [cc] using t⟩
    · intro h a a' e
      by_contra ne
      obtain ⟨u, hu, hn⟩ := h a a' ne
      have := congrArg (fun s => pat u ∈ s) e
      simp only [Finset.mem_filter, Finset.mem_image, eq_iff_iff] at this
      apply hn
      have t := this
      simp only [cc]
      constructor
      · intro h1; exact (t.1 ⟨⟨u, hu, rfl⟩, h1⟩).2
      · intro h1; exact (t.2 ⟨⟨u, hu, rfl⟩, h1⟩).2
  rw [hinj]
  apply and_congr Iff.rfl
  apply and_congr
  · apply forall_congr'; intro a
    simp only [Finset.Nonempty, Finset.mem_filter, Finset.mem_image, cc]
    constructor
    · rintro ⟨z, ⟨u, hu, rfl⟩, h⟩; exact ⟨u, hu, h⟩
    · rintro ⟨u, hu, h⟩; exact ⟨_, ⟨u, hu, rfl⟩, h⟩
  apply and_congr
  · apply forall_congr'; intro i
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨z, ⟨u, hu, rfl⟩, h⟩; exact ⟨u, hu, h⟩
    · rintro ⟨u, hu, h⟩; exact ⟨_, ⟨u, hu, rfl⟩, h⟩
  apply forall_congr'; intro a
  apply forall_congr'; intro i
  apply and_congr
  · rw [fne]
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_union, cc]
    constructor
    · rintro ⟨z, hz⟩
      by_cases hzA : ∃ u ∈ A, pat u = z
      · obtain ⟨u, hu, rfl⟩ := hzA
        refine ⟨u, hu, fun hh => hz ?_⟩
        simp only [Bool.false_eq_true, ite_false, ite_true] at hh ⊢
        constructor
        · rintro ⟨_, h1⟩
          rcases hh.1 h1 with h2 | h2
          · exact Or.inl ⟨⟨u, hu, rfl⟩, h2⟩
          · exact Or.inr ⟨⟨u, hu, rfl⟩, h2⟩
        · rintro (⟨_, h2⟩ | ⟨_, h2⟩)
          · exact ⟨⟨u, hu, rfl⟩, hh.2 (Or.inl h2)⟩
          · exact ⟨⟨u, hu, rfl⟩, hh.2 (Or.inr h2)⟩
      · exfalso; apply hz
        constructor
        · rintro ⟨h1, _⟩; exact absurd h1 hzA
        · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact absurd h1 hzA
    · rintro ⟨u, hu, hh⟩
      refine ⟨pat u, fun hz => hh ?_⟩
      simp only [Bool.false_eq_true, ite_false, ite_true] at hz ⊢
      constructor
      · intro h1
        rcases hz.1 ⟨⟨u, hu, rfl⟩, h1⟩ with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact Or.inl h2
        · exact Or.inr h2
      · rintro (h2 | h2)
        · exact (hz.2 (Or.inl ⟨⟨u, hu, rfl⟩, h2⟩)).2
        · exact (hz.2 (Or.inr ⟨⟨u, hu, rfl⟩, h2⟩)).2
  · rw [fne]
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_union, Finset.mem_sdiff, cc]
    constructor
    · rintro ⟨z, hz⟩
      by_cases hzA : ∃ u ∈ A, pat u = z
      · obtain ⟨u, hu, rfl⟩ := hzA
        refine ⟨u, hu, fun hh => hz ?_⟩
        simp only [Bool.false_eq_true, ite_false, ite_true] at hh ⊢
        constructor
        · rintro ⟨_, h1⟩
          refine ⟨⟨u, hu, rfl⟩, ?_⟩
          rintro (⟨_, h2⟩ | ⟨_, h2⟩)
          · exact hh.1 h1 (Or.inl h2)
          · exact hh.1 h1 (Or.inr h2)
        · rintro ⟨_, h2⟩
          refine ⟨⟨u, hu, rfl⟩, hh.2 ?_⟩
          rintro (h3 | h3)
          · exact h2 (Or.inl ⟨⟨u, hu, rfl⟩, h3⟩)
          · exact h2 (Or.inr ⟨⟨u, hu, rfl⟩, h3⟩)
      · exfalso; apply hz
        constructor
        · rintro ⟨h1, _⟩; exact absurd h1 hzA
        · rintro ⟨h1, _⟩; exact absurd h1 hzA
    · rintro ⟨u, hu, hh⟩
      refine ⟨pat u, fun hz => hh ?_⟩
      simp only [Bool.false_eq_true, ite_false, ite_true] at hz ⊢
      constructor
      · intro h1 h2
        have := (hz.1 ⟨⟨u, hu, rfl⟩, h1⟩).2
        rcases h2 with h2 | h2
        · exact this (Or.inl ⟨⟨u, hu, rfl⟩, h2⟩)
        · exact this (Or.inr ⟨⟨u, hu, rfl⟩, h2⟩)
      · intro h2
        refine (hz.2 ⟨⟨u, hu, rfl⟩, ?_⟩).2
        rintro (⟨_, h3⟩ | ⟨_, h3⟩)
        · exact h2 (Or.inl h3)
        · exact h2 (Or.inr h3)


theorem cneC {m : Nat} (i j : Fin m) : Fin.castAdd m i ≠ Fin.natAdd m j := by
  intro h; have := congrArg Fin.val h; simp at this; omega

theorem T0R0 (φ : Bool → Bool → Bool) (h1 : T0 φ) (h2 : R0 φ) : False := by
  unfold T0 at h1; unfold R0 at h2
  rcases h1 with rfl|rfl|rfl|rfl|rfl <;> rcases h2 with h|h|h|h|h|h <;> exact absurd h (by decide)

theorem flipSep {m : Nat} (A : Finset (Wd m)) (fl : Fl A) (i j : Fin m) (hij : i ≠ j)
    (φ ψ : Bool → Bool → Bool) (dφ : φ false false ≠ φ true true) :
    ∃ u ∈ A, loc i φ (ev u) ≠ loc j ψ (ev u) := by
  obtain ⟨x, hx, ha, hb, hy⟩ := fl i
  by_contra hc
  simp only [not_exists, not_and, not_not] at hc
  have e1 := hc x hx
  have e2 := hc _ hy
  rw [locEv, locEv] at e1 e2
  have j1 : Fin.castAdd m j ≠ Fin.castAdd m i := by
    intro h; exact hij (Fin.castAdd_inj.mp h).symm
  have j2 : Fin.natAdd m j ≠ Fin.natAdd m i := by
    intro h; exact hij (((Fin.natAdd_inj m).mp h)).symm
  have j3 := cneC j i
  have j4 : Fin.natAdd m j ≠ Fin.castAdd m i := fun h => cneC i j h.symm
  simp only [Finset.mem_insert, ha, hb, j1, j2, j3, j4, true_or, or_true, false_or,
    decide_true, decide_false] at e1 e2
  exact dφ (e1.trans e2.symm)

theorem full {m : Nat} (A : Finset (Wd m)) (fl : Fl A) (ne : ∀ a : Fin m × Bool, ∃ u ∈ A, pat u a.1 = cc a.2)
    (i : Fin m) (p q : Bool) :
    ∃ u ∈ A, decide (Fin.castAdd m i ∈ u) = p ∧ decide (Fin.natAdd m i ∈ u) = q := by
  obtain ⟨x, hx, ha, hb, hy⟩ := fl i
  cases p <;> cases q
  · exact ⟨x, hx, by simpa using ha, by simpa using hb⟩
  · obtain ⟨u, hu, h⟩ := ne (i, true)
    refine ⟨u, hu, ?_⟩
    simp only [pat, cc] at h
    revert h
    generalize decide (Fin.castAdd m i ∈ u) = p
    generalize decide (Fin.natAdd m i ∈ u) = q
    cases p <;> cases q <;> simp [kode]
  · obtain ⟨u, hu, h⟩ := ne (i, false)
    refine ⟨u, hu, ?_⟩
    simp only [pat, cc] at h
    revert h
    generalize decide (Fin.castAdd m i ∈ u) = p
    generalize decide (Fin.natAdd m i ∈ u) = q
    cases p <;> cases q <;> simp [kode]
  · exact ⟨_, hy, by simp, by simp⟩

theorem core {m : Nat} (A : Finset (Wd m)) (fl : Fl A) (U : UAdm A) (i j : Fin m)
    (φ ψ : Bool → Bool → Bool) (hφ : T0 φ) (hψ : T0 ψ ∨ R0 ψ) (hne : φ ≠ ψ ∨ i ≠ j) :
    ∃ u ∈ A, loc i φ (ev u) ≠ loc j ψ (ev u) := by
  obtain ⟨inj, ne, zero, xe⟩ := U
  by_cases hij : i = j
  · subst hij
    have hφψ : φ ≠ ψ := hne.resolve_right (fun h => h rfl)
    obtain ⟨p, q, hpq⟩ : ∃ p q, φ p q ≠ ψ p q := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      exact hφψ (funext fun p => funext fun q => hc p q)
    obtain ⟨u, hu, h1, h2⟩ := full A fl ne i p q
    exact ⟨u, hu, by rw [locEv, locEv, h1, h2]; exact hpq⟩
  by_cases dφ : φ false false = φ true true
  swap
  · exact flipSep A fl i j hij φ ψ dφ
  by_cases dψ : ψ false false = ψ true true
  swap
  · obtain ⟨u, hu, h⟩ := flipSep A fl j i (Ne.symm hij) ψ φ dψ
    exact ⟨u, hu, Ne.symm h⟩
  have hji : (j, false) ≠ (i, true) ∧ (i, false) ≠ (j, false) ∧ (i, false) ≠ (j, true) ∧
      (i, true) ≠ (j, false) ∧ (i, true) ≠ (j, true) := by
    simp [hij]
  unfold T0 at hφ; unfold R0 at hψ; unfold T0 at hψ
  rcases hφ with rfl|rfl|rfl|rfl|rfl
  all_goals try (exact absurd dφ (by decide))
  all_goals rcases hψ with (rfl|rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl|rfl|rfl)
  all_goals try (exact absurd dψ (by decide))
  · obtain ⟨u, hu, h⟩ := inj _ _ hji.2.1
    refine ⟨u, hu, ?_⟩
    rw [locEv, locEv]
    simp only [pat, cc] at h
    revert h
    generalize decide (Fin.castAdd m i ∈ u) = p
    generalize decide (Fin.natAdd m i ∈ u) = q
    generalize decide (Fin.castAdd m j ∈ u) = p'
    generalize decide (Fin.natAdd m j ∈ u) = q'
    cases p <;> cases q <;> cases p' <;> cases q' <;> simp [kode]
  · obtain ⟨u, hu, h⟩ := inj _ _ hji.2.2.1
    refine ⟨u, hu, ?_⟩
    rw [locEv, locEv]
    simp only [pat, cc] at h
    revert h
    generalize decide (Fin.castAdd m i ∈ u) = p
    generalize decide (Fin.natAdd m i ∈ u) = q
    generalize decide (Fin.castAdd m j ∈ u) = p'
    generalize decide (Fin.natAdd m j ∈ u) = q'
    cases p <;> cases q <;> cases p' <;> cases q' <;> simp [kode]
  · obtain ⟨u, hu, h⟩ := ne (i, false)
    refine ⟨u, hu, ?_⟩
    rw [locEv, locEv]
    simp only [pat, cc] at h
    revert h
    generalize decide (Fin.castAdd m i ∈ u) = p
    generalize decide (Fin.natAdd m i ∈ u) = q
    generalize decide (Fin.castAdd m j ∈ u) = p'
    generalize decide (Fin.natAdd m j ∈ u) = q'
    cases p <;> cases q <;> cases p' <;> cases q' <;> simp [kode]
  · obtain ⟨u, hu, h⟩ := zero i
    refine ⟨u, hu, ?_⟩
    rw [locEv, locEv]
    simp only [pat, cc] at h
    revert h
    generalize decide (Fin.castAdd m i ∈ u) = p
    generalize decide (Fin.natAdd m i ∈ u) = q
    generalize decide (Fin.castAdd m j ∈ u) = p'
    generalize decide (Fin.natAdd m j ∈ u) = q'
    cases p <;> cases q <;> cases p' <;> cases q' <;> simp [kode]
  · obtain ⟨u, hu, h⟩ := (xe (i, false) j).2
    refine ⟨u, hu, ?_⟩
    rw [locEv, locEv]
    simp only [pat, cc] at h
    revert h
    generalize decide (Fin.castAdd m i ∈ u) = p
    generalize decide (Fin.natAdd m i ∈ u) = q
    generalize decide (Fin.castAdd m j ∈ u) = p'
    generalize decide (Fin.natAdd m j ∈ u) = q'
    cases p <;> cases q <;> cases p' <;> cases q' <;> simp [kode]
  · obtain ⟨u, hu, h⟩ := (xe (i, false) j).1
    refine ⟨u, hu, ?_⟩
    rw [locEv, locEv]
    simp only [pat, cc] at h
    revert h
    generalize decide (Fin.castAdd m i ∈ u) = p
    generalize decide (Fin.natAdd m i ∈ u) = q
    generalize decide (Fin.castAdd m j ∈ u) = p'
    generalize decide (Fin.natAdd m j ∈ u) = q'
    cases p <;> cases q <;> cases p' <;> cases q' <;> simp [kode]
  · obtain ⟨u, hu, h⟩ := inj _ _ hji.2.2.2.1
    refine ⟨u, hu, ?_⟩
    rw [locEv, locEv]
    simp only [pat, cc] at h
    revert h
    generalize decide (Fin.castAdd m i ∈ u) = p
    generalize decide (Fin.natAdd m i ∈ u) = q
    generalize decide (Fin.castAdd m j ∈ u) = p'
    generalize decide (Fin.natAdd m j ∈ u) = q'
    cases p <;> cases q <;> cases p' <;> cases q' <;> simp [kode]
  · obtain ⟨u, hu, h⟩ := inj _ _ hji.2.2.2.2
    refine ⟨u, hu, ?_⟩
    rw [locEv, locEv]
    simp only [pat, cc] at h
    revert h
    generalize decide (Fin.castAdd m i ∈ u) = p
    generalize decide (Fin.natAdd m i ∈ u) = q
    generalize decide (Fin.castAdd m j ∈ u) = p'
    generalize decide (Fin.natAdd m j ∈ u) = q'
    cases p <;> cases q <;> cases p' <;> cases q' <;> simp [kode]
  · obtain ⟨u, hu, h⟩ := ne (i, true)
    refine ⟨u, hu, ?_⟩
    rw [locEv, locEv]
    simp only [pat, cc] at h
    revert h
    generalize decide (Fin.castAdd m i ∈ u) = p
    generalize decide (Fin.natAdd m i ∈ u) = q
    generalize decide (Fin.castAdd m j ∈ u) = p'
    generalize decide (Fin.natAdd m j ∈ u) = q'
    cases p <;> cases q <;> cases p' <;> cases q' <;> simp [kode]
  · obtain ⟨u, hu, h⟩ := zero i
    refine ⟨u, hu, ?_⟩
    rw [locEv, locEv]
    simp only [pat, cc] at h
    revert h
    generalize decide (Fin.castAdd m i ∈ u) = p
    generalize decide (Fin.natAdd m i ∈ u) = q
    generalize decide (Fin.castAdd m j ∈ u) = p'
    generalize decide (Fin.natAdd m j ∈ u) = q'
    cases p <;> cases q <;> cases p' <;> cases q' <;> simp [kode]
  · obtain ⟨u, hu, h⟩ := (xe (i, true) j).2
    refine ⟨u, hu, ?_⟩
    rw [locEv, locEv]
    simp only [pat, cc] at h
    revert h
    generalize decide (Fin.castAdd m i ∈ u) = p
    generalize decide (Fin.natAdd m i ∈ u) = q
    generalize decide (Fin.castAdd m j ∈ u) = p'
    generalize decide (Fin.natAdd m j ∈ u) = q'
    cases p <;> cases q <;> cases p' <;> cases q' <;> simp [kode]
  · obtain ⟨u, hu, h⟩ := (xe (i, true) j).1
    refine ⟨u, hu, ?_⟩
    rw [locEv, locEv]
    simp only [pat, cc] at h
    revert h
    generalize decide (Fin.castAdd m i ∈ u) = p
    generalize decide (Fin.natAdd m i ∈ u) = q
    generalize decide (Fin.castAdd m j ∈ u) = p'
    generalize decide (Fin.natAdd m j ∈ u) = q'
    cases p <;> cases q <;> cases p' <;> cases q' <;> simp [kode]


theorem xorK (p q : Bool) : xor p q = decide (kode p q = 1 ∨ kode p q = 2) := by
  cases p <;> cases q <;> simp [kode]
theorem beqK (p q : Bool) : (p == q) = decide ¬(kode p q = 1 ∨ kode p q = 2) := by
  cases p <;> cases q <;> simp [kode]

theorem sepIff {m : Nat} (A : Finset (Wd m)) (fl : Fl A) : (SepT A ∧ SepR A) ↔ UAdm A := by
  constructor
  · rintro ⟨hT, hR⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a a' hne
      obtain ⟨u, hu, h⟩ := hT (loc a.1 (ind a.2)) (loc a'.1 (ind a'.2)) ⟨_, _, T0ind _, rfl⟩
        ⟨_, _, T0ind _, rfl⟩ (distinct a a' hne)
      refine ⟨u, hu, fun e => h ?_⟩
      rw [locEv, locEv, ind_eq, ind_eq]
      exact decide_eq_decide.mpr e
    · intro a
      obtain ⟨u, hu, h⟩ := hR (loc a.1 (ind a.2)) (loc a.1 (fun _ _ => false)) ⟨_, _, T0ind _, rfl⟩
        ⟨_, _, Or.inl rfl, rfl⟩
      refine ⟨u, hu, ?_⟩
      rw [locEv, locEv, ind_eq] at h
      show kode _ _ = _
      simpa [-Fin.natAdd_eq_addNat] using h
    · intro i
      obtain ⟨x, hx, ha, hb, _⟩ := fl i
      refine ⟨x, hx, ?_⟩
      show kode (decide _) (decide _) = 0
      simp [-Fin.natAdd_eq_addNat, ha, hb, kode]
    · intro a i
      constructor
      · obtain ⟨u, hu, h⟩ := hR (loc a.1 (ind a.2)) (loc i (fun a b => xor a b)) ⟨_, _, T0ind _, rfl⟩
          ⟨_, _, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), rfl⟩
        refine ⟨u, hu, fun e => h ?_⟩
        rw [locEv, locEv, ind_eq, xorK]
        exact decide_eq_decide.mpr e
      · obtain ⟨u, hu, h⟩ := hR (loc a.1 (ind a.2)) (loc i (fun a b => a == b)) ⟨_, _, T0ind _, rfl⟩
          ⟨_, _, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), rfl⟩
        refine ⟨u, hu, fun e => h ?_⟩
        rw [locEv, locEv, ind_eq, beqK]
        exact decide_eq_decide.mpr e
  · intro U
    constructor
    · rintro f g ⟨i, φ, hφ, rfl⟩ ⟨j, ψ, hψ, rfl⟩ hne
      apply core A fl U i j φ ψ hφ (Or.inl hψ)
      by_contra hc
      simp only [not_or, not_not, ne_eq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact hne rfl
    · rintro f g ⟨i, φ, hφ, rfl⟩ ⟨j, ψ, hψ, rfl⟩
      apply core A fl U i j φ ψ hφ (Or.inr hψ)
      by_cases hij : i = j
      · left; rintro rfl; exact T0R0 φ hφ hψ
      · exact Or.inr hij


def col {m : Nat} : Fin (m+m) → Fin m := Fin.addCases (fun i => i) (fun i => i)

theorem colC {m : Nat} (i : Fin m) : col (Fin.castAdd m i) = i := by simp [col]
theorem colN {m : Nat} (i : Fin m) : col (Fin.natAdd m i) = i := by
  simp [-Fin.natAdd_eq_addNat, col]

theorem patFlip {m : Nat} (x : Wd m) (i : Fin m) (ha : Fin.castAdd m i ∉ x)
    (hb : Fin.natAdd m i ∉ x) : pat (insert (Fin.castAdd m i) (insert (Fin.natAdd m i) x)) = pat x := by
  funext k
  unfold pat
  by_cases hk : k = i
  · subst hk; simp [-Fin.natAdd_eq_addNat, ha, hb, kode]
  · have j1 : Fin.castAdd m k ≠ Fin.castAdd m i := fun h => hk (Fin.castAdd_inj.mp h)
    have j2 : Fin.natAdd m k ≠ Fin.natAdd m i := fun h => hk ((Fin.natAdd_inj m).mp h)
    have j3 := cneC k i
    have j4 : Fin.natAdd m k ≠ Fin.castAdd m i := fun h => cneC i k h.symm
    simp only [Finset.mem_insert, j1, j2, j3, j4, false_or]

def key {m : Nat} (I : Finset (Fin m)) (x : Wd m) : (Fin m → Fin 3) × Wd m :=
  (pat x, x.filter (fun v => col v ∉ I))

theorem keyCount {m : Nat} (A : Finset (Wd m)) (fl : Fl A) (I : Finset (Fin m)) :
    (A.image (key I)).card + I.card ≤ A.card := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.card_image_of_injOn]
    · simp
    · intro x _ y _ h
      have := congrArg Prod.snd h
      simpa [key] using this
  | insert i I hi ih =>
    let g : (Fin m → Fin 3) × Wd m → (Fin m → Fin 3) × Wd m :=
      fun p => (p.1, p.2.filter (fun v => col v ≠ i))
    have hg : A.image (key (insert i I)) = (A.image (key I)).image g := by
      rw [Finset.image_image]
      apply Finset.image_congr
      intro x _
      simp only [Function.comp, key, g, Finset.filter_filter, Finset.mem_insert, not_or]
      congr 2
      ext v
      simp only [Finset.mem_filter]
      tauto
    obtain ⟨x, hx, ha, hb, hy⟩ := fl i
    have lt : ((A.image (key I)).image g).card < (A.image (key I)).card := by
      apply lt_of_le_of_ne Finset.card_image_le
      intro e
      rw [Finset.card_image_iff] at e
      have hk : key I x ≠ key I (insert (Fin.castAdd m i) (insert (Fin.natAdd m i) x)) := by
        intro h
        have := congrArg (fun p => Fin.castAdd m i ∈ p.2) h
        simp [key, colC, hi, ha] at this
      apply hk
      apply e (Finset.mem_image_of_mem _ hx) (Finset.mem_image_of_mem _ hy)
      simp only [key, g, patFlip x i ha hb, Prod.mk.injEq, true_and]
      ext v
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨⟨h1 | h1 | h1, h2⟩, h3⟩
        · subst h1; exact absurd (colC i) h3
        · subst h1; exact absurd (colN i) h3
        · exact ⟨⟨h1, h2⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨Or.inr (Or.inr h1), h2⟩, h3⟩
    rw [hg, Finset.card_insert_of_notMem hi]
    omega

theorem lower {m : Nat} (A : Finset (Wd m)) (fl : Fl A) : m + (A.image pat).card ≤ A.card := by
  classical
  have h := keyCount A fl Finset.univ
  have e : A.image (key Finset.univ) = (A.image pat).image (fun p => (p, (∅ : Wd m))) := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro x _
    simp [key, Function.comp]
  rw [e, Finset.card_image_of_injective _ (fun p q h => congrArg Prod.fst h)] at h
  simp only [Finset.card_univ, Fintype.card_fin] at h
  omega

def lift {m : Nat} (z : Fin m → Fin 3) : Wd m :=
  (Finset.univ.filter (fun i => z i = 1)).image (Fin.castAdd m) ∪
    (Finset.univ.filter (fun i => z i = 2)).image (Fin.natAdd m)

theorem liftC {m : Nat} (z : Fin m → Fin 3) (i : Fin m) : Fin.castAdd m i ∈ lift z ↔ z i = 1 := by
  simp only [lift, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨k, hk, e⟩ | ⟨k, _, e⟩)
    · rw [← Fin.castAdd_inj.mp e]; exact hk
    · exact absurd e.symm (cneC i k)
  · intro h; exact Or.inl ⟨i, h, rfl⟩

theorem liftN {m : Nat} (z : Fin m → Fin 3) (i : Fin m) : Fin.natAdd m i ∈ lift z ↔ z i = 2 := by
  simp only [lift, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨k, _, e⟩ | ⟨k, hk, e⟩)
    · exact absurd e (cneC k i)
    · rw [← (Fin.natAdd_inj m).mp e]; exact hk
  · intro h; exact Or.inr ⟨i, h, rfl⟩

theorem patLift {m : Nat} (z : Fin m → Fin 3) : pat (lift z) = z := by
  funext i
  unfold pat
  rw [decide_eq_decide.mpr (liftC z i), decide_eq_decide.mpr (liftN z i)]
  generalize z i = t
  fin_cases t <;> simp [kode]

end PEqualNP.Outside.L_meta_53212

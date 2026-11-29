import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1964

open Classical

abbrev Lit (n : Nat) := Fin n × Fin 3 × Bool

def neg {n : Nat} (l : Lit n) : Lit n := (l.1, l.2.1, !l.2.2)

theorem neg_neg {n : Nat} (l : Lit n) : neg (neg l) = l := by
  obtain ⟨v, c, b⟩ := l
  simp [neg]

def third (c d : Fin 3) : Fin 3 := -(c + d)

theorem third_comm (c d : Fin 3) : third c d = third d c := by
  unfold third; rw [add_comm]

variable {n : Nat} (edge : Fin n → Fin n → Prop)

noncomputable def code (p q : Lit n) : Bool × Option (Fin n × Fin 3) :=
  if p = q then (false, none)
  else if p.2.2 = true ∧ q.2.2 = false then
    (if p.1 = q.1 ∧ p.2.1 ≠ q.2.1 then (false, none)
     else if p.2.1 = q.2.1 ∧ (edge p.1 q.1 ∨ edge q.1 p.1) then (false, none)
     else if p.1 = q.1 ∧ p.2.1 = q.2.1 then (true, some (p.1, p.2.1))
     else (true, none))
  else if p.2.2 = false ∧ q.2.2 = true ∧ p.1 = q.1 ∧ p.2.1 ≠ q.2.1 then
    (true, some (p.1, third p.2.1 q.2.1))
  else (true, none)

noncomputable def noArc (A : Fin n → Fin 3 → Bool) (p q : Lit n) : Bool :=
  (code edge p q).2.elim (code edge p q).1 (fun vc => A vc.1 vc.2)

def Arc (A : Fin n → Fin 3 → Bool) (p q : Lit n) : Prop := noArc edge A p q = false

theorem arc_iff (A : Fin n → Fin 3 → Bool) (v w : Fin n) (c d : Fin 3) (b e : Bool) :
    Arc edge A (v, c, b) (w, d, e) ↔ ((v, c, b) = (w, d, e)) ∨
      (b = true ∧ e = false ∧ ((v = w ∧ c ≠ d) ∨ (c = d ∧ (edge v w ∨ edge w v)) ∨
        (v = w ∧ c = d ∧ A v c = false))) ∨
      (b = false ∧ e = true ∧ v = w ∧ c ≠ d ∧ A v (third c d) = false) := by
  simp only [Arc, noArc, code]
  split_ifs <;> simp_all

theorem arc_neg (A : Fin n → Fin 3 → Bool) (p q : Lit n) (h : Arc edge A p q) :
    Arc edge A (neg q) (neg p) := by
  obtain ⟨v, c, b⟩ := p
  obtain ⟨w, d, e⟩ := q
  simp only [neg]
  rw [arc_iff] at h ⊢
  rcases h with h | h | h
  · simp_all
  · obtain ⟨rfl, rfl, h⟩ := h
    right; left
    refine ⟨rfl, rfl, ?_⟩
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, rfl, h⟩
    · exact Or.inl ⟨rfl, Ne.symm h⟩
    · exact Or.inr (Or.inl ⟨rfl, h.symm⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl, h⟩)
  · obtain ⟨rfl, rfl, rfl, h1, h2⟩ := h
    right; right
    refine ⟨rfl, rfl, rfl, Ne.symm h1, ?_⟩
    rwa [third_comm]

abbrev Reach (A : Fin n → Fin 3 → Bool) := Relation.ReflTransGen (Arc edge A)

theorem reach_neg (A : Fin n → Fin 3 → Bool) {p q : Lit n} (h : Reach edge A p q) :
    Reach edge A (neg q) (neg p) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (arc_neg edge A _ _ hbc) ih

def Fits (A : Fin n → Fin 3 → Bool) (f : Fin n → Fin 3) : Prop :=
  (∀ u v, edge u v → f u ≠ f v) ∧ ∀ v, A v (f v) = true

def Tr (f : Fin n → Fin 3) (l : Lit n) : Prop := decide (f l.1 = l.2.1) = l.2.2

theorem fin3_aux : ∀ x c d : Fin 3, c ≠ d → x ≠ c → x ≠ third c d → x = d := by
  unfold third; decide

theorem arc_sound (A : Fin n → Fin 3 → Bool) (f : Fin n → Fin 3) (hf : Fits edge A f)
    (p q : Lit n) (h : Arc edge A p q) (hp : Tr f p) : Tr f q := by
  obtain ⟨v, c, b⟩ := p
  obtain ⟨w, d, e⟩ := q
  rw [arc_iff] at h
  simp only [Tr] at hp ⊢
  rcases h with h | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, rfl, h1, h2⟩
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact hp
  · simp only [decide_eq_true_eq] at hp
    simp only [decide_eq_false_iff_not]
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, rfl, h⟩
    · rw [hp]; exact h
    · intro hw
      rcases h with h | h
      · exact hf.1 v w h (hp.trans hw.symm)
      · exact hf.1 w v h (hw.trans hp.symm)
    · have := hf.2 v
      rw [hp, h] at this
      exact absurd this (by simp)
  · simp only [decide_eq_false_iff_not] at hp
    simp only [decide_eq_true_eq]
    refine fin3_aux _ _ _ h1 hp ?_
    intro hx
    have := hf.2 v
    rw [hx, h2] at this
    exact absurd this (by simp)

theorem reach_sound (A : Fin n → Fin 3 → Bool) (f : Fin n → Fin 3) (hf : Fits edge A f)
    {p q : Lit n} (h : Reach edge A p q) (hp : Tr f p) : Tr f q := by
  induction h with
  | refl => exact hp
  | tail _ hbc ih => exact arc_sound edge A f hf _ _ hbc ih

theorem tr_neg (f : Fin n → Fin 3) (l : Lit n) : Tr f (neg l) ↔ ¬ Tr f l := by
  obtain ⟨v, c, b⟩ := l
  simp only [Tr, neg]
  cases b <;> by_cases h : f v = c <;> simp [h]

def Consistent (A : Fin n → Fin 3 → Bool) : Prop :=
  ∀ l, ¬ (Reach edge A l (neg l) ∧ Reach edge A (neg l) l)

theorem consistent_of_fits (A : Fin n → Fin 3 → Bool) (f : Fin n → Fin 3) (hf : Fits edge A f) :
    Consistent edge A := by
  intro l ⟨h1, h2⟩
  by_cases hl : Tr f l
  · exact (tr_neg f l).mp (reach_sound edge A f hf h1 hl) hl
  · have := reach_sound edge A f hf h2 ((tr_neg f l).mpr hl)
    exact hl this

def Good (A : Fin n → Fin 3 → Bool) (S : Set (Lit n)) : Prop :=
  (∀ p q, p ∈ S → Arc edge A p q → q ∈ S) ∧ ∀ l, ¬ (l ∈ S ∧ neg l ∈ S)

theorem Good.reach {A : Fin n → Fin 3 → Bool} {S : Set (Lit n)} (hS : Good edge A S)
    {p q : Lit n} (hp : p ∈ S) (h : Reach edge A p q) : q ∈ S := by
  induction h with
  | refl => exact hp
  | tail _ hbc ih => exact hS.1 _ _ ih hbc

theorem good_empty (A : Fin n → Fin 3 → Bool) : Good edge A ∅ := by
  simp [Good]

theorem extend (A : Fin n → Fin 3 → Bool) {S : Set (Lit n)} (hS : Good edge A S) (l : Lit n)
    (h1 : ¬ Reach edge A l (neg l)) (h2 : neg l ∉ S) :
    Good edge A (S ∪ {x | Reach edge A l x}) := by
  refine ⟨?_, ?_⟩
  · rintro p q (hp | hp) hpq
    · exact Or.inl (hS.1 p q hp hpq)
    · exact Or.inr (Relation.ReflTransGen.tail hp hpq)
  · rintro x ⟨hx | hx, hnx | hnx⟩
    · exact hS.2 x ⟨hx, hnx⟩
    · have := reach_neg edge A hnx
      rw [neg_neg] at this
      exact h2 (hS.reach edge hx this)
    · have := reach_neg edge A hx
      exact h2 (hS.reach edge hnx this)
    · have := reach_neg edge A hnx
      rw [neg_neg] at this
      exact h1 (hx.trans this)

theorem total (A : Fin n → Fin 3 → Bool) (hc : Consistent edge A) {S0 : Set (Lit n)}
    (h0 : Good edge A S0) : ∀ ls : List (Lit n),
    ∃ S, S0 ⊆ S ∧ Good edge A S ∧ ∀ l ∈ ls, l ∈ S ∨ neg l ∈ S := by
  intro ls
  induction ls with
  | nil => exact ⟨S0, le_rfl, h0, by simp⟩
  | cons l ls ih =>
    obtain ⟨S, hS0, hS, hls⟩ := ih
    by_cases hin : l ∈ S ∨ neg l ∈ S
    · refine ⟨S, hS0, hS, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hin
      · exact hls x hx
    · push Not at hin
      by_cases hr : Reach edge A l (neg l)
      · have hr' : ¬ Reach edge A (neg l) (neg (neg l)) := by
          rw [neg_neg]; exact fun h => hc l ⟨hr, h⟩
        have h2 : neg (neg l) ∉ S := by rw [neg_neg]; exact hin.1
        refine ⟨_, hS0.trans Set.subset_union_left, extend edge A hS (neg l) hr' h2, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inr (Or.inr Relation.ReflTransGen.refl)
        · exact (hls x hx).imp Or.inl Or.inl
      · refine ⟨_, hS0.trans Set.subset_union_left, extend edge A hS l hr hin.2, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inl (Or.inr Relation.ReflTransGen.refl)
        · exact (hls x hx).imp Or.inl Or.inl

theorem fin3_aux2 : ∀ c0 : Fin 3, c0 + 1 ≠ c0 + 2 ∧ third (c0 + 1) (c0 + 2) = c0 := by
  unfold third; decide

theorem coloring (A : Fin n → Fin 3 → Bool) (hA : ∀ v, ∃ c, A v c = false) {S : Set (Lit n)}
    (hS : Good edge A S) (ht : ∀ l, l ∈ S ∨ neg l ∈ S) :
    ∃ f, Fits edge A f ∧ ∀ v c, (v, c, true) ∈ S → f v = c := by
  have hex : ∀ v, ∃ c, (v, c, true) ∈ S := by
    intro v
    by_contra hno
    push Not at hno
    obtain ⟨c0, hc0⟩ := hA v
    have hF : (v, c0 + 1, false) ∈ S := by
      rcases ht (v, c0 + 1, true) with h | h
      · exact absurd h (hno _)
      · exact h
    have harc : Arc edge A (v, c0 + 1, false) (v, c0 + 2, true) := by
      rw [arc_iff]
      right; right
      refine ⟨rfl, rfl, rfl, (fin3_aux2 c0).1, ?_⟩
      rw [(fin3_aux2 c0).2]; exact hc0
    exact hno _ (hS.1 _ _ hF harc)
  have huniq : ∀ v c d, (v, c, true) ∈ S → (v, d, true) ∈ S → c = d := by
    intro v c d hc hd
    by_contra hne
    have harc : Arc edge A (v, c, true) (v, d, false) := by
      rw [arc_iff]; right; left
      exact ⟨rfl, rfl, Or.inl ⟨rfl, hne⟩⟩
    exact hS.2 (v, d, true) ⟨hd, hS.1 _ _ hc harc⟩
  choose f hf using hex
  have hmem : ∀ v c, (v, c, true) ∈ S → f v = c := fun v c h => huniq v _ _ (hf v) h
  refine ⟨f, ⟨?_, ?_⟩, hmem⟩
  · intro u w he hfe
    have harc : Arc edge A (u, f u, true) (w, f u, false) := by
      rw [arc_iff]; right; left
      exact ⟨rfl, rfl, Or.inr (Or.inl ⟨rfl, Or.inl he⟩)⟩
    have h1 := hS.1 _ _ (hf u) harc
    have h2 := hf w
    rw [← hfe] at h2
    exact hS.2 (w, f u, true) ⟨h2, h1⟩
  · intro v
    by_contra hv
    simp only [Bool.not_eq_true] at hv
    have harc : Arc edge A (v, f v, true) (v, f v, false) := by
      rw [arc_iff]; right; left
      exact ⟨rfl, rfl, Or.inr (Or.inr ⟨rfl, rfl, hv⟩)⟩
    exact hS.2 (v, f v, true) ⟨hf v, hS.1 _ _ (hf v) harc⟩

theorem total_all (A : Fin n → Fin 3 → Bool) (hc : Consistent edge A) {S0 : Set (Lit n)}
    (h0 : Good edge A S0) : ∃ S, S0 ⊆ S ∧ Good edge A S ∧ ∀ l, l ∈ S ∨ neg l ∈ S := by
  obtain ⟨S, h1, h2, h3⟩ := total edge A hc h0 (Finset.univ : Finset (Lit n)).toList
  exact ⟨S, h1, h2, fun l => h3 l (by simp)⟩

theorem sat_iff (A : Fin n → Fin 3 → Bool) (hA : ∀ v, ∃ c, A v c = false) :
    Consistent edge A ↔ ∃ f, Fits edge A f := by
  constructor
  · intro hc
    obtain ⟨S, -, hS, ht⟩ := total_all edge A hc (good_empty edge A)
    obtain ⟨f, hf, -⟩ := coloring edge A hA hS ht
    exact ⟨f, hf⟩
  · rintro ⟨f, hf⟩
    exact consistent_of_fits edge A f hf

theorem tap_iff (A : Fin n → Fin 3 → Bool) (hA : ∀ v, ∃ c, A v c = false)
    (u : Fin n) (a : Fin 3) (v : Fin n) (b : Fin 3) :
    (Consistent edge A ∧ ¬ Reach edge A (u, a, true) (neg (u, a, true)) ∧
      ¬ Reach edge A (v, b, true) (neg (v, b, true)) ∧
      ¬ Reach edge A (u, a, true) (neg (v, b, true))) ↔
    ∃ f, Fits edge A f ∧ f u = a ∧ f v = b := by
  constructor
  · rintro ⟨hc, h1, h2, h3⟩
    have g1 := extend edge A (good_empty edge A) (u, a, true) h1 (by simp)
    have g2 := extend edge A g1 (v, b, true) h2 (by
      rintro (h | h)
      · exact h
      · exact h3 h)
    obtain ⟨S, hS0, hS, ht⟩ := total_all edge A hc g2
    obtain ⟨f, hf, hm⟩ := coloring edge A hA hS ht
    refine ⟨f, hf, hm _ _ ?_, hm _ _ ?_⟩
    · exact hS0 (Or.inl (Or.inr Relation.ReflTransGen.refl))
    · exact hS0 (Or.inr Relation.ReflTransGen.refl)
  · rintro ⟨f, hf, rfl, rfl⟩
    have hu : Tr f (u, f u, true) := by simp [Tr]
    have hv : Tr f (v, f v, true) := by simp [Tr]
    refine ⟨consistent_of_fits edge A f hf, ?_, ?_, ?_⟩
    · intro h; exact (tr_neg f _).mp (reach_sound edge A f hf h hu) hu
    · intro h; exact (tr_neg f _).mp (reach_sound edge A f hf h hv) hv
    · intro h; exact (tr_neg f _).mp (reach_sound edge A f hf h hu) hv

end PEqualNP.Outside.L_lib_1964

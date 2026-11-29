import Mathlib

namespace PEqualNP.Outside.L_lib_1307

def bit (P k : ℕ) : ℕ := P / 2 ^ k % 2

lemma bit_lt (P k : ℕ) : bit P k < 2 := Nat.mod_lt _ (by norm_num)

lemma bit_mod (P D k : ℕ) (h : k < D) : bit (P % 2 ^ D) k = bit P k := by
  unfold bit
  have h2 : 2 ^ D = 2 ^ k * 2 ^ (D - k) := by
    rw [← pow_add]; congr 1; omega
  rw [h2, Nat.mod_mul_right_div_self]
  apply Nat.mod_mod_of_dvd
  exact dvd_pow_self 2 (by omega)

lemma mod_of_bits (P Q : ℕ) : ∀ D, (∀ k < D, bit P k = bit Q k) → P % 2 ^ D = Q % 2 ^ D := by
  intro D
  induction D with
  | zero => intro _; simp [Nat.mod_one]
  | succ D ih =>
    intro h
    rw [Nat.mod_pow_succ, Nat.mod_pow_succ (x := Q), ih (fun k hk => h k (by omega))]
    have := h D (by omega)
    unfold bit at this
    rw [this]

lemma bit_add_mul (p r D : ℕ) (hp : p < 2 ^ D) (hr : r < 2) : bit (p + r * 2 ^ D) D = r := by
  unfold bit
  have hpos : 0 < 2 ^ D := by positivity
  rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hp]
  omega

def memAbs (D P T z : ℕ) : Bool :=
  if z % 3 = 2 then decide (T ≤ z / 3) else (decide (D ≤ z / 3) || decide (z % 3 = bit P (z / 3)))

lemma sub_abs (d D1 P1 T1 D2 P2 T2 : ℕ) (hD1 : D1 ≤ d) (hD2 : D2 ≤ d) (hP1 : P1 < 2 ^ D1) :
    (∀ z < 3 * d, memAbs D2 P2 T2 z = true → memAbs D1 P1 T1 z = true) ↔
      ((D1 ≤ D2 ∧ P2 % 2 ^ D1 = P1) ∧ (T1 ≤ T2 ∨ d ≤ T2)) := by
  constructor
  · intro h
    have hD : D1 ≤ D2 := by
      by_contra hc
      have h0 := h (3 * D2) (by omega)
      have h1 := h (3 * D2 + 1) (by omega)
      simp only [memAbs] at h0 h1
      have e0 : 3 * D2 % 3 = 0 := by omega
      have e1 : (3 * D2 + 1) % 3 = 1 := by omega
      have f0 : 3 * D2 / 3 = D2 := by omega
      have f1 : (3 * D2 + 1) / 3 = D2 := by omega
      rw [e0, f0] at h0
      rw [e1, f1] at h1
      simp at h0 h1
      omega
    refine ⟨⟨hD, ?_⟩, ?_⟩
    · have hb : ∀ k < D1, bit P2 k = bit P1 k := by
        intro k hk
        have hb2 := bit_lt P2 k
        have := h (3 * k + bit P2 k) (by omega)
        simp only [memAbs] at this
        have e0 : (3 * k + bit P2 k) % 3 = bit P2 k := by omega
        have f0 : (3 * k + bit P2 k) / 3 = k := by omega
        rw [e0, f0] at this
        have hne : bit P2 k ≠ 2 := by omega
        simp [hne] at this
        omega
      rw [mod_of_bits P2 P1 D1 hb, Nat.mod_eq_of_lt hP1]
    · by_contra hc
      push Not at hc
      have := h (3 * T2 + 2) (by omega)
      simp only [memAbs] at this
      have e0 : (3 * T2 + 2) % 3 = 2 := by omega
      have f0 : (3 * T2 + 2) / 3 = T2 := by omega
      rw [e0, f0] at this
      simp at this
      omega
  · rintro ⟨⟨hD, hP⟩, hT⟩ z hz hm
    simp only [memAbs] at hm ⊢
    by_cases hc : z % 3 = 2
    · simp only [hc, ite_true, decide_eq_true_eq] at hm ⊢
      omega
    · simp only [hc, ite_false, Bool.or_eq_true, decide_eq_true_eq] at hm ⊢
      by_cases hk : D1 ≤ z / 3
      · exact Or.inl hk
      · right
        rcases hm with hm | hm
        · omega
        · rw [hm, ← hP, bit_mod P2 D1 (z / 3) (by omega)]


def dl (i : ℕ) : ℕ := Nat.log 2 (i / 3 + 1)
def pp (i : ℕ) : ℕ := i / 3 + 1 - 2 ^ dl i
def DD (i : ℕ) : ℕ := if i % 3 = 2 then dl i else dl i + 1
def PP (i : ℕ) : ℕ := if i % 3 = 2 then pp i else pp i + (i % 3) * 2 ^ dl i
def TT (i : ℕ) : ℕ := dl i + 1

lemma dec (d i : ℕ) (hi : i < 3 * 2 ^ d - 3) :
    dl i < d ∧ i / 3 + 1 = 2 ^ dl i + pp i ∧ pp i < 2 ^ dl i := by
  have hne : i / 3 + 1 ≠ 0 := by omega
  have h1 := Nat.pow_log_le_self 2 hne
  have h2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (i / 3 + 1)
  have hlt : i / 3 + 1 < 2 ^ d := by omega
  have h3 := Nat.log_lt_of_lt_pow hne hlt
  have h4 : 2 ^ (Nat.log 2 (i / 3 + 1)).succ = 2 * 2 ^ Nat.log 2 (i / 3 + 1) := by
    rw [Nat.pow_succ]; ring
  unfold pp dl
  omega

lemma itemF (d i : ℕ) (hi : i < 3 * 2 ^ d - 3) :
    1 ≤ TT i ∧ TT i ≤ d ∧ DD i ≤ d ∧ PP i < 2 ^ DD i ∧ DD i ≤ TT i ∧
    (i % 3 = 2 → DD i + 1 = TT i ∧ PP i = pp i) ∧
    (i % 3 ≠ 2 → DD i = TT i ∧ PP i = pp i + (i % 3) * 2 ^ dl i) ∧
    TT i = dl i + 1 ∧ dl i < d ∧ i / 3 + 1 = 2 ^ dl i + pp i ∧ pp i < 2 ^ dl i := by
  obtain ⟨h1, h2, h3⟩ := dec d i hi
  have hX : 2 ^ (dl i + 1) = 2 * 2 ^ dl i := by rw [pow_succ]; ring
  unfold DD PP TT
  by_cases hr : i % 3 = 2
  · simp only [hr, ite_true]
    simp only [ne_eq, not_true_eq_false, false_imp_iff, implies_true, and_true, true_and]
    omega
  · simp only [hr, ite_false]
    have hr' : i % 3 = 0 ∨ i % 3 = 1 := by omega
    rcases hr' with hr' | hr' <;> rw [hr'] <;> simp <;> omega

lemma key (d i j : ℕ) (hi : i < 3 * 2 ^ d - 3) (hj : j < 3 * 2 ^ d - 3)
    (hD : DD i = DD j) (hP : PP i = PP j) (hT : TT i = TT j) : i = j := by
  obtain ⟨-, -, -, -, -, mi, ci, ti, -, ui, pi⟩ := itemF d i hi
  obtain ⟨-, -, -, -, -, mj, cj, tj, -, uj, pj⟩ := itemF d j hj
  have hdl : dl i = dl j := by omega
  rw [hdl] at ci ui pi
  generalize 2 ^ dl j = X at *
  by_cases ri : i % 3 = 2 <;> by_cases rj : j % 3 = 2
  · have := mi ri; have := mj rj; omega
  · have := mi ri; have := cj rj; omega
  · have := ci ri; have := mj rj; omega
  · obtain ⟨-, ci⟩ := ci ri
    obtain ⟨-, cj⟩ := cj rj
    have hi' : i % 3 = 0 ∨ i % 3 = 1 := by omega
    have hj' : j % 3 = 0 ∨ j % 3 = 1 := by omega
    rcases hi' with h1 | h1 <;> rcases hj' with h2 | h2 <;> rw [h1] at ci <;> rw [h2] at cj <;>
      simp at ci cj <;> omega

lemma mk (d δ p r : ℕ) (hδ : δ < d) (hp : p < 2 ^ δ) (hr : r < 3) :
    3 * (2 ^ δ + p - 1) + r < 3 * 2 ^ d - 3 ∧ dl (3 * (2 ^ δ + p - 1) + r) = δ ∧
      pp (3 * (2 ^ δ + p - 1) + r) = p ∧ (3 * (2 ^ δ + p - 1) + r) % 3 = r := by
  have hpos : 1 ≤ 2 ^ δ := Nat.one_le_two_pow
  have hX : 2 ^ (δ + 1) = 2 * 2 ^ δ := by rw [pow_succ]; ring
  have hle : 2 ^ (δ + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hu : (3 * (2 ^ δ + p - 1) + r) / 3 + 1 = 2 ^ δ + p := by omega
  have hdl : dl (3 * (2 ^ δ + p - 1) + r) = δ := by
    unfold dl
    rw [hu]
    apply Nat.log_eq_of_pow_le_of_lt_pow <;> omega
  refine ⟨by omega, hdl, ?_, by omega⟩
  unfold pp
  rw [hdl, hu]
  omega


def xs (d i : ℕ) : Finset (Fin (3 * d)) :=
  Finset.univ.filter (fun z => memAbs (DD i) (PP i) (TT i) z.val = true)

def Rl (d j i : ℕ) : Prop :=
  (DD i ≤ DD j ∧ PP j % 2 ^ DD i = PP i) ∧ (TT i ≤ TT j ∨ d ≤ TT j)

lemma sub_iff (d i j : ℕ) (hi : i < 3 * 2 ^ d - 3) (hj : j < 3 * 2 ^ d - 3) :
    xs d j ⊆ xs d i ↔ Rl d j i := by
  obtain ⟨-, -, hDi, hPi, -⟩ := itemF d i hi
  obtain ⟨-, -, hDj, -⟩ := itemF d j hj
  unfold Rl
  rw [← sub_abs d (DD i) (PP i) (TT i) (DD j) (PP j) (TT j) hDi hDj hPi]
  constructor
  · intro h z hz hm
    have := h (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨z, hz⟩ : Fin (3 * d)), hm⟩)
    exact (Finset.mem_filter.mp this).2
  · intro h z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h z.val z.isLt (Finset.mem_filter.mp hz).2⟩

lemma S1 (d i j : ℕ) (hi : i < 3 * 2 ^ d - 3) (hj : j < 3 * 2 ^ d - 3) (h : Rl d j i) (hne : j ≠ i) :
    DD i < DD j ∨ (DD i = DD j ∧ j % 3 = 2 ∧ i % 3 ≠ 2 ∧ PP j = PP i) := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨ti1, tid, -, -, -, mi, ci, -⟩ := itemF d i hi
  obtain ⟨-, -, -, pj, -, mj, cj, -⟩ := itemF d j hj
  rcases Nat.lt_or_ge (DD i) (DD j) with hlt | hge
  · exact Or.inl hlt
  · right
    have hD : DD i = DD j := by omega
    rw [hD, Nat.mod_eq_of_lt pj] at h2
    by_cases ri : i % 3 = 2 <;> by_cases rj : j % 3 = 2
    · have := mi ri; have := mj rj
      exact absurd (key d j i hj hi hD.symm h2 (by omega)) hne
    · have := mi ri; have := cj rj; omega
    · exact ⟨hD, rj, ri, h2⟩
    · have := ci ri; have := cj rj
      exact absurd (key d j i hj hi hD.symm h2 (by omega)) hne

lemma S3 (d i r : ℕ) (hi : i < 3 * 2 ^ d - 3) (hm : i % 3 = 2) (hr : r < 2) :
    3 * (i / 3) + r < 3 * 2 ^ d - 3 ∧ (3 * (i / 3) + r) % 3 = r ∧
    DD (3 * (i / 3) + r) = DD i + 1 ∧ PP (3 * (i / 3) + r) = PP i + r * 2 ^ DD i ∧
    TT (3 * (i / 3) + r) = TT i ∧ Rl d (3 * (i / 3) + r) i := by
  have hc : 3 * (i / 3) + r < 3 * 2 ^ d - 3 := by omega
  have hdiv : (3 * (i / 3) + r) / 3 = i / 3 := by omega
  have hdl : dl (3 * (i / 3) + r) = dl i := by unfold dl; rw [hdiv]
  have hpp : pp (3 * (i / 3) + r) = pp i := by unfold pp; rw [hdl, hdiv]
  have hmod : (3 * (i / 3) + r) % 3 = r := by omega
  obtain ⟨-, -, -, -, -, mi, -⟩ := itemF d i hi
  obtain ⟨-, -, -, -, -, -, cc, -⟩ := itemF d _ hc
  obtain ⟨mi1, mi2⟩ := mi hm
  obtain ⟨cc1, cc2⟩ := cc (by omega)
  have hDi : DD i = dl i := by unfold DD; simp [hm]
  have hT : TT (3 * (i / 3) + r) = TT i := by unfold TT; rw [hdl]
  have hD : DD (3 * (i / 3) + r) = DD i + 1 := by unfold TT at cc1 mi1; omega
  have hP : PP (3 * (i / 3) + r) = PP i + r * 2 ^ DD i := by
    rw [cc2, hmod, hpp, hdl, mi2, hDi]
  refine ⟨hc, hmod, hD, hP, hT, ⟨⟨by omega, ?_⟩, Or.inl (le_of_eq hT.symm)⟩⟩
  rw [hP, Nat.add_mul_mod_self_right]
  obtain ⟨-, -, -, pi, -⟩ := itemF d i hi
  exact Nat.mod_eq_of_lt pi

lemma S4 (d i e : ℕ) (hi : i < 3 * 2 ^ d - 3) (he : e < 3 * 2 ^ d - 3) (hm : i % 3 = 2)
    (h : Rl d e i) (hlt : DD i < DD e) : Rl d e (3 * (i / 3) + bit (PP e) (DD i)) := by
  have hb := bit_lt (PP e) (DD i)
  obtain ⟨-, -, hD, hP, hT, -⟩ := S3 d i (bit (PP e) (DD i)) hi hm hb
  obtain ⟨-, -, -, -, -, mi, -⟩ := itemF d i hi
  obtain ⟨-, -, -, -, dte, -⟩ := itemF d e he
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨⟨by omega, ?_⟩, Or.inl (by have := (mi hm).1; omega)⟩
  rw [hD, hP, Nat.mod_pow_succ, h2]
  unfold bit
  ring

lemma S5 (d i e : ℕ) (hi : i < 3 * 2 ^ d - 3) (hm : i % 3 = 2)
    (h0 : Rl d e (3 * (i / 3) + 0)) (h1 : Rl d e (3 * (i / 3) + 1)) : False := by
  obtain ⟨-, -, hD0, hP0, -⟩ := S3 d i 0 hi hm (by norm_num)
  obtain ⟨-, -, hD1, hP1, -⟩ := S3 d i 1 hi hm (by norm_num)
  obtain ⟨⟨-, a0⟩, -⟩ := h0
  obtain ⟨⟨-, a1⟩, -⟩ := h1
  rw [hD0, hP0] at a0
  rw [hD1, hP1] at a1
  have : 0 < 2 ^ DD i := by positivity
  omega

lemma S6 (d i j : ℕ) (hi : i < 3 * 2 ^ d - 3) (hj : j < 3 * 2 ^ d - 3) (hm : i % 3 = 2)
    (hc : j % 3 ≠ 2) (hD : DD j = DD i + 1) (h : Rl d j i) : j = 3 * (i / 3) + j % 3 := by
  obtain ⟨hc', -, hDc, hPc, hTc, -⟩ := S3 d i (j % 3) hi hm (by omega)
  obtain ⟨-, -, -, -, -, mi, -⟩ := itemF d i hi
  obtain ⟨-, -, -, -, -, -, cj, tj, -, -, pj⟩ := itemF d j hj
  obtain ⟨cj1, cj2⟩ := cj hc
  obtain ⟨mi1, -⟩ := mi hm
  obtain ⟨⟨-, h2⟩, -⟩ := h
  have hdl : dl j = DD i := by omega
  rw [hdl] at cj2 pj
  apply key d j _ hj hc' (by omega) _ (by omega)
  rw [hPc, cj2]
  rw [cj2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt pj] at h2
  rw [h2]

lemma DD_merge (k : ℕ) (h : k % 3 = 2) : DD k = dl k := by unfold DD; simp [h]

lemma S2 (d i : ℕ) (hi : i < 3 * 2 ^ d - 3) (hlt : DD i < d) :
    3 * (2 ^ DD i + PP i - 1) + 2 < 3 * 2 ^ d - 3 ∧ (3 * (2 ^ DD i + PP i - 1) + 2) % 3 = 2 ∧
    DD (3 * (2 ^ DD i + PP i - 1) + 2) = DD i ∧ PP (3 * (2 ^ DD i + PP i - 1) + 2) = PP i ∧
    TT (3 * (2 ^ DD i + PP i - 1) + 2) = DD i + 1 := by
  obtain ⟨-, -, -, pi, -⟩ := itemF d i hi
  obtain ⟨h1, h2, h3, h4⟩ := mk d (DD i) (PP i) 2 hlt pi (by norm_num)
  obtain ⟨-, -, -, -, -, mi, -⟩ := itemF d _ h1
  obtain ⟨mi1, mi2⟩ := mi h4
  refine ⟨h1, h4, ?_, ?_, ?_⟩
  · rw [DD_merge _ h4, h2]
  · rw [mi2, h3]
  · unfold TT; rw [h2]

lemma root (d : ℕ) (hd : 1 ≤ d) : 2 < 3 * 2 ^ d - 3 ∧ DD 2 = 0 ∧ PP 2 = 0 ∧ TT 2 = 1 := by
  have : 2 ≤ 2 ^ d := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  have hdl : dl 2 = 0 := by unfold dl; simp
  refine ⟨by omega, ?_, ?_, ?_⟩
  · unfold DD; simp [hdl]
  · unfold PP pp; simp [hdl]
  · unfold TT; simp [hdl]

lemma root_top (d j : ℕ) (hd : 1 ≤ d) (hj : j < 3 * 2 ^ d - 3) : Rl d j 2 := by
  obtain ⟨-, h1, h2, h3⟩ := root d hd
  obtain ⟨t1, -⟩ := itemF d j hj
  refine ⟨⟨by omega, ?_⟩, Or.inl (by omega)⟩
  rw [h1, h2]; simp [Nat.mod_one]


def bef (a b : ℕ × Finset (Fin 2)) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ⊆ b.2)

lemma bef_le {a b : ℕ × Finset (Fin 2)} (h1 : a.1 ≤ b.1) (h2 : a.2 ⊆ b.2) : bef a b := by
  rcases Nat.lt_or_ge a.1 b.1 with h | h
  · exact Or.inl h
  · exact Or.inr ⟨by omega, h2⟩

lemma bef_lt {a b : ℕ × Finset (Fin 2)} (h1 : a.1 < b.1) : bef a b := Or.inl h1

lemma bef_level {a b : ℕ × Finset (Fin 2)} (h : bef a b) : a.1 ≤ b.1 := by
  rcases h with h | ⟨h, _⟩ <;> omega

def okW (k : ℕ) (w : Finset (Fin 2)) : Prop :=
  (k = 0 → (0 : Fin 2) ∈ w) ∧ (k = 1 → (1 : Fin 2) ∈ w) ∧ (k = 2 → ¬ ((0 : Fin 2) ∈ w ∧ (1 : Fin 2) ∈ w))

def SC (d : ℕ) (ok : Fin (3 * 2 ^ d - 3) → Prop) (g : Fin (3 * 2 ^ d - 3) → ℕ × Finset (Fin 2)) :
    Prop :=
  ∀ i, (ok i → okW (i.val % 3) (g i).2) ∧
    ∀ j, j ≠ i → xs d j.val ⊆ xs d i.val → bef (g j) (g i)

lemma xs_inj (d : ℕ) (i j : Fin (3 * 2 ^ d - 3)) (h : xs d j.val = xs d i.val) : j = i := by
  have h1 := (sub_iff d i j i.isLt j.isLt).mp (le_of_eq h)
  have h2 := (sub_iff d j i j.isLt i.isLt).mp (le_of_eq h.symm)
  obtain ⟨⟨a1, a2⟩, a3⟩ := h1
  obtain ⟨⟨b1, b2⟩, b3⟩ := h2
  obtain ⟨-, ti, -, pi, -⟩ := itemF d i i.isLt
  obtain ⟨-, tj, -, pj, -⟩ := itemF d j j.isLt
  have hD : DD j = DD i := by omega
  rw [hD, Nat.mod_eq_of_lt pi] at b2
  exact Fin.ext (key d j i j.isLt i.isLt hD b2.symm (by omega))

lemma children (d : ℕ) (i : Fin (3 * 2 ^ d - 3)) (hm : i.val % 3 = 2) (r : ℕ) (hr : r < 2) :
    ∃ c : Fin (3 * 2 ^ d - 3), c.val = 3 * (i.val / 3) + r ∧ c.val % 3 = r ∧
      DD c.val = DD i.val + 1 ∧ c ≠ i ∧ xs d c.val ⊆ xs d i.val := by
  obtain ⟨h1, h2, h3, -, -, h6⟩ := S3 d i.val r i.isLt hm hr
  refine ⟨⟨_, h1⟩, rfl, h2, h3, ?_, (sub_iff d i.val _ i.isLt h1).mpr h6⟩
  intro h
  have := congrArg Fin.val h
  simp only at this
  omega

lemma mergeBelow (d : ℕ) (c : Fin (3 * 2 ^ d - 3)) (hc : c.val % 3 ≠ 2) (hlt : DD c.val < d) :
    ∃ mc : Fin (3 * 2 ^ d - 3), mc.val % 3 = 2 ∧ DD mc.val = DD c.val ∧ mc ≠ c ∧
      xs d mc.val ⊆ xs d c.val := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := S2 d c.val c.isLt hlt
  refine ⟨⟨_, h1⟩, h2, h3, ?_, ?_⟩
  · intro h
    have := congrArg Fin.val h
    simp only at this
    omega
  · rw [sub_iff d c.val _ c.isLt h1]
    obtain ⟨-, -, -, -, -, -, cc, -⟩ := itemF d c.val c.isLt
    refine ⟨⟨by omega, ?_⟩, Or.inl ?_⟩
    · rw [h4]
      obtain ⟨-, -, -, pc, -⟩ := itemF d c.val c.isLt
      exact Nat.mod_eq_of_lt pc
    · have := (cc hc).1; omega

lemma mergeStep (a0 a1 b : ℕ × Finset (Fin 2)) (L : ℕ) (h0 : bef a0 b) (h1 : bef a1 b)
    (l0 : L ≤ a0.1) (l1 : L ≤ a1.1) (w0 : okW 0 a0.2) (w1 : okW 1 a1.2) (wb : okW 2 b.2) :
    L + 1 ≤ b.1 := by
  by_contra hc
  rcases h0 with h0 | ⟨e0, s0⟩
  · omega
  rcases h1 with h1 | ⟨e1, s1⟩
  · omega
  exact wb.2.2 rfl ⟨s0 (w0.1 rfl), s1 (w1.2.1 rfl)⟩

lemma lowS (d : ℕ) (ok : Fin (3 * 2 ^ d - 3) → Prop) (g : Fin (3 * 2 ^ d - 3) → ℕ × Finset (Fin 2))
    (hsc : SC d ok g) : ∀ n, ∀ i : Fin (3 * 2 ^ d - 3), i.val % 3 = 2 → DD i.val + n + 1 = d →
      (∀ j : Fin (3 * 2 ^ d - 3), xs d j.val ⊆ xs d i.val → ok j) → n + 1 ≤ (g i).1 := by
  intro n
  induction n with
  | zero =>
    intro i hm hD hok
    obtain ⟨c0, -, m0, -, n0, s0⟩ := children d i hm 0 (by norm_num)
    obtain ⟨c1, -, m1, -, n1, s1⟩ := children d i hm 1 (by norm_num)
    have w0 := (hsc c0).1 (hok c0 s0)
    have w1 := (hsc c1).1 (hok c1 s1)
    rw [m0] at w0
    rw [m1] at w1
    have wi := (hsc i).1 (hok i le_rfl)
    rw [hm] at wi
    exact mergeStep _ _ _ 0 ((hsc i).2 c0 n0 s0) ((hsc i).2 c1 n1 s1) (Nat.zero_le _)
      (Nat.zero_le _) w0 w1 wi
  | succ n ih =>
    intro i hm hD hok
    have hch : ∀ r, r < 2 → ∃ c : Fin (3 * 2 ^ d - 3), c.val % 3 = r ∧ c ≠ i ∧
        xs d c.val ⊆ xs d i.val ∧ n + 1 ≤ (g c).1 := by
      intro r hr
      obtain ⟨c, -, mc, dc, nc, sc⟩ := children d i hm r hr
      obtain ⟨q, mq, dq, nq, sq⟩ := mergeBelow d c (by omega) (by omega)
      have := ih q mq (by omega) (fun j hj => hok j (hj.trans (sq.trans sc)))
      exact ⟨c, mc, nc, sc, this.trans (bef_level ((hsc c).2 q nq sq))⟩
    obtain ⟨c0, m0, n0, s0, l0⟩ := hch 0 (by norm_num)
    obtain ⟨c1, m1, n1, s1, l1⟩ := hch 1 (by norm_num)
    have w0 := (hsc c0).1 (hok c0 s0)
    have w1 := (hsc c1).1 (hok c1 s1)
    rw [m0] at w0
    rw [m1] at w1
    have wi := (hsc i).1 (hok i le_rfl)
    rw [hm] at wi
    exact mergeStep _ _ _ (n + 1) ((hsc i).2 c0 n0 s0) ((hsc i).2 c1 n1 s1) l0 l1 w0 w1 wi

lemma childLB (d : ℕ) (ok : Fin (3 * 2 ^ d - 3) → Prop) (g : Fin (3 * 2 ^ d - 3) → ℕ × Finset (Fin 2))
    (hsc : SC d ok g) (n : ℕ) (c : Fin (3 * 2 ^ d - 3)) (hc : c.val % 3 ≠ 2) (hD : DD c.val + n = d)
    (hok : ∀ j : Fin (3 * 2 ^ d - 3), xs d j.val ⊆ xs d c.val → ok j) : n ≤ (g c).1 := by
  rcases n with _ | n
  · exact Nat.zero_le _
  · obtain ⟨q, mq, dq, nq, sq⟩ := mergeBelow d c hc (by omega)
    have := lowS d ok g hsc n q mq (by omega) (fun j hj => hok j (hj.trans sq))
    exact this.trans (bef_level ((hsc c).2 q nq sq))

lemma lowW (d : ℕ) (e : Fin (3 * 2 ^ d - 3)) (g : Fin (3 * 2 ^ d - 3) → ℕ × Finset (Fin 2))
    (hsc : SC d (fun j => j ≠ e) g) (n : ℕ) (i : Fin (3 * 2 ^ d - 3)) (hm : i.val % 3 = 2)
    (hD : DD i.val + n + 1 = d) : n ≤ (g i).1 := by
  by_cases hint : ∀ j : Fin (3 * 2 ^ d - 3), xs d j.val ⊆ xs d i.val → j ≠ e
  · exact (lowS d _ g hsc n i hm hD hint).trans' (Nat.le_succ n)
  push Not at hint
  obtain ⟨j, hj, rfl⟩ := hint
  -- now j = e is below i
  obtain ⟨c0, v0, m0, d0, n0, s0⟩ := children d i hm 0 (by norm_num)
  obtain ⟨c1, v1, m1, d1, n1, s1⟩ := children d i hm 1 (by norm_num)
  have key2 : ∃ c : Fin (3 * 2 ^ d - 3), c.val % 3 ≠ 2 ∧ DD c.val = DD i.val + 1 ∧ c ≠ i ∧
      xs d c.val ⊆ xs d i.val ∧ ¬ xs d j.val ⊆ xs d c.val := by
    by_cases hji : j = i
    · subst hji
      refine ⟨c0, by omega, d0, n0, s0, fun h => n0 (xs_inj d j c0 (le_antisymm s0 h))⟩
    · have hR := (sub_iff d i.val j.val i.isLt j.isLt).mp hj
      have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
      rcases S1 d i.val j.val i.isLt j.isLt hR hne with hlt | ⟨-, -, hc, -⟩
      · by_cases h0 : xs d j.val ⊆ xs d c0.val
        · refine ⟨c1, by omega, d1, n1, s1, fun h1 => ?_⟩
          rw [sub_iff d _ _ c0.isLt j.isLt, v0] at h0
          rw [sub_iff d _ _ c1.isLt j.isLt, v1] at h1
          exact S5 d i.val j.val i.isLt hm h0 h1
        · exact ⟨c0, by omega, d0, n0, s0, h0⟩
      · exact absurd hm hc
  obtain ⟨c, hc, dc, nc, sc, hnot⟩ := key2
  have := childLB d _ g hsc n c hc (by omega) (fun k hk hke => hnot (hke ▸ hk))
  exact this.trans (bef_level ((hsc i).2 c nc sc))


def hI (d : ℕ) (i : Fin (3 * 2 ^ d - 3)) : ℕ × Finset (Fin 2) :=
  (d - DD i.val, Finset.univ.filter (fun c : Fin 2 => c.val = i.val % 3))

lemma okW_hI (d : ℕ) (i : Fin (3 * 2 ^ d - 3)) : okW (i.val % 3) (hI d i).2 := by
  unfold okW hI
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp [h]
  · simp [h]
  · simp [h]

lemma hI_W_merge (d : ℕ) (i : Fin (3 * 2 ^ d - 3)) (h : i.val % 3 = 2) : (hI d i).2 = ∅ := by
  unfold hI
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  omega

lemma DD_le (d : ℕ) (i : Fin (3 * 2 ^ d - 3)) : DD i.val ≤ d := (itemF d i.val i.isLt).2.2.1

lemma DD_merge_lt (d : ℕ) (i : Fin (3 * 2 ^ d - 3)) (h : i.val % 3 = 2) : DD i.val < d := by
  obtain ⟨-, t, -, -, -, mi, -⟩ := itemF d i.val i.isLt
  have := (mi h).1; omega

lemma DD_child_pos (d : ℕ) (i : Fin (3 * 2 ^ d - 3)) (h : i.val % 3 ≠ 2) : 1 ≤ DD i.val := by
  obtain ⟨t, -, -, -, -, -, ci, -⟩ := itemF d i.val i.isLt
  have := (ci h).1; omega

lemma S1' (d : ℕ) (i j : Fin (3 * 2 ^ d - 3)) (hne : j ≠ i) (hs : xs d j.val ⊆ xs d i.val) :
    DD i.val < DD j.val ∨ (DD i.val = DD j.val ∧ j.val % 3 = 2 ∧ i.val % 3 ≠ 2 ∧ PP j.val = PP i.val) :=
  S1 d i.val j.val i.isLt j.isLt ((sub_iff d _ _ i.isLt j.isLt).mp hs) (fun h => hne (Fin.ext h))

lemma hI_ord (d : ℕ) (i j : Fin (3 * 2 ^ d - 3)) (hne : j ≠ i) (hs : xs d j.val ⊆ xs d i.val) :
    bef (hI d j) (hI d i) := by
  have hj := DD_le d j
  rcases S1' d i j hne hs with hlt | ⟨heq, hm, -⟩
  · exact bef_lt (by unfold hI; simp only; omega)
  · apply bef_le (by unfold hI; simp only; omega)
    rw [hI_W_merge d j hm]
    exact Finset.empty_subset _

lemma SC_hI (d : ℕ) (ok : Fin (3 * 2 ^ d - 3) → Prop) : SC d ok (hI d) :=
  fun i => ⟨fun _ => okW_hI d i, fun j hne hs => hI_ord d i j hne hs⟩

def cOf (d : ℕ) (i : Fin (3 * 2 ^ d - 3)) (c : Fin 2) : Fin (3 * 2 ^ d - 3) :=
  ⟨3 * (i.val / 3) + c.val, by have := i.isLt; have := c.isLt; omega⟩

def hE (d : ℕ) (e i : Fin (3 * 2 ^ d - 3)) : ℕ × Finset (Fin 2) :=
  if xs d e.val ⊆ xs d i.val then
    (if i.val % 3 = 2 then
      (d - DD i.val - 1, Finset.univ.filter (fun c => ¬ xs d e.val ⊆ xs d (cOf d i c).val))
     else if i = e then (d - DD i.val, ∅) else (d - DD i.val - 1, Finset.univ))
  else hI d i

lemma hE_le (d : ℕ) (e i : Fin (3 * 2 ^ d - 3)) : (hE d e i).1 ≤ d - DD i.val := by
  unfold hE hI
  split_ifs <;> simp only <;> omega

lemma hE_le_pred (d : ℕ) (hd : 1 ≤ d) (e i : Fin (3 * 2 ^ d - 3)) : (hE d e i).1 ≤ d - 1 := by
  unfold hE
  by_cases hl : xs d e.val ⊆ xs d i.val
  · rw [ite_cond_eq_true _ _ (eq_true hl)]
    split_ifs with h1 h2
    · simp only; omega
    · have := DD_child_pos d i h1; simp only; omega
    · simp only; omega
  · rw [ite_cond_eq_false _ _ (eq_false hl)]
    unfold hI
    simp only
    by_contra hc
    have h0 : DD i.val = 0 := by omega
    apply hl
    rw [sub_iff d _ _ i.isLt e.isLt]
    obtain ⟨te, -⟩ := itemF d e.val e.isLt
    obtain ⟨-, -, -, pi, -, mi, ci, -⟩ := itemF d i.val i.isLt
    rw [h0] at pi
    unfold Rl
    rw [h0]
    have hm : i.val % 3 = 2 := by
      by_contra hc'
      have := DD_child_pos d i hc'; omega
    have := (mi hm).1
    refine ⟨⟨by omega, by simp [Nat.mod_one]; omega⟩, Or.inl (by omega)⟩


lemma hE_nl (d : ℕ) (e i : Fin (3 * 2 ^ d - 3)) (h : ¬ xs d e.val ⊆ xs d i.val) :
    hE d e i = hI d i := by unfold hE; simp [h]

lemma hE_lm (d : ℕ) (e i : Fin (3 * 2 ^ d - 3)) (h : xs d e.val ⊆ xs d i.val) (hm : i.val % 3 = 2) :
    hE d e i = (d - DD i.val - 1, Finset.univ.filter (fun c => ¬ xs d e.val ⊆ xs d (cOf d i c).val)) := by
  unfold hE; simp [h, hm]

lemma hE_le_e (d : ℕ) (e : Fin (3 * 2 ^ d - 3)) (hm : e.val % 3 ≠ 2) :
    hE d e e = (d - DD e.val, ∅) := by
  unfold hE; simp [hm]

lemma hE_lc (d : ℕ) (e i : Fin (3 * 2 ^ d - 3)) (h : xs d e.val ⊆ xs d i.val) (hm : i.val % 3 ≠ 2)
    (hne : i ≠ e) : hE d e i = (d - DD i.val - 1, Finset.univ) := by
  unfold hE; simp [h, hm, hne]

lemma low_merge_child (d : ℕ) (e i : Fin (3 * 2 ^ d - 3)) (h : xs d e.val ⊆ xs d i.val)
    (hm : i.val % 3 = 2) (hne : e ≠ i) : ∃ c : Fin 2, xs d e.val ⊆ xs d (cOf d i c).val := by
  rcases S1' d i e hne h with hlt | ⟨-, -, hc, -⟩
  · have hR := (sub_iff d _ _ i.isLt e.isLt).mp h
    have := S4 d i.val e.val i.isLt e.isLt hm hR hlt
    refine ⟨⟨bit (PP e.val) (DD i.val), bit_lt _ _⟩, ?_⟩
    rw [sub_iff d _ _ (cOf d i _).isLt e.isLt]
    exact this
  · exact absurd hm hc

lemma SC_hE (d : ℕ) (e : Fin (3 * 2 ^ d - 3)) : SC d (fun j => j ≠ e) (hE d e) := by
  intro i
  constructor
  · intro hie
    by_cases hl : xs d e.val ⊆ xs d i.val
    · by_cases hm : i.val % 3 = 2
      · rw [hE_lm d e i hl hm]
        obtain ⟨c, hc⟩ := low_merge_child d e i hl hm (fun h => hie h.symm)
        refine ⟨fun h => by omega, fun h => by omega, fun _ ⟨h0, h1⟩ => ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
        fin_cases c
        · exact h0 hc
        · exact h1 hc
      · rw [hE_lc d e i hl hm hie]
        exact ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _, fun h => absurd h hm⟩
    · rw [hE_nl d e i hl]
      exact okW_hI d i
  · intro j hne hs
    have hjd := DD_le d j
    by_cases hl : xs d e.val ⊆ xs d i.val
    · by_cases hm : i.val % 3 = 2
      · rw [hE_lm d e i hl hm]
        have hlt : DD i.val < DD j.val := by
          rcases S1' d i j hne hs with h | ⟨-, -, h, -⟩
          · exact h
          · exact absurd hm h
        by_cases hlj : xs d e.val ⊆ xs d j.val
        · by_cases hmj : j.val % 3 = 2
          · rw [hE_lm d e j hlj hmj]
            have := DD_merge_lt d j hmj
            exact bef_lt (by simp only; omega)
          · by_cases hje : j = e
            · subst hje
              rw [hE_le_e d j hmj]
              exact bef_le (by simp only; omega) (Finset.empty_subset _)
            · rw [hE_lc d e j hlj hmj hje]
              have hjlt : DD j.val < d := by
                rcases S1' d j e (fun h => hje h.symm) hlj with h | ⟨h1, h2, -⟩
                · have := DD_le d e; omega
                · have := DD_merge_lt d e h2; omega
              exact bef_lt (by simp only; omega)
        · rw [hE_nl d e j hlj]
          by_cases hD : DD j.val = DD i.val + 1
          · apply bef_le (by unfold hI; simp only; omega)
            by_cases hmj : j.val % 3 = 2
            · rw [hI_W_merge d j hmj]; exact Finset.empty_subset _
            · have hR := (sub_iff d _ _ i.isLt j.isLt).mp hs
              have hjeq := S6 d i.val j.val i.isLt j.isLt hm hmj hD hR
              intro c hc
              unfold hI at hc
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
              have : cOf d i c = j := by
                apply Fin.ext
                unfold cOf
                simp only
                omega
              rw [this]
              exact hlj
          · exact bef_lt (by unfold hI; simp only; omega)
      · by_cases hie : i = e
        · subst hie
          rw [hE_le_e d i hm]
          have hlj : ¬ xs d i.val ⊆ xs d j.val := fun h => hne (xs_inj d i j (le_antisymm hs h))
          rw [hE_nl d i j hlj]
          rcases S1' d i j hne hs with h | ⟨h1, h2, -⟩
          · exact bef_lt (by unfold hI; simp only; omega)
          · apply bef_le (by unfold hI; simp only; omega)
            rw [hI_W_merge d j h2]
        · rw [hE_lc d e i hl hm hie]
          rcases S1' d i j hne hs with h | ⟨h1, h2, -, h4⟩
          · exact bef_le ((hE_le d e j).trans (by omega)) (Finset.subset_univ _)
          · have hlj : xs d e.val ⊆ xs d j.val := by
              rcases S1' d i e (fun h => hie h.symm) hl with g1 | ⟨g1, g2, -, g4⟩
              · have hR := (sub_iff d _ _ i.isLt e.isLt).mp hl
                rw [sub_iff d _ _ j.isLt e.isLt]
                obtain ⟨⟨r1, r2⟩, -⟩ := hR
                obtain ⟨-, -, -, -, te, -⟩ := itemF d e.val e.isLt
                obtain ⟨-, -, -, -, -, mj, -⟩ := itemF d j.val j.isLt
                have := (mj h2).1
                refine ⟨⟨by omega, ?_⟩, Or.inl (by omega)⟩
                rw [← h1, r2, h4]
              · have : e = j := by
                  obtain ⟨-, -, -, -, -, mj, -⟩ := itemF d j.val j.isLt
                  obtain ⟨-, -, -, -, -, me, -⟩ := itemF d e.val e.isLt
                  have := (mj h2).1; have := (me g2).1
                  exact Fin.ext (key d e.val j.val e.isLt j.isLt (by omega) (by rw [g4, h4]) (by omega))
                rw [this]
            rw [hE_lm d e j hlj h2]
            exact bef_le (by simp only; omega) (Finset.subset_univ _)
    · have hlj : ¬ xs d e.val ⊆ xs d j.val := fun h => hl (h.trans hs)
      rw [hE_nl d e i hl, hE_nl d e j hlj]
      exact hI_ord d i j hne hs


open Classical in
noncomputable def AS (d : ℕ) (S : Finset (Fin (3 * 2 ^ d - 3))) (i : Fin (3 * 2 ^ d - 3)) :
    Finset (Finset (Fin 2)) :=
  if i ∈ S then Finset.univ.filter (fun w => okW (i.val % 3) w) else Finset.univ

lemma memAS (d : ℕ) (S : Finset (Fin (3 * 2 ^ d - 3))) (i : Fin (3 * 2 ^ d - 3)) (w : Finset (Fin 2)) :
    w ∈ AS d S i ↔ (i ∈ S → okW (i.val % 3) w) := by
  unfold AS
  by_cases h : i ∈ S
  · simp [h]
  · simp [h]

lemma AS_ne (d : ℕ) (S : Finset (Fin (3 * 2 ^ d - 3))) (i : Fin (3 * 2 ^ d - 3)) :
    (AS d S i).Nonempty := by
  have hr : i.val % 3 < 3 := Nat.mod_lt _ (by norm_num)
  by_cases h2 : i.val % 3 = 2
  · refine ⟨∅, (memAS d S i ∅).mpr (fun _ => ⟨fun h => by omega, fun h => by omega, fun _ h => ?_⟩)⟩
    simp at h
  · refine ⟨Finset.univ, (memAS d S i _).mpr (fun _ => ⟨fun _ => Finset.mem_univ _,
      fun _ => Finset.mem_univ _, fun h => absurd h h2⟩)⟩

lemma AS_cl {inst : DecidableEq (Fin 2)} (d : ℕ) (S : Finset (Fin (3 * 2 ^ d - 3))) (i : Fin (3 * 2 ^ d - 3))
    (a b : Finset (Fin 2))
    (ha : a ∈ AS d S i) (hb : b ∈ AS d S i) : a ∩ b ∈ AS d S i := by
  rw [memAS] at ha hb ⊢
  intro hS
  obtain ⟨a1, a2, a3⟩ := ha hS
  obtain ⟨b1, b2, b3⟩ := hb hS
  refine ⟨fun h => Finset.mem_inter.mpr ⟨a1 h, b1 h⟩, fun h => Finset.mem_inter.mpr ⟨a2 h, b2 h⟩,
    fun h ⟨h0, h1⟩ => a3 h ⟨(Finset.mem_inter.mp h0).1, (Finset.mem_inter.mp h1).1⟩⟩

lemma okW_iff (k : ℕ) (hk : k < 3) (w : Finset (Fin 2)) :
    okW k w ↔ (if k = 0 then (0 : Fin 2) ∈ w else if k = 1 then (1 : Fin 2) ∈ w
      else ¬ ((0 : Fin 2) ∈ w ∧ (1 : Fin 2) ∈ w)) := by
  unfold okW
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with h | h | h <;> subst h <;> simp

lemma levels_univ (d : ℕ) (hd : 1 ≤ d) (g : Fin (3 * 2 ^ d - 3) → ℕ × Finset (Fin 2))
    (hg : SC d (fun j => j ∈ Finset.univ) g)
    (hmin : ∀ h, SC d (fun j => j ∈ Finset.univ) h → ∀ i, bef (g i) (h i)) (b : ℕ) :
    (∀ i, (g i).1 < 2 ^ b) ↔ d < 2 ^ b := by
  obtain ⟨r1, r2, -, -⟩ := root d hd
  constructor
  · intro h
    have := lowS d _ g hg (d - 1) ⟨2, r1⟩ (by norm_num) (by simp only; omega)
      (fun j _ => Finset.mem_univ j)
    have := h ⟨2, r1⟩
    omega
  · intro h i
    have := bef_level (hmin (hI d) (SC_hI d _) i)
    unfold hI at this
    simp only at this
    omega

lemma levels_erase (d : ℕ) {inst : DecidableEq (Fin (3 * 2 ^ d - 3))} (hd : 1 ≤ d) (e : Fin (3 * 2 ^ d - 3))
    (g : Fin (3 * 2 ^ d - 3) → ℕ × Finset (Fin 2))
    (hg : SC d (fun j => j ∈ @Finset.erase _ inst Finset.univ e) g)
    (hmin : ∀ h, SC d (fun j => j ∈ @Finset.erase _ inst Finset.univ e) h → ∀ i, bef (g i) (h i)) (b : ℕ) :
    (∀ i, (g i).1 < 2 ^ b) ↔ d - 1 < 2 ^ b := by
  have hmem : ∀ j, (j ∈ Finset.univ.erase e) = (j ≠ e) := by
    intro j; simp
  have hconv : ∀ h, SC d (fun j => j ∈ Finset.univ.erase e) h ↔ SC d (fun j => j ≠ e) h := by
    intro h; simp only [hmem]
  obtain ⟨r1, r2, -, -⟩ := root d hd
  constructor
  · intro h
    have := lowW d e g ((hconv g).mp hg) (d - 1) ⟨2, r1⟩ (by norm_num) (by simp only; omega)
    have := h ⟨2, r1⟩
    omega
  · intro h i
    have := bef_level (hmin (hE d e) ((hconv _).mpr (SC_hE d e)) i)
    have := hE_le_pred d hd e i
    omega

end PEqualNP.Outside.L_lib_1307

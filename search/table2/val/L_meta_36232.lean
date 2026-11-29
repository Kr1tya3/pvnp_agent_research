import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_36232

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

abbrev W := BitVec 256

def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 128 := ((x >>> 128) ^^^ x).setWidth 128
def cuts (ws : List W) : BitVec 128 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 128) ++ (0 : BitVec 128)
def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 128) (w : W) : Prop :=
  w.getLsbD (128+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 128) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 128+i.val < 256 := by omega
  have hi' : i.val < 256 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 128) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have bx (p q : Bool) : Bool.xor p q = true ↔ p ≠ q := by cases p <;> cases q <;> decide
    simp [sep, i.isLt, differs, Nat.add_comm, bx]

theorem cuts_full {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by rcases hg with rfl | rfl <;> unfold differs <;> decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 128)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  tauto

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {goal : W} {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

def insertW (x : W) : List W → List W
  | [] => [x]
  | y :: ys => if x.toNat ≤ y.toNat then x :: y :: ys else y :: insertW x ys

def canon : List W → List W
  | [] => []
  | x :: xs => insertW x (canon xs)

theorem insertW_perm (x : W) : ∀ l : List W, (insertW x l).Perm (x :: l)
  | [] => List.Perm.refl _
  | y :: ys => by
    unfold insertW
    split
    · exact List.Perm.refl _
    · exact ((insertW_perm x ys).cons y).trans (List.Perm.swap _ _ _)

theorem canon_perm : ∀ l : List W, (canon l).Perm l
  | [] => List.Perm.refl _
  | x :: xs => (insertW_perm x (canon xs)).trans ((canon_perm xs).cons x)

def dispatch (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (ops a b).any fun w =>
    let v := sep w ||| base
    ((v == -1) && next extra (w :: r)) ||
    ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                       ((v ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
    ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r))

def optimized : ℕ → ℕ → List W → Bool
  | 0, _, ws => (ws == [goal] || ws == [~~~goal])
  | k + 1, extra, ws => (ws == [goal] || ws == [~~~goal]) ||
    (pairs ws).any (fun (a, b, r) => dispatch extra (fun e l => optimized k e (canon l)) a b r)

theorem dispatch_complete {k extra : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → List W → Bool)
    (hz : z ∈ basicOps a b) (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) (z :: kept) = true) :
    dispatch extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

theorem optimized_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (ws : List W) (extra : ℕ) (hn : ws.Nodup)
    (room : extra + ws.length = n + 1) (h : live basicOps g n ws.toFinset) :
    optimized n extra ws = true := by
  induction n generalizing ws extra with
  | zero => rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn h]
  | succ k ih =>
    rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn done]
    · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      have go {a b : W} (perm : ws.Perm (a :: b :: r))
          (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
          dispatch extra (fun e l => optimized k e (canon l)) a b r = true := by
        obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
        have hznew : z ∉ kept := by
          intro hu
          apply hout
          rw [hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
        have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have hl : live basicOps g k (z :: kept).toFinset := by
          simpa [hfin] using tail
        have hc := live_card hl
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
        have len := perm.length_eq
        simp only [List.length_cons] at len
        have hcn : (canon (z :: kept)).Perm (z :: kept) := canon_perm _
        apply dispatch_complete (k := k) (extra := extra) (fun e l => optimized k e (canon l)) hop hk (by omega) (by omega) (cuts_full hg hl)
        refine ih _ _ (hcn.nodup_iff.mpr hnd) ?_ (by rw [List.toFinset_eq_of_perm _ _ hcn]; exact hl)
        rw [hcn.length_eq]; simp; omega
      simp only [optimized, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def search (n : ℕ) (inputs : List W) : Bool :=
  inputs.sublists.any fun ws =>
    decide (ws.length ≤ n+1) && (cuts ws == -1) && optimized n (n+1-ws.length) (canon ws)

theorem search_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (inputs : List W)
    (hn : inputs.Nodup) (h : build basicOps g n inputs.toFinset) : search n inputs = true := by
  classical
  obtain ⟨s,hs,hl⟩ := compress h
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd : ws.Nodup := hn.filter _
  have hl' : live basicOps g n ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl'
  rw [List.toFinset_card_of_nodup hnd] at sz
  have hcn : (canon ws).Perm ws := canon_perm ws
  have hopt : optimized n (n+1-ws.length) (canon ws) = true :=
    optimized_complete hg n (canon ws) _ (hcn.nodup_iff.mpr hnd) (by rw [hcn.length_eq]; omega) (by rw [List.toFinset_eq_of_perm _ _ hcn]; exact hl')
  exact List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr (List.filter_sublist ..),
    by simp [sz, cuts_full hg hl', hopt]⟩

def kidsOf (extra : ℕ) (a b : W) (r : List W) (w : W) : List (ℕ × List W) :=
  let v := sep w ||| cuts r
  (if v == -1 then [(extra, canon (w :: r))] else []) ++
  (if extra != 0 && (v ||| sep a == -1) then [(extra - 1, canon (w :: a :: r))] else []) ++
  (if extra != 0 && (v ||| sep b == -1) then [(extra - 1, canon (w :: b :: r))] else []) ++
  (if extra ≥ 2 && (v ||| sep a ||| sep b == -1) then [(extra - 2, canon (w :: a :: b :: r))] else [])

def children (c : ℕ × List W) : List (ℕ × List W) :=
  (pairs c.2).flatMap fun p => (ops p.1 p.2.1).flatMap fun w => kidsOf c.1 p.1 p.2.1 p.2.2 w

def goalFree (ws : List W) : Bool := !(ws == [goal] || ws == [~~~goal])

theorem dispatch_false {extra k : ℕ} {a b : W} {r : List W}
    (h : ∀ w ∈ ops a b, ∀ c ∈ kidsOf extra a b r w, optimized k c.1 c.2 = false) :
    dispatch extra (fun e l => optimized k e (canon l)) a b r = false := by
  unfold dispatch
  rw [List.any_eq_false]
  intro w hw hcon
  have h1 := h w hw
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne] at hcon
  rcases hcon with (⟨hv, hn⟩ | ⟨hx, (⟨hv, hn⟩ | ⟨hv, hn⟩)⟩) | ⟨⟨hx, hv⟩, hn⟩
  · have := h1 (extra, canon (w :: r)) (by simp [kidsOf, hv])
    simp_all
  · have := h1 (extra - 1, canon (w :: a :: r)) (by simp [kidsOf, hv, hx])
    simp_all
  · have := h1 (extra - 1, canon (w :: b :: r)) (by simp [kidsOf, hv, hx])
    simp_all
  · have := h1 (extra - 2, canon (w :: a :: b :: r)) (by simp [kidsOf, hv, hx])
    simp_all

theorem opt_false {k e : ℕ} {ws : List W} (hg : goalFree ws = true)
    (h : ∀ c ∈ children (e, ws), optimized k c.1 c.2 = false) :
    optimized (k + 1) e ws = false := by
  unfold optimized
  rw [Bool.or_eq_false_iff]
  refine ⟨by simpa [goalFree] using hg, ?_⟩
  rw [List.any_eq_false]
  rintro ⟨a, b, r⟩ hx hcon
  have key := dispatch_false (extra := e) (k := k) (a := a) (b := b) (r := r)
    (fun w hw c hc => h c (List.mem_flatMap.mpr ⟨(a, b, r), hx, List.mem_flatMap.mpr ⟨w, hw, hc⟩⟩))
  simp_all

def FalseAt (k : ℕ) (L : List (ℕ × List W)) : Prop := ∀ c ∈ L, optimized k c.1 c.2 = false

theorem falseAt_expand {k : ℕ} {L : List (ℕ × List W)}
    (hg : ∀ c ∈ L, goalFree c.2 = true) (h : FalseAt k (L.flatMap children)) : FalseAt (k + 1) L := by
  intro c hc
  exact opt_false (hg c hc) (fun c' hc' => h c' (List.mem_flatMap.mpr ⟨c, hc, hc'⟩))

def expandN : ℕ → List (ℕ × List W) → List (ℕ × List W)
  | 0, L => L
  | d + 1, L => expandN d (L.flatMap children)

def allGoalFree : ℕ → List (ℕ × List W) → Bool
  | 0, _ => true
  | d + 1, L => L.all (fun c => goalFree c.2) && allGoalFree d (L.flatMap children)

theorem falseAt_expandN : ∀ (d : ℕ) {j : ℕ} {L : List (ℕ × List W)},
    allGoalFree d L = true → FalseAt j (expandN d L) → FalseAt (j + d) L
  | 0, _, _, _, h => h
  | d + 1, j, L, hg, h => by
    simp only [allGoalFree, Bool.and_eq_true, List.all_eq_true] at hg
    exact falseAt_expand hg.1 (falseAt_expandN d hg.2 h)

def level0 (n : ℕ) (inputs : List W) : List (ℕ × List W) :=
  (inputs.sublists.filter (fun ws => decide (ws.length ≤ n + 1) && (cuts ws == -1))).map
    (fun ws => (n + 1 - ws.length, canon ws))

theorem search_of_false {n : ℕ} {inputs : List W} (h : FalseAt n (level0 n inputs)) :
    search n inputs = false := by
  unfold search
  rw [List.any_eq_false]
  intro ws hws hcon
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcon
  obtain ⟨⟨hl, hc⟩, ho⟩ := hcon
  have hmem : (n + 1 - ws.length, canon ws) ∈ level0 n inputs := by
    simp only [level0, List.mem_map, List.mem_filter]
    exact ⟨ws, ⟨hws, by simp [hl, hc]⟩, rfl⟩
  have := h _ hmem
  simp_all

theorem search_false_of_chunks {n d j : ℕ} {inputs : List W} (hj : j + d = n)
    (hg : allGoalFree d (level0 n inputs) = true)
    (hl : FalseAt j (expandN d (level0 n inputs))) : search n inputs = false := by
  subst hj
  exact search_of_false (falseAt_expandN d hg hl)

def chunkOK (j : ℕ) (L : List (ℕ × List W)) : Bool := L.all fun c => !optimized j c.1 c.2

theorem falseAt_of_chunkOK {j : ℕ} {L : List (ℕ × List W)} (h : chunkOK j L = true) : FalseAt j L := by
  intro c hc
  have := List.all_eq_true.mp h c hc
  simpa using this

def hashW (acc : ℕ) (w : W) : ℕ := (acc * 31 + w.toNat) % 1000003

def hashS (nb : ℕ) (c : ℕ × List W) : ℕ := (c.2.foldl hashW c.1) % nb

def inB (bk : List (List (ℕ × List W))) (c : ℕ × List W) : Bool :=
  (bk.getD (hashS bk.length c) []).any fun x => decide (x = c)

theorem inB_mem {bk : List (List (ℕ × List W))} {c : ℕ × List W} (h : inB bk c = true) :
    c ∈ bk.flatten := by
  unfold inB at h
  rw [List.any_eq_true] at h
  obtain ⟨x, hx, hxc⟩ := h
  have hxc' : x = c := of_decide_eq_true hxc
  subst hxc'
  rw [List.mem_flatten]
  by_cases hi : hashS bk.length x < bk.length
  · exact ⟨bk.getD (hashS bk.length x) [], by simp [List.getD_eq_getElem?_getD, hi], hx⟩
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hi)] at hx

def windowsF (j : ℕ) (L : List (List (ℕ × List W))) (a : ℕ) : List ℕ → Bool
  | [] => (L.drop a).isEmpty
  | s :: rest => chunkOK j ((L.drop a).take s).flatten && windowsF j L (a + s) rest

theorem falseAt_of_windowsF {j : ℕ} {L : List (List (ℕ × List W))} :
    ∀ (sizes : List ℕ) (a : ℕ), windowsF j L a sizes = true → FalseAt j (L.drop a).flatten
  | [], a, h => by
    intro c hc
    simp only [windowsF, List.isEmpty_iff] at h
    rw [h] at hc
    simp at hc
  | s :: rest, a, h => by
    simp only [windowsF, Bool.and_eq_true] at h
    have h1 := falseAt_of_chunkOK h.1
    have h2 := falseAt_of_windowsF rest (a + s) h.2
    intro c hc
    have split : L.drop a = (L.drop a).take s ++ L.drop (a + s) := by
      rw [← List.drop_drop, List.take_append_drop]
    rw [split, List.flatten_append] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact h1 c hc
    · exact h2 c hc

theorem windowsF_cons {j : ℕ} {L : List (List (ℕ × List W))} {a s : ℕ} {rest : List ℕ}
    (h1 : chunkOK j ((L.drop a).take s).flatten = true)
    (h2 : windowsF j L (a + s) rest = true) : windowsF j L a (s :: rest) = true := by
  simp [windowsF, h1, h2]

theorem windowsF_nil {j : ℕ} {L : List (List (ℕ × List W))} {a : ℕ} (h : (L.drop a).isEmpty = true) :
    windowsF j L a [] = true := h

theorem dispatch_mono {extra : ℕ} {n1 n2 : ℕ → List W → Bool} (a b : W) (r : List W)
    (h : ∀ e l, n2 e l = true → n1 e l = true) :
    dispatch extra n2 a b r = true → dispatch extra n1 a b r = true := by
  unfold dispatch
  simp only [List.any_eq_true]
  rintro ⟨w, hw, hx⟩
  refine ⟨w, hw, ?_⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hx ⊢
  rcases hx with (⟨hv, hn⟩ | ⟨hx1, (⟨hv, hn⟩ | ⟨hv, hn⟩)⟩) | ⟨⟨hx1, hv⟩, hn⟩
  · exact Or.inl (Or.inl ⟨hv, h _ _ hn⟩)
  · exact Or.inl (Or.inr ⟨hx1, Or.inl ⟨hv, h _ _ hn⟩⟩)
  · exact Or.inl (Or.inr ⟨hx1, Or.inr ⟨hv, h _ _ hn⟩⟩)
  · exact Or.inr ⟨⟨hx1, hv⟩, h _ _ hn⟩

def optB (S : ℕ × List W → Bool) : ℕ → ℕ → List W → Bool
  | 0, e, ws => S (e, ws)
  | k + 1, e, ws => (ws == [goal] || ws == [~~~goal]) ||
    (pairs ws).any (fun (a, b, r) => dispatch e (fun e' l => optB S k e' (canon l)) a b r)

theorem optB_sound (S : ℕ × List W → Bool) (J : ℕ)
    (hS : ∀ c, S c = false → optimized J c.1 c.2 = false) :
    ∀ (k e : ℕ) (ws : List W), optB S k e ws = false → optimized (J + k) e ws = false
  | 0, e, ws, h => hS (e, ws) h
  | k + 1, e, ws, h => by
    have ih := optB_sound S J hS k
    unfold optB at h
    rw [Bool.or_eq_false_iff] at h
    show optimized ((J + k) + 1) e ws = false
    unfold optimized
    rw [Bool.or_eq_false_iff]
    refine ⟨h.1, ?_⟩
    have h2 := h.2
    rw [List.any_eq_false] at h2 ⊢
    rintro ⟨a, b, r⟩ hp hcon
    apply h2 (a, b, r) hp
    refine dispatch_mono a b r ?_ hcon
    intro e' l hl
    by_contra hne
    have hf : optB S k e' (canon l) = false := by simpa using hne
    have := ih e' (canon l) hf
    simp_all

def chunkB (S : ℕ × List W → Bool) (d : ℕ) (L : List (ℕ × List W)) : Bool :=
  L.all fun c => !optB S d c.1 c.2

def windowsG (f : List (ℕ × List W) → Bool) (L : List (ℕ × List W)) (a : ℕ) : List ℕ → Bool
  | [] => (L.drop a).isEmpty
  | s :: rest => f ((L.drop a).take s) && windowsG f L (a + s) rest

theorem windowsG_sound {f : List (ℕ × List W) → Bool} {P : ℕ × List W → Prop}
    (hf : ∀ X, f X = true → ∀ c ∈ X, P c) {L : List (ℕ × List W)} :
    ∀ (sizes : List ℕ) (a : ℕ), windowsG f L a sizes = true → ∀ c ∈ L.drop a, P c
  | [], a, h => by
    intro c hc
    simp only [windowsG, List.isEmpty_iff] at h
    rw [h] at hc
    simp at hc
  | s :: rest, a, h => by
    simp only [windowsG, Bool.and_eq_true] at h
    have h1 := hf _ h.1
    have h2 := windowsG_sound hf rest (a + s) h.2
    intro c hc
    have split : L.drop a = (L.drop a).take s ++ L.drop (a + s) := by
      rw [← List.drop_drop, List.take_append_drop]
    rw [split] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact h1 c hc
    · exact h2 c hc

theorem windowsG_cons {f : List (ℕ × List W) → Bool} {L : List (ℕ × List W)} {a s : ℕ} {rest : List ℕ}
    (h1 : f ((L.drop a).take s) = true) (h2 : windowsG f L (a + s) rest = true) :
    windowsG f L a (s :: rest) = true := by
  simp [windowsG, h1, h2]

theorem windowsG_nil {f : List (ℕ × List W) → Bool} {L : List (ℕ × List W)} {a : ℕ}
    (h : (L.drop a).isEmpty = true) : windowsG f L a [] = true := h

theorem search_false_B {n dp J d : ℕ} {inputs : List W} {bk : List (List (ℕ × List W))} {sa sb : List ℕ}
    (hj : J + d + dp = n)
    (hg : allGoalFree dp (level0 n inputs) = true)
    (hB : windowsF J bk 0 sb = true)
    (hA : windowsG (chunkB (fun c => !inB bk c) d) (expandN dp (level0 n inputs)) 0 sa = true) :
    search n inputs = false := by
  have hBF : FalseAt J bk.flatten := by
    have := falseAt_of_windowsF sb 0 hB
    simpa using this
  have hS : ∀ c, (fun c => !inB bk c) c = false → optimized J c.1 c.2 = false := by
    intro c hc
    have hin : inB bk c = true := by simpa using hc
    exact hBF c (inB_mem hin)
  have hP : ∀ c ∈ (expandN dp (level0 n inputs)).drop 0, optB (fun c => !inB bk c) d c.1 c.2 = false := by
    refine windowsG_sound (P := fun c => optB (fun c => !inB bk c) d c.1 c.2 = false) ?_ sa 0 hA
    intro X hX c hc
    have := List.all_eq_true.mp hX c hc
    simpa using this
  have hF : FalseAt (J + d) (expandN dp (level0 n inputs)) := by
    intro c hc
    exact optB_sound _ J hS d c.1 c.2 (hP c (by simpa using hc))
  exact search_false_of_chunks (j := J + d) (d := dp) hj hg hF

theorem getD_mem_or_nil {α : Type} (l : List (List α)) (i : ℕ) :
    l.getD i [] ∈ l ∨ l.getD i [] = [] := by
  by_cases hi : i < l.length
  · left
    simp [List.getD_eq_getElem?_getD, hi]
  · right
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hi)]

def inB2 (g nb : ℕ) (bk2 : List (List (List (ℕ × List W)))) (c : ℕ × List W) : Bool :=
  ((bk2.getD (hashS nb c / g) []).getD (hashS nb c % g) []).any fun x => decide (x = c)

theorem inB2_mem {g nb : ℕ} {bk2 : List (List (List (ℕ × List W)))} {c : ℕ × List W}
    (h : inB2 g nb bk2 c = true) : c ∈ bk2.flatten.flatten := by
  unfold inB2 at h
  rw [List.any_eq_true] at h
  obtain ⟨x, hx, hxc⟩ := h
  have hxc' : x = c := of_decide_eq_true hxc
  subst hxc'
  have hG := getD_mem_or_nil bk2 (hashS nb x / g)
  have hB := getD_mem_or_nil (bk2.getD (hashS nb x / g) []) (hashS nb x % g)
  rw [List.mem_flatten]
  rcases hB with hB | hB
  · rcases hG with hG | hG
    · exact ⟨_, List.mem_flatten.mpr ⟨_, hG, hB⟩, hx⟩
    · rw [hG] at hB
      simp at hB
  · rw [hB] at hx
    simp at hx

theorem search_false_B2 {n dp J d g nb : ℕ} {inputs : List W} {bk2 : List (List (List (ℕ × List W)))} {sa sb : List ℕ}
    (hj : J + d + dp = n)
    (hg : allGoalFree dp (level0 n inputs) = true)
    (hB : windowsF J bk2.flatten 0 sb = true)
    (hA : windowsG (chunkB (fun c => !inB2 g nb bk2 c) d) (expandN dp (level0 n inputs)) 0 sa = true) :
    search n inputs = false := by
  have hBF : FalseAt J bk2.flatten.flatten := by
    have := falseAt_of_windowsF sb 0 hB
    simpa using this
  have hS : ∀ c, (fun c => !inB2 g nb bk2 c) c = false → optimized J c.1 c.2 = false := by
    intro c hc
    have hin : inB2 g nb bk2 c = true := by simpa using hc
    exact hBF c (inB2_mem hin)
  have hP : ∀ c ∈ (expandN dp (level0 n inputs)).drop 0, optB (fun c => !inB2 g nb bk2 c) d c.1 c.2 = false := by
    refine windowsG_sound (P := fun c => optB (fun c => !inB2 g nb bk2 c) d c.1 c.2 = false) ?_ sa 0 hA
    intro X hX c hc
    have := List.all_eq_true.mp hX c hc
    simpa using this
  have hF : FalseAt (J + d) (expandN dp (level0 n inputs)) := by
    intro c hc
    exact optB_sound _ J hS d c.1 c.2 (hP c (by simpa using hc))
  exact search_false_of_chunks (j := J + d) (d := dp) hj hg hF

theorem search_false_C2 {n dp J d g1 nb1 g2 nb2 : ℕ} {inputs : List W}
    {bkA bkB : List (List (List (ℕ × List W)))} {sa sb sc : List ℕ}
    (hj : J + 1 + d + dp = n)
    (hg : allGoalFree dp (level0 n inputs) = true)
    (hC : windowsF J bkB.flatten 0 sc = true)
    (hB : windowsG (chunkB (fun c => !inB2 g2 nb2 bkB c) 1) bkA.flatten.flatten 0 sb = true)
    (hA : windowsG (chunkB (fun c => !inB2 g1 nb1 bkA c) d) (expandN dp (level0 n inputs)) 0 sa = true) :
    search n inputs = false := by
  have hCF : FalseAt J bkB.flatten.flatten := by
    have := falseAt_of_windowsF sc 0 hC
    simpa using this
  have hS2 : ∀ c, (fun c => !inB2 g2 nb2 bkB c) c = false → optimized J c.1 c.2 = false := by
    intro c hc
    have hin : inB2 g2 nb2 bkB c = true := by simpa using hc
    exact hCF c (inB2_mem hin)
  have hP2 : ∀ c ∈ bkA.flatten.flatten, optimized (J + 1) c.1 c.2 = false := by
    have h1 : ∀ c ∈ (bkA.flatten.flatten).drop 0, optB (fun c => !inB2 g2 nb2 bkB c) 1 c.1 c.2 = false := by
      refine windowsG_sound (P := fun c => optB (fun c => !inB2 g2 nb2 bkB c) 1 c.1 c.2 = false) ?_ sb 0 hB
      intro X hX c hc
      have := List.all_eq_true.mp hX c hc
      simpa using this
    intro c hc
    exact optB_sound _ J hS2 1 c.1 c.2 (h1 c (by simpa using hc))
  have hS1 : ∀ c, (fun c => !inB2 g1 nb1 bkA c) c = false → optimized (J + 1) c.1 c.2 = false := by
    intro c hc
    have hin : inB2 g1 nb1 bkA c = true := by simpa using hc
    exact hP2 c (inB2_mem hin)
  have hP : ∀ c ∈ (expandN dp (level0 n inputs)).drop 0, optB (fun c => !inB2 g1 nb1 bkA c) d c.1 c.2 = false := by
    refine windowsG_sound (P := fun c => optB (fun c => !inB2 g1 nb1 bkA c) d c.1 c.2 = false) ?_ sa 0 hA
    intro X hX c hc
    have := List.all_eq_true.mp hX c hc
    simpa using this
  have hF : FalseAt (J + 1 + d) (expandN dp (level0 n inputs)) := by
    intro c hc
    exact optB_sound _ (J + 1) hS1 d c.1 c.2 (hP c (by simpa using hc))
  exact search_false_of_chunks (j := J + 1 + d) (d := dp) hj hg hF

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = ~~~0 ∨ ∃ a ∈ av, z = a ∨ z = ~~~a

theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h|h|⟨u,hu,he⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨u,Finset.mem_insert_of_mem hu,he⟩)

theorem holds_not {av : Finset W} {z : W} (h : holds av z) : holds av (~~~z) := by
  rcases h with rfl|rfl|⟨a,ha,he⟩
  · exact .inr (.inl rfl)
  · exact .inl BitVec.not_not
  · rcases he with he|he <;> rw [he]
    · exact .inr (.inr ⟨a, ha, .inr rfl⟩)
    · exact .inr (.inr ⟨a, ha, .inl BitVec.not_not⟩)

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

theorem reachable_not {av : Finset W} {z : W} (h : reachable av z) : reachable av (~~~z) := by
  rcases h with h|⟨a,ha,b,hb,ne,w,hop,hw⟩
  · exact .inl (holds_not h)
  · exact .inr ⟨a,ha,b,hb,ne,w,hop,holds_not hw⟩

set_option maxRecDepth 5000 in
theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  have const : holds av (0 : W) := .inl rfl
  have oldx := hx
  rcases hx with rfl|rfl|⟨a,ha,ea⟩
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]; exact .inl const
  · change reachable av (BitVec.allOnes 256 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 256)
    rw [BitVec.and_allOnes]; exact .inl oldx
  by_cases h : a = b
  · subst b
    rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb] <;>
      simp only [BitVec.and_self, BitVec.and_not_self, BitVec.not_and_self] <;>
      first | exact .inl const | exact .inl (.inr (.inr ⟨a,ha,.inl rfl⟩)) |
        exact .inl (.inr (.inr ⟨a,ha,.inr rfl⟩))
  have add (w : W) (hw : w ∈ basicOps a b) (z : W) (hz : z = w ∨ z = ~~~w) :
      reachable av z :=
    .inr ⟨a,ha,b,hb,h,w,hw,.inr (.inr ⟨w,Finset.mem_insert_self ..,hz⟩)⟩
  rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb]
  · exact add _ (by simp [basicOps,ops] : a &&& b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : a &&& ~~~b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : b &&& ~~~a ∈ basicOps a b) _ (.inl (BitVec.and_comm ..))
  · exact add _ (by simp [basicOps,ops] : a ||| b ∈ basicOps a b) _ (.inr BitVec.not_or.symm)

theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  simpa only [BitVec.not_and, BitVec.not_not] using reachable_not (and_reach (holds_not hx) (holds_not hy))

private def bit (k : Fin 256) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 256) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def action (w : List W) (g : Gate) : W := match g.op with
  | .not => ~~~(g.inputs.head?.map (fun i => w.getD i 0)).getD 0
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (~~~0)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

set_option maxRecDepth 5000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 256) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#256)[k.val] = false; simp
  all_goals rcases hop with rfl|rfl|rfl <;>
    simp only [step, List.map_cons,List.map_nil,read_bit,List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons,List.foldr_nil,List.head?_cons,List.head?_nil,
      List.headD_cons,List.headD_nil,Option.map_some,Option.map_none,Option.getD_some,Option.getD_none,
      List.all_cons,List.all_nil,List.any_cons,List.any_nil,List.map_cons,List.map_nil,id_eq,
      Bool.and_true,Bool.or_false, bit,BitVec.getElem_and,BitVec.getElem_or,BitVec.getElem_not,
      bit0,Bool.not_false]

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true
def binaryCost (gs : List Gate) := (gs.filter isBinary).length

theorem available_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 5000 in
theorem gate_reach (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : legal g) :
    if isBinary g then reachable av (action w g) else holds av (action w g) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl|rfl|rfl <;> simp only [isBinary,Bool.false_eq_true,ite_false,ite_true,
    action,List.head?_nil,List.head?_cons,List.map_nil,List.map_cons,List.foldr_nil,List.foldr_cons,
    Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,
    show ∀ x : W, x ||| (0 : W) = x from fun x => BitVec.or_zero,
    show ∀ x : W, x &&& ~~~0 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inr (.inl rfl)
    | exact .inl (available_read hw _)
    | exact holds_not (available_read hw _)
    | exact and_reach (available_read hw _) (available_read hw _)
    | exact or_reach (available_read hw _) (available_read hw _)

set_option maxRecDepth 4000 in
theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k (~~~goal)) :
    ∃ t, (t = goal ∨ t = ~~~goal) ∧ build basicOps t (binaryCost gs) av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = ~~~goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i,hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero|ones|⟨t,ht,eq|eq⟩
    · exact False.elim ((by decide : ~~~goal ≠ 0) zero)
    · exact False.elim ((by decide : ~~~goal ≠ ~~~0) ones)
    · exact ⟨t, .inr eq.symm, ht⟩
    · exact ⟨t, .inl (by simpa only [BitVec.not_not] using congrArg (fun w : W => ~~~w) eq.symm), ht⟩
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k (~~~goal) := by
      intro k; simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W) (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu|hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    have stepClass := gate_reach w av hw g (hg g (by simp))
    cases neg : isBinary g
    · simp only [neg,Bool.false_eq_true,ite_false] at stepClass
      simpa [binaryCost,neg] using cont av hw stepClass
    · simp only [neg,ite_true] at stepClass
      have len : binaryCost (g::gs) = binaryCost gs+1 := by simp [binaryCost,neg]
      rw [len]
      rcases stepClass with existing|⟨a,ha,b,hb,ne,new,op,rep⟩
      · obtain ⟨t,ht,run⟩ := cont av hw existing
        exact ⟨t,ht,Or.inl run⟩
      · obtain ⟨t,ht,run⟩ := cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep
        exact ⟨t,ht,Or.inr ⟨a,ha,b,hb,ne,new,op,run⟩⟩

def target (x : Fin 6 → Bool) : Bool :=
  Nat.testBit (4277074664 * 2 ^ 32 + 4276943560) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

theorem bound_from_search (inputs : List W) (width : inputs.length = 6)
    (nd : inputs.Nodup) (reject : search 8 inputs = false)
    (sample : ∀ k : Fin 256,
      target (fun i => (inputs.getD i.val 0)[k.val]) = (~~~goal)[k.val])
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = target x) :
    8 < binaryCost gs := by
  by_contra! low
  have init : ∀ u ∈ inputs, holds inputs.toFinset u := by
    intro u hu
    exact .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)
  have evaluate (k : Fin 256) :
      (gs.foldl step (inputs.map (bit k))).getD o false = bit k (~~~goal) := by
    let x (i : Fin 6) : Bool := bit k (inputs.getD i.val 0)
    have same : List.ofFn x = inputs.map (bit k) := by
      apply List.ext_getElem
      · simp [width]
      · intro i hi hj
        have hlt : i < inputs.length := by simpa using hj
        simp only [List.getElem_ofFn, List.getElem_map, x, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, Option.getD_some]
    change Circuit.eval ⟨gs,o⟩ (inputs.map (bit k)) = bit k (~~~goal)
    rw [← same, he]
    exact sample k
  obtain ⟨t, ht, run⟩ := compile gs o hg inputs inputs.toFinset init evaluate
  have lift {a b : ℕ} (h : a ≤ b) (hr : build basicOps t a inputs.toFinset) :
      build basicOps t b inputs.toFinset := by
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  exact Bool.noConfusion (reject.symm.trans (search_complete ht 8 inputs nd (lift low run)))



def rows : List W :=
  [(0x020a500100ac040d#64 ++ 0x2000018234134452#64 ++ 0xb6dacfef3835dfaf#64 ++ 0x45ec29c73e1bc4f3#64 : BitVec 256),
   (0x00b4217080424002#64 ++ 0x00a0842482402889#64 ++ 0x65ad9f90edefbecf#64 ++ 0x7f2cd624c664789f#64 : BitVec 256),
   (0x014182024a01b408#64 ++ 0xa012181069068614#64 ++ 0xdd3ff897d640a5fd#64 ++ 0xedfb1838f9878f1c#64 : BitVec 256),
   (0xe4b42158b1420982#64 ++ 0x5925e02d00e809a0#64 ++ 0xedcffa7652035df3#64 ++ 0xbc37e03f01f80fe0#64 : BitVec 256),
   (0xe1028c0c72a993d1#64 ++ 0x081b7b4001bdd000#64 ++ 0xc314bbdcb5df1449#64 ++ 0xf73bffc001fff000#64 : BitVec 256),
   (0x99089a44bc157892#64 ++ 0x4a83feffde000000#64 ++ 0x3eaef3ab527e5b5c#64 ++ 0xf9f7fffffe000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [10, 1]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [11, 12]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [13, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

theorem stage {J d g nb : ℕ} {nxt : List (List (List (ℕ × List W)))} {L : List (ℕ × List W)}
    {s : List ℕ} (hN : FalseAt J nxt.flatten.flatten)
    (h : windowsG (chunkB (fun c => !inB2 g nb nxt c) d) L 0 s = true) : FalseAt (J + d) L := by
  have hS : ∀ c, (fun c => !inB2 g nb nxt c) c = false → optimized J c.1 c.2 = false := by
    intro c hc
    have hin : inB2 g nb nxt c = true := by simpa using hc
    exact hN c (inB2_mem hin)
  have hP : ∀ c ∈ L.drop 0, optB (fun c => !inB2 g nb nxt c) d c.1 c.2 = false := by
    refine windowsG_sound (P := fun c => optB (fun c => !inB2 g nb nxt c) d c.1 c.2 = false) ?_ s 0 h
    intro X hX c hc
    have := List.all_eq_true.mp hX c hc
    simpa using this
  intro c hc
  exact optB_sound _ J hS d c.1 c.2 (hP c (by simpa using hc))

theorem base {J : ℕ} {bk : List (List (List (ℕ × List W)))} {s : List ℕ}
    (h : windowsF J bk.flatten 0 s = true) : FalseAt J bk.flatten.flatten := by
  have := falseAt_of_windowsF s 0 h
  simpa using this

def z0 : W := mkw 0x0000000000000000 0x0000000000000000 0x452d9890c440a4cd 0x6d281020c004081c
def z1 : W := mkw 0x00b4217080424002 0x00a0842482402889 0x65ad9f90edefbecf 0x7f2cd624c664789f
def z2 : W := mkw 0x014182024a01b408 0xa012181069068614 0xdd3ff897d640a5fd 0xedfb1838f9878f1c
def z3 : W := mkw 0x020a500100ac040d 0x2000018234134452 0xb6dacfef3835dfaf 0x45ec29c73e1bc4f3
def z4 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x3eaef3ab527e5b5c 0xf9f7fffffe000000
def z5 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0xc314bbdcb5df1449 0xf73bffc001fff000
def z6 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xedcffa7652035df3 0xbc37e03f01f80fe0
def z7 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000
def z8 : W := mkw 0x00b4217080424002 0x00a0842482402889 0x2080070029af1a02 0x1204c60406607083
def z9 : W := mkw 0x014182024a01b408 0xa012181069068614 0x9812600712000130 0x80d3081839838700
def z10 : W := mkw 0x0000000000000000 0x0000000000000000 0x040888800000848d 0x4528000000000010
def z11 : W := mkw 0x020a500100ac040d 0x2000018234134452 0xf7ffdffffc75ffef 0x6dec39e7fe1fccff
def z12 : W := mkw 0x0000000000000000 0x0000000000000000 0x41251010c4402040 0x28001020c004080c
def z13 : W := mkw 0x020a500100ac040d 0x2000018234134452 0xb2d2476f38355b22 0x00c429c73e1bc4e3
def z14 : W := mkw 0x0000000000000000 0x0000000000000000 0x042c90804040004c 0x69201020c0000000
def z15 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x7faffbbbd67effdd 0xfdfffffffe04081c
def z16 : W := mkw 0x0000000000000000 0x0000000000000000 0x410108108400a481 0x040800000004081c
def z17 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x3a82632b123e5b10 0x90d7efdf3e000000
def z18 : W := mkw 0x0000000000000000 0x0000000000000000 0x4104989084400449 0x6528100000040000
def z19 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0xc73dbbdcf5dfb4cd 0xff3bffe0c1fff81c
def z20 : W := mkw 0x0000000000000000 0x0000000000000000 0x042900004000a084 0x08000020c000081c
def z21 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0x8210234c319f1000 0x9213efc001fbf000
def z22 : W := mkw 0x0000000000000000 0x0000000000000000 0x450d9810400004c1 0x2c20002000000800
def z23 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xedeffaf6d643fdff 0xfd3ff03fc1fc0ffc
def z24 : W := mkw 0x0000000000000000 0x0000000000000000 0x002000808440a00c 0x41081000c004001c
def z25 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xa8c2626612035932 0x9017e01f01f807e0
def z26 : W := mkw 0x01f5a372ca43f40a 0xa0b29c34eb46ae9d 0xfdbfff97ffefbfff 0xffffde3cffe7ff9f
def z27 : W := mkw 0x99bcbb74bc577892 0x4aa3feffde402889 0x7fafffbbffffffdf 0xfffffffffe64789f
def z28 : W := mkw 0x99089a043c153890 0x4a037adb5c000000 0x1a02602b12104110 0x80d329db38000000
def z29 : W := mkw 0xe4b42178b1424982 0x59a5e42d82e829a9 0xedeffff6ffefffff 0xff3ff63fc7fc7fff
def z30 : W := mkw 0xe400000831000980 0x5905600900a80120 0x8842606612004130 0x8013201b01980760
def z31 : W := mkw 0x0008100000040000 0x0000008214000000 0x368ac3ab10345b0c 0x41e429c73e000000
def z32 : W := mkw 0x0202400100a8040d 0x2000010020134452 0x80500c44280184a3 0x04080000001bc4f3
def z33 : W := mkw 0xfdbcbb5cbd577992 0x5ba7feffdee809a0 0xffeffbff527f5fff 0xfdf7fffffff80fe0
def z34 : W := mkw 0x19089a040c157010 0x02821ed2de000000 0x12200189007c020c 0x41c01fc0fe000000
def z35 : W := mkw 0x0000002000004000 0x0080040082002009 0x00200580adeca20c 0x43081600c604701f
def z36 : W := mkw 0x034bd2034aadb40d 0xa01219927d17c656 0xfffffffffe75ffff 0xedff39ffff9fcfff
def z37 : W := mkw 0x014182024a01b000 0x8012181049048204 0x49253010c6402050 0xa8131038c1840b0c
def z38 : W := mkw 0xe1438e0e7aa9b7d9 0xa81b7b5069bfd614 0xdf3ffbdff7dfb5fd 0xfffbfff8f9ffff1c
def z39 : W := mkw 0x0041020208002408 0xa000001068020614 0x1c2b40034200a1b4 0x08c00038f8000f1c
def z40 : W := mkw 0x0000000000000408 0x2000000020020410 0xb49acf8738259faf 0x45ec08043e03c493
def z41 : W := mkw 0x03fff373caeff40f 0xa0b29db6ff57eedf 0xffffffffffffffff 0xffffffffffffffff
def z42 : W := mkw 0x01f5a372ca43f002 0x80b29c34cb44aa8d 0x49253010c7ca2050 0xba13d638c1e43b0c
def z43 : W := mkw 0x020a500100ac0005 0x0000018214114042 0x0240006800104000 0x000021c300180060
def z44 : W := mkw 0x0100824088017002 0x00829c34ca000000 0x3caef383526e1b5c 0xf9f7de3cfe000000
def z45 : W := mkw 0x99fdbb76fe57fc9a 0xeab3feffff46ae9d 0xffbfffbfffffffff 0xffffffffffe7ff9f
def z46 : W := mkw 0x00f5213242428408 0xa03000002146ae9d 0xc1110c14ad81a4a3 0x0608000001e7ff9f
def z47 : W := mkw 0x9808180434140890 0x4a0162cb14000000 0x0200002800104000 0x000021c300000000
def z48 : W := mkw 0x0100800042019000 0x0012180001048000 0xc114bb94b5cf1449 0xf73bde0001e7f000
def z49 : W := mkw 0xe1f7af7efaebf7db 0xa8bbff74ebfffe9d 0xffbfffdfffffbfff 0xfffffffcffffff9f
def z50 : W := mkw 0x00f523728842640a 0xa0a08434ea422e9d 0x3cab44034a20abb6 0x08c4003cfe000f9f
def z51 : W := mkw 0xe0020c0c30a803d1 0x0809634000b95000 0x0200004800100000 0x000021c000180000
def z52 : W := mkw 0x00b4215080420002 0x0020802400400880 0xed8ffa1652031df3 0xbc37c03c01e00f80
def z53 : W := mkw 0xe5f5a37afb43fd8a 0xf9b7fc3debeeafbd 0xfdfffff7ffefffff 0xfffffe3fffffffff
def z54 : W := mkw 0x014182224a01f408 0xa0921c10eb06a61d 0x10300581adeca20c 0x43c81e00fe07f01f
def z55 : W := mkw 0xe400000831000980 0x5905600900a80120 0x0040006000004000 0x0000200300180060
def z56 : W := mkw 0x0000000000000000 0x0000000000000000 0x2080070028251a02 0x0004000406004083
def z57 : W := mkw 0x02be717180ee440f 0x20a085a6b6536cdb 0xb6dacfef39bfdfaf 0x57ecefc73e7bf4f3
def z58 : W := mkw 0x00b4217080424002 0x00a0842482402889 0x00000000018a0000 0x1200c60000603000
def z59 : W := mkw 0x020a500100ac040d 0x2000018234134452 0x965ac8ef1010c5ad 0x45e829c3381b8470
def z60 : W := mkw 0x0000004080004002 0x0080842482000000 0x20800300002e1a00 0x1004c60406000000
def z61 : W := mkw 0x99bcbb74bc577892 0x4aa3feffde402889 0x3eaef7ab7bff5b5e 0xfbf7fffffe607083
def z62 : W := mkw 0x00b4213000420000 0x0020000000402889 0x0000040029810002 0x0200000000607083
def z63 : W := mkw 0x99089a043c153890 0x4a037adb5c000000 0x1e2ef0ab5250415c 0xe9f339fbf8000000
def z64 : W := mkw 0x0000000000000000 0x0000000000000000 0x00000300218f1000 0x1200c60000607000
def z65 : W := mkw 0xe1b6ad7cf2ebd3d3 0x08bbff6483fdf889 0xe394bfdcbdff1e4b 0xf73fffc407fff083
def z66 : W := mkw 0x00b4217080424002 0x00a0842482402889 0x2080040008200a02 0x0004000406000083
def z67 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0xc314b8dc94500449 0xe53b39c0019f8000
def z68 : W := mkw 0x00b4215080420002 0x0020802400400880 0x2080020000031802 0x1004c00400600080
def z69 : W := mkw 0xe4b42178b1424982 0x59a5e42d82e829a9 0xedcfff767baf5ff3 0xbe37e63f07f87fe3
def z70 : W := mkw 0x0000002000004000 0x0080040082002009 0x0000050029ac0200 0x0200060006007003
def z71 : W := mkw 0xe400000831000980 0x5905600900a80120 0xcd4ff876520045f1 0xac33203b01980f60
def z72 : W := mkw 0x0000000000000408 0x2000000020020410 0x9012400710000120 0x00c0080038038400
def z73 : W := mkw 0x034bd2034aadb40d 0xa01219927d17c656 0xbedaefef3a35dfbf 0xc5ff29df3f9bc7f3
def z74 : W := mkw 0x014182024a01b000 0x8012181049048204 0x0800200002000010 0x8013001801800300
def z75 : W := mkw 0x020a500100ac0005 0x0000018214114042 0x26c88fe82835de8f 0x452c21c7061840f3
def z76 : W := mkw 0x0100820008013000 0x0002181048000000 0x1802600312000110 0x80d3081838000000
def z77 : W := mkw 0x99499a46fe15fc9a 0xea93feffff068614 0xbebef3af527e5b7c 0xf9f7ffffff838700
def z78 : W := mkw 0x0041000242008408 0xa010000021068614 0x8010000400000020 0x0000000001838700
def z79 : W := mkw 0x98081844b4144892 0x4a81e6ef96000000 0x26ac93a8407e5a4c 0x7924f7e7c6000000
def z80 : W := mkw 0x0100800042019000 0x0012180001048000 0x8010200410000000 0x8013080001838000
def z81 : W := mkw 0xe1438e0e7aa9b7d9 0xa81b7b5069bfd614 0xdb16fbdfb7df1579 0xf7fbffd839fff700
def z82 : W := mkw 0x0041020208002408 0xa000001068020614 0x1802400302000130 0x00c0001838000700
def z83 : W := mkw 0xe0020c0c30a803d1 0x0809634000b95000 0x43049bd8a5df1449 0x7728f7c0007c7000
def z84 : W := mkw 0x0000000000000000 0x0000000000000000 0x8802600612000130 0x8013001801800700
def z85 : W := mkw 0xe5f5a35afb43bd8a 0xf937f83d69ee8fb4 0xfddffa7752035df3 0xbcf7e83f39fb8fe0
def z86 : W := mkw 0x014182024a01b408 0xa012181069068614 0x1010000100000000 0x00c0080038038000
def z87 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0x65cd9a7040035cc3 0x3c24e027007808e0
def z88 : W := mkw 0x0000000000000000 0x0000000000000000 0x24888f8028259e8f 0x452c000406004093
def z89 : W := mkw 0x00b4217080424002 0x00a0842482402889 0x41251010c5ca2040 0x3a00d620c064380c
def z90 : W := mkw 0x014182024a01b408 0xa012181069068614 0xfdbfff97fe65bfff 0xedff183cff87cf9f
def z91 : W := mkw 0x014182024a01b408 0xa012181069068614 0xd9377017d6402170 0xa8d31838f9878f0c
def z92 : W := mkw 0x020a500100ac040d 0x2000018234134452 0x9252406f10104120 0x00c029c3381b8460
def z93 : W := mkw 0x0000000000000000 0x0000000000000000 0x2488838000241a0c 0x4124000406000000
def z94 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x3eaeffab7a7fdfdf 0xfdfffffffe004093
def z95 : W := mkw 0x0000000000000000 0x0000000000000000 0x00000c0028018483 0x0408000000004093
def z96 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x1a26702b525a4150 0xb8d3fffbf8000000
def z97 : W := mkw 0x0000000000000000 0x0000000000000000 0x00008b8020051409 0x4528000000004000
def z98 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0xe79cbfdcbdff9ecf 0xf73fffc407fff093
def z99 : W := mkw 0x0000000000000000 0x0000000000000000 0x2488040008208a86 0x0004000406000093
def z100 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0xc314305c95da0040 0xb213ffc001ffb000
def z101 : W := mkw 0x0000000000000000 0x0000000000000000 0x24888a0000011c83 0x0424000400000080
def z102 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xedcffff67a27dfff 0xfd3fe03f07f84ff3
def z103 : W := mkw 0x0000000000000000 0x0000000000000000 0x000005802824820c 0x4108000006004013
def z104 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xc947707652024170 0xb813e03b01f80f60
def z105 : W := mkw 0x02be717180ee440f 0x20a085a6b6536cdb 0xf7ffdffffdffffef 0x7fecffe7fe7ffcff
def z106 : W := mkw 0x020a500100ac0005 0x0000018214114042 0x22c0076828355a02 0x000421c7061840e3
def z107 : W := mkw 0x0000000000000408 0x2000000020020410 0xd53fd897d440a5ed 0x6de81820f8078c1c
def z108 : W := mkw 0x02be717180ee4007 0x00a085a6965168cb 0x22c0076829bf5a02 0x1204e7c7067870e3
def z109 : W := mkw 0xe30adc0d72ad97dd 0x281b7bc235bfd452 0xf7deffffbdffdfef 0xf7ffffc73ffff4f3
def z110 : W := mkw 0x020850010004040c 0x2000008234020452 0x34ca44230820cba6 0x00c400073e0004f3
def z111 : W := mkw 0x0008104080044002 0x008084a696000000 0x36aed3ab507e5b4c 0x79e4ffe7fe000000
def z112 : W := mkw 0x9bbefb75bcff7c9f 0x6aa3fffffe536cdb 0xffffffffffffffff 0xfffffffffe7ffcff
def z113 : W := mkw 0x02b6613100ea040d 0x2020010020536cdb 0xc1510c54ad81a4a3 0x06080000007ffcff
def z114 : W := mkw 0x99008a043c113890 0x4a037a5948000000 0x0800200002000010 0x8013001800000000
def z115 : W := mkw 0x0002000000a80001 0x0000010000114000 0xc3149bdcb5df1449 0x7728ffc0007ff000
def z116 : W := mkw 0xe3befd7df2efd7df 0x28bbffe6b7fffcdb 0xf7fffffffdffffef 0xffffffe7fffffcff
def z117 : W := mkw 0x02bc71718046440e 0x20a084a6b6422cdb 0x34eb44234820eba6 0x08c40027fe000cff
def z118 : W := mkw 0xe1008c0c720193d0 0x081b7a4001ac9000 0x0000200000000000 0x8013000001800000
def z119 : W := mkw 0x00b4215080420002 0x0020802400400880 0xe5cfda7650035de3 0x3c24e02700780ce0
def z120 : W := mkw 0xe6be7179b1ee4d8f 0x79a5e5afb6fb6dfb 0xffffffffffffffff 0xffffffffffffffff
def z121 : W := mkw 0x020a502100ac440d 0x20800582b613645b 0x12300589adfca20c 0x43c81fc0fe07f01f
def z122 : W := mkw 0xe400000831000980 0x5905600900a80120 0x0800200002000010 0x8013001801800300
def z123 : W := mkw 0x01f5a372ca43f40a 0xa0b29c34eb46ae9d 0xdd3ff897d7caa5fd 0xfffbde38f9e7bf1c
def z124 : W := mkw 0x014182024a01b408 0xa012181069068614 0x9c1ae887120085bd 0xc5fb081839838710
def z125 : W := mkw 0x0000004080004002 0x0080842482000000 0x00241000404a0040 0x3800d620c0000000
def z126 : W := mkw 0x99bcbb74bc577892 0x4aa3feffde402889 0x7faff3bbd7fe7b5c 0xfbf7fffffe64380c
def z127 : W := mkw 0x00b4213000420000 0x0020000000402889 0x4101001085802000 0x020000000064380c
def z128 : W := mkw 0x99089a043c153890 0x4a037adb5c000000 0x3e8ae3ab12345b1c 0xc1f729df3e000000
def z129 : W := mkw 0x0000000000000000 0x0000000000000000 0x4104101085ca0040 0x3200d60000643000
def z130 : W := mkw 0xe1b6ad7cf2ebd3d3 0x08bbff6483fdf889 0xc335bbdcf5df3449 0xff3bffe0c1fff80c
def z131 : W := mkw 0x00b4217080424002 0x00a0842482402889 0x0021000040002000 0x08000020c000080c
def z132 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0x8210abcc30151409 0xc53b29c0019bc000
def z133 : W := mkw 0x00b4215080420002 0x0020802400400880 0x4105101040020040 0x3800c02000600800
def z134 : W := mkw 0xe4b42178b1424982 0x59a5e42d82e829a9 0xedeffa76d7cb7df3 0xbe37f63fc1fc3fec
def z135 : W := mkw 0x0000002000004000 0x0080040082002009 0x0020000085c82000 0x02001600c004300c
def z136 : W := mkw 0xe400000831000980 0x5905600900a80120 0xaccaea6612015db3 0x8437201f019807e0
def z137 : W := mkw 0x034bd2034aadb40d 0xa01219927d17c656 0xdf7ff8ffd650e5fd 0xedfb39fbf99f8f7c
def z138 : W := mkw 0x014182024a01b000 0x8012181049048204 0x4d2db890c640a4dd 0xed3b1038c1840b1c
def z139 : W := mkw 0x0008100000040000 0x0000008214000000 0x1202402b10104100 0x00c029c338000000
def z140 : W := mkw 0x9b0ada45bcbd7c9f 0x6a83fffffe134452 0xbefef3ef527e5b7c 0xf9f7fffffe1b8460
def z141 : W := mkw 0x0202400100a8040d 0x2000010020134452 0x8050004400000020 0x00000000001b8460
def z142 : W := mkw 0x99008a44bc117892 0x4a83fe7dca000000 0x2cacb380426e1a5c 0xf937d63cc6000000
def z143 : W := mkw 0x0002000000a80001 0x0000010000114000 0x8210004c10100000 0x000029c0001b8000
def z144 : W := mkw 0xe30adc0d72ad97dd 0x281b7bc235bfd452 0xd356fbffb5df5569 0xf7fbffc339fff460
def z145 : W := mkw 0x020850010004040c 0x2000008234020452 0x1042402300004120 0x00c0000338000460
def z146 : W := mkw 0xe1008c0c720193d0 0x081b7a4001ac9000 0x4104bb90a5cf1449 0xf73bd60001e47000
def z147 : W := mkw 0x0000000000000000 0x0000000000000000 0x8042406610004120 0x0000200300180460
def z148 : W := mkw 0xe6be7159b1ee0d8f 0x7925e1af34fb4df2 0xffdffa7f52135df3 0xbcf7e9ff39fb8fe0
def z149 : W := mkw 0x020a500100ac040d 0x2000018234134452 0x1210000900100000 0x00c009c038038000
def z150 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0x6d8dba1042031cd3 0xbc37c03c01e00b80
def z151 : W := mkw 0x0000004080004002 0x0080842482000000 0x24ac9380406e1a4c 0x7924d624c6000000
def z152 : W := mkw 0x00b4213000420000 0x0020000000402889 0x41010c10ad81a483 0x060800000064789f
def z153 : W := mkw 0x01418242ca01f40a 0xa0929c34eb068614 0xfdbffb97d66ebffd 0xfdffde3cff878f1c
def z154 : W := mkw 0x014182024a01b408 0xa012181069068614 0xd91368179600a5b1 0x84db081839878f1c
def z155 : W := mkw 0x020a504180ac440f 0x208085a6b6134452 0xb6fedfef787fdfef 0x7decffe7fe1bc4f3
def z156 : W := mkw 0x020a500100ac040d 0x2000018234134452 0x92524c6f3811c5a3 0x04c829c3381bc4f3
def z157 : W := mkw 0x0000000000000000 0x0000000000000000 0x00049380004e1048 0x7120d60000000000
def z158 : W := mkw 0xe1028c4cf2a9d3d3 0x089bff6483bdd000 0xe7bcbbdcf5ff1e4d 0xff3fffe4c7fff000
def z159 : W := mkw 0x0000004080004002 0x0080842482000000 0x24a8000040200a04 0x08040024c6000000
def z160 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0xc310285cb5910401 0x861b29c001fff000
def z161 : W := mkw 0x0000004080000002 0x0000802400000000 0x248c920040021840 0x3824c02400000000
def z162 : W := mkw 0xe4b42158b1424982 0x59a5e42d82e809a0 0xedeffbf6526f5fff 0xfd37f63fc7f80fe0
def z163 : W := mkw 0x0000000000004000 0x0080040082000000 0x00200180006c020c 0x41001600c6000000
def z164 : W := mkw 0xe4b4211831420980 0x5925600900e809a0 0xc9436876120145b3 0x8413201b01f80fe0
def z165 : W := mkw 0x0000000000000000 0x0000000000000000 0x41049b90a5cf1449 0x7728d60000647000
def z166 : W := mkw 0xe1b6ad7cf2ebd3d3 0x08bbff6483fdf889 0xe7bdbfdcfdffbecf 0xff3fffe4c7fff89f
def z167 : W := mkw 0x00b4217080424002 0x00a0842482402889 0x24a904004820aa86 0x08040024c600089f
def z168 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0x8210204c10100000 0x801329c0019b8000
def z169 : W := mkw 0x00b4215080420002 0x0020802400400880 0x658d9a1040031cc3 0x3c24c02400600880
def z170 : W := mkw 0x0000000000000408 0x2000000020020410 0x941ac887100085ad 0x45e8080038038410
def z171 : W := mkw 0x0100820008013000 0x0002181048000000 0x5d2ff893d640a5dd 0xedfb1838f804081c
def z172 : W := mkw 0x98bc3974b4564892 0x4aa1e6ef96402889 0x2280072829bf5a02 0x1204e7c706607083
def z173 : W := mkw 0x0100800042019000 0x0012180001048000 0xc114b89494400449 0xe53b180001878000
def z174 : W := mkw 0xe0020c0c30a803d1 0x0809634000b95000 0x02000348219f1000 0x1200e7c000787000
def z175 : W := mkw 0x0000000000000000 0x0000000000000000 0xcd0ff816520005f1 0xac33003801800f00
def z176 : W := mkw 0xe5f5a35afb43bd8a 0xf937f83d69ee8fb4 0xfdfffaf7d643fdff 0xfdfff83ff9ff8ffc
def z177 : W := mkw 0x014182024a01b408 0xa012181069068614 0x103000818440a00c 0x41c81800f807801c
def z178 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0x20c0026000035802 0x1004e007007800e0
def z179 : W := mkw 0x0008100000040000 0x0000008214000000 0x368acfab3835df8f 0x45ec29c73e004093
def z180 : W := mkw 0x99b4ab74bc537892 0x4aa3fe7dca402889 0x49253010c7ca2050 0xba13d638c064380c
def z181 : W := mkw 0x0002000000a80001 0x0000010000114000 0x82108bcc30151409 0x452829c0001bc000
def z182 : W := mkw 0xe1008c0c720193d0 0x081b7a4001ac9000 0x4104301085ca0040 0xb213d60001e43000
def z183 : W := mkw 0x0000000000000000 0x0000000000000000 0xa4caca6610015da3 0x04242007001804e0
def z184 : W := mkw 0xe6be7159b1ee0d8f 0x7925e1af34fb4df2 0xffdfffff7a37dfff 0xfdffe9ff3ffbcff3
def z185 : W := mkw 0x020a500100ac040d 0x2000018234134452 0x121005892834820c 0x41c809c03e03c013
def z186 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0x4905301042020050 0xb813c03801e00b00
def z187 : W := mkw 0x8100880430011090 0x08037a4000000000 0x4304bb98b5df1449 0xf73bffc000647000
def z188 : W := mkw 0xf9bebf7cfefffbd3 0x4abbffffdffdf889 0xffbfffffffffffdf 0xfffffffffffff89f
def z189 : W := mkw 0x18bc33708c566802 0x42a084bfde402889 0x3cab44234a20eb96 0x08c4003ffe00089f
def z190 : W := mkw 0x6002040842a88341 0x0018010001bdd000 0x8010004400000000 0x00000000019b8000
def z191 : W := mkw 0x80b42150b0420882 0x4821e02d00400880 0x6d8ffa3252035dd3 0xbc37e03f00600880
def z192 : W := mkw 0xfdbcbb7cbd577992 0x5ba7feffdee829a9 0xffefffffffffffff 0xfffffffffffc7fff
def z193 : W := mkw 0x19089a240c157010 0x02821ed2de002009 0x12200589adfca20c 0x43c81fc0fe04701f
def z194 : W := mkw 0x6400000801000100 0x1104000000a80120 0x8040004400000020 0x0000000001980760
def z195 : W := mkw 0xe000000830000180 0x0801600000a80000 0xc104ba5410031441 0xb433e00001f80000
def z196 : W := mkw 0xe5b6ad5cf3eb9bd3 0x593ffb6d01fdd9a0 0xefdffbfef7df5dfb 0xff3fffff01ffffe0
def z197 : W := mkw 0x01028c0442a99251 0x001a1b400115d000 0x02100188a5dc0008 0x43081fc00007f000
def z198 : W := mkw 0x04b4215081420802 0x5124802d004009a0 0x2ccb4022420049b2 0x0804003f00000fe0
def z199 : W := mkw 0x0100820008013000 0x0002181048000000 0x1c2ef0835240015c 0xe9f31838f8000000
def z200 : W := mkw 0x99499a46fe15fc9a 0xea93feffff068614 0xffbffbbfd67efffd 0xfdffffffff878f1c
def z201 : W := mkw 0x0041000242008408 0xa010000021068614 0xc11108148400a4a1 0x0408000001878f1c
def z202 : W := mkw 0x98081844b4144892 0x4a81e6ef96000000 0x22800328003e5a00 0x1004e7c706000000
def z203 : W := mkw 0x9b0ada45bcbd7c9f 0x6a83fffffe134452 0xbefeffef7a7fdfff 0xfdfffffffe1bc4f3
def z204 : W := mkw 0x99008a44bc117892 0x4a83fe7dca000000 0x08243000424a0050 0xb813d638c0000000
def z205 : W := mkw 0x8100880430011090 0x08037a4000000000 0x0204b388105e1048 0xf133ffc000000000
def z206 : W := mkw 0xf90a9e4cfebdfbd3 0x4a9bffffdfbdd000 0xffbefbfff7ff5f5d 0xfffffffffffff000
def z207 : W := mkw 0x180812408c146802 0x428084bfde000000 0x3caa402342204b14 0x08c4003ffe000000
def z208 : W := mkw 0x6002040842a88341 0x0018010001bdd000 0xc1100854a5810401 0x0608000001fff000
def z209 : W := mkw 0x80000040b0000882 0x4801e02d00000000 0x2c8ef22252025950 0xb837e03f00000000
def z210 : W := mkw 0x64b4211801420100 0x1124000000e809a0 0xc1410854000104a3 0x0400000001f80fe0
def z211 : W := mkw 0x01f5a3324a43b408 0xa03218106946ae9d 0xdd3ffc97ffc1a5ff 0xeffb1838f9e7ff9f
def z212 : W := mkw 0x014182024a01b408 0xa012181069068614 0x9c3ef0875240017c 0xe9f31838f9838700
def z213 : W := mkw 0x02be713100ee040d 0x2020018234536cdb 0xf7dbcfffbdb5ffaf 0x47ec29c73e7ffcff
def z214 : W := mkw 0x020a500100ac040d 0x2000018234134452 0xb6dac3ef10345b2c 0x41e429c73e1b8460
def z215 : W := mkw 0x0000000000000000 0x0000000000000000 0x41000810a5810401 0x0608000000647000
def z216 : W := mkw 0xe1b6ad3c72eb93d1 0x083b7b4001fdf889 0xc315bfdcbddfb4cb 0xf73bffc001fff89f
def z217 : W := mkw 0x00b4213000420000 0x0020000000402889 0x000104000800a082 0x000000000000089f
def z218 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0x8214b3cc105e1048 0xf133ffc0019b8000
def z219 : W := mkw 0x00b4211000420000 0x0020000000400880 0x4101081000010483 0x0400000000600880
def z220 : W := mkw 0xe4b42178b1420982 0x5925e02d00e829a9 0xedcffe76ff83fdf3 0xbe3fe03f01fc7fff
def z221 : W := mkw 0x0000002000000000 0x0000000000002009 0x00000400ad80a000 0x020800000004701f
def z222 : W := mkw 0xe4000048b1000982 0x5905e02d00a80120 0xaccef26652025970 0xb837e03f01980760
def z223 : W := mkw 0x99499a067e15bc98 0xea137adb7d068614 0xdf3ff8bfd650e5fd 0xedfb39fbf9878f1c
def z224 : W := mkw 0x0041000242008408 0xa010000021068614 0xc53d9894c440a4ed 0x6d281020c1878f1c
def z225 : W := mkw 0x9b0ada053cbd3c9d 0x6a037bdb7c134452 0xbedaefef3a35dfbf 0xc5ff29df3e1bc4f3
def z226 : W := mkw 0x0202400100a8040d 0x2000010020134452 0xa4d88fc428259eaf 0x452c0004061bc4f3
def z227 : W := mkw 0x8100880430011090 0x08037a4000000000 0x0200200810100000 0x801329c000000000
def z228 : W := mkw 0xf90a9e0c7ebdbbd1 0x4a1b7bdb5dbdd000 0xdb16fbffb7df5559 0xf7fbffdb39fff000
def z229 : W := mkw 0x180812000c142800 0x4200009b5c000000 0x1802402302004110 0x00c0001b38000000
def z230 : W := mkw 0x6002040842a88341 0x0018010001bdd000 0xc1149bd4a5cf1449 0x7728d60001fff000
def z231 : W := mkw 0x8000000030000880 0x4801600900000000 0x0802602212004110 0x8013201b00000000
def z232 : W := mkw 0xfdbcbb5cbd573992 0x5b27faff5ce809a0 0xffcffa7f52135df3 0xbcf7e9ff39f80fe0
def z233 : W := mkw 0x19089a040c153010 0x02021ad25c000000 0x1200000900100000 0x00c009c038000000
def z234 : W := mkw 0x64b4215881420102 0x1124802400e809a0 0xe5cd9a5440031ce3 0x3c24c02401f80fe0
def z235 : W := mkw 0x014182024a01b408 0xa012181069068614 0xdd3ffb97f7cfb5fd 0xfffbde38f9e7ff1c
def z236 : W := mkw 0x014182024a01b408 0xa012181069068614 0x9c3b60075200a1b4 0x88d30838f9838f1c
def z237 : W := mkw 0x020a500100ac040d 0x2000018234134452 0xf7dedfffbdffdfef 0x77ecffc73e7ff4f3
def z238 : W := mkw 0x020a500100ac040d 0x2000018234134452 0xb6da446f1830cba6 0x00c429c73e1b84f3
def z239 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x7faefbbbf7ff5f5d 0xfffffffffe647000
def z240 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x3eaa602b52304b14 0x88d729fffe000000
def z241 : W := mkw 0x0000000000000000 0x0000000000000000 0x41049a1000031441 0x3420c00000600000
def z242 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xedcffbf6f7cf5dfb 0xff3ff63f01fc7fe0
def z243 : W := mkw 0x0000000000000000 0x0000000000000000 0x00000180a5cc0008 0x4308160000047000
def z244 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xaccb6066520049b2 0x8817203f01980fe0
def z245 : W := mkw 0x0100800042019000 0x0012180001048000 0xc53db894d440a4cd 0xed3b1820c187881c
def z246 : W := mkw 0xe0b62d7cb0ea43d3 0x08a9e76482f97889 0x2280074829bf1a02 0x1204e7c406787083
def z247 : W := mkw 0x0002000000a80001 0x0000010000114000 0xa6988fcc38359e8f 0x452c29c4061bc093
def z248 : W := mkw 0xe1b4ad7cf243d3d2 0x08bbfe6483ecb889 0x41253010c5ca2040 0xba13d620c1e4380c
def z249 : W := mkw 0x81008844b0015092 0x0883fe6482000000 0x26acb388507e1a4c 0xf937ffe4c6000000
def z250 : W := mkw 0x60b6253842ea8341 0x0038010001fdf889 0xc1110c54ad81a483 0x0608000001fff89f
def z251 : W := mkw 0xe0b42158b0420182 0x0821e02400e80880 0xe58dba5450031cc3 0xbc37e02401f80880
def z252 : W := mkw 0xe5b6ad7cf3ebdbd3 0x59bfff6d83fdf9a9 0xeffffffeffffffff 0xff3fffffc7ffffff
def z253 : W := mkw 0x01028c2442a9d251 0x009a1f408315f009 0x02300588adfca20c 0x43081fc0c607f01f
def z254 : W := mkw 0x0400000001000800 0x5104000900000120 0x0842402202004130 0x0000001b00000760
def z255 : W := mkw 0x01f5a372ca43f40a 0xa0b29c34eb46ae9d 0xfdbffc97de60afff 0xedff183cff878f9f
def z256 : W := mkw 0x014182024a01b408 0xa012181069068614 0xd916f89796400579 0xe5fb181839878700
def z257 : W := mkw 0x02be717180ee440f 0x20a085a6b6536cdb 0xb6fbcfef7835ffaf 0x4dec29e7fe1bccff
def z258 : W := mkw 0x020a500100ac040d 0x2000018234134452 0x9252cbef30155529 0x45e829c3381bc460
def z259 : W := mkw 0x99bcbb74bc577892 0x4aa3feffde402889 0x3eaff7ab5a7efbde 0xf9f7fffffe00089f
def z260 : W := mkw 0x99089a043c153890 0x4a037adb5c000000 0x1a06f3ab125e5158 0xf1f3ffdb38000000
def z261 : W := mkw 0x00b4215080420002 0x0020802400400880 0x2489000040000882 0x0804002400000880
def z262 : W := mkw 0xe4b42178b1424982 0x59a5e42d82e829a9 0xedeffe765a23fff7 0xbc37e03fc7f80fff
def z263 : W := mkw 0x0000002000004000 0x0080040082002009 0x002004000820a204 0x00000000c600001f
def z264 : W := mkw 0xe400000831000980 0x5905600900a80120 0xc946fa7612035571 0xb433e01b01f80760
def z265 : W := mkw 0xe1438e0e7aa9b7d9 0xa81b7b5069bfd614 0xdf3ff8dfd650a5fd 0xedfb39f8f99f8f1c
def z266 : W := mkw 0x0041020208002408 0xa000001068020614 0x5d2fd893c640a5fd 0x6de81038f8040f1c
def z267 : W := mkw 0xe30adc0d72ad97dd 0x281b7bc235bfd452 0xb6daefef3835dfaf 0xc5ff29c73f9bc4f3
def z268 : W := mkw 0x020850010004040c 0x2000008234020452 0x34cacfa32825dfaf 0x45ec00073e0044f3
def z269 : W := mkw 0xf90a9e4cfebdfbd3 0x4a9bffffdfbdd000 0xbebef3ef527e5b5c 0xf9f7ffffff9b8000
def z270 : W := mkw 0x180812408c146802 0x428084bfde000000 0x3caed3a3426e5b5c 0x79e4d63ffe000000
def z271 : W := mkw 0xe000000830000180 0x0801600000a80000 0x8000204410000000 0x8013200001980000
def z272 : W := mkw 0xe5b6ad5cf3eb9bd3 0x593ffb6d01fdd9a0 0xefdffa7e52135df3 0xbc37e9ff01fb8fe0
def z273 : W := mkw 0x01028c0442a99251 0x001a1b400115d000 0x0210000800100000 0x000009c000038000
def z274 : W := mkw 0x04b4215081420802 0x5124802d004009a0 0x6dcfda3242035df3 0x3c24c03f00600fe0
def z275 : W := mkw 0x01f5a352ca43b40a 0xa032983469468e94 0xfdbffa97d643bdff 0xfdffd83cf9e78f9c
def z276 : W := mkw 0x014182024a01b408 0xa012181069068614 0x983260879640a13c 0xc1db1818f987871c
def z277 : W := mkw 0x02be715180ee040f 0x202081a634534cd2 0xf7dfdfff7837dfef 0x7dece9e73e7bccf3
def z278 : W := mkw 0x020a500100ac040d 0x2000018234134452 0x925245ef3834c32c 0x41c829c33e1bc473
def z279 : W := mkw 0x99bcbb54bc577892 0x4aa3feffde400880 0x7faffbbb527f5fdf 0xfdf7fffffe600880
def z280 : W := mkw 0x99089a043c157890 0x4a837edbde000000 0x1a2261ab127c431c 0xc1d33fdbfe000000
def z281 : W := mkw 0xe1b6ad5cf2eb93d3 0x083bfb6401fdd880 0xe79dbbdcf5df1ccb 0xff3fffe401fff880
def z282 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0x821021ccb5dc0008 0xc31b3fc0019ff000
def z283 : W := mkw 0x0000000000000000 0x0000000000000000 0xcd2ff896d640a5fd 0xed3b1038c1840f1c
def z284 : W := mkw 0xe4b42178b1424982 0x59a5e42d82e829a9 0x20c0076029af5a02 0x1204e607067870e3
def z285 : W := mkw 0x0000000000000000 0x0000000000000000 0xa4cacfe63825dfaf 0x452c2007061844f3
def z286 : W := mkw 0xe4b42178b1424982 0x59a5e42d82e829a9 0x49253010c7ca2050 0xba13d638c1e43b0c
def z287 : W := mkw 0x80000040b0004882 0x4881e42d82000000 0x2caef3a2526e5b5c 0xf937f63fc6000000
def z288 : W := mkw 0x64b4213801420100 0x1124000000e829a9 0xc1410c54ad81a4a3 0x0608000001fc7fff
def z289 : W := mkw 0xe000000830000180 0x0801600000a80000 0xc104bbd4b5cf1449 0xf73bf60001fc7000
def z290 : W := mkw 0x04b4217081424802 0x51a4842d824029a9 0x2ceb44224a20ebb6 0x0804003fc6000fff
def z291 : W := mkw 0x014182224a01f408 0xa0921c10eb06a61d 0xdd3ffd97ffeca7fd 0xeffb1e38ff87ff1f
def z292 : W := mkw 0x014182024a01b408 0xa012181069068614 0xdd1ff817520005f1 0xacf3083839838f00
def z293 : W := mkw 0x020a502100ac440d 0x20800582b613645b 0xb6facfefbdfdffaf 0x47ec3fc7fe1ff4ff
def z294 : W := mkw 0x020a500100ac040d 0x2000018234134452 0xb6daca6f10115da3 0x04e429c7381b84e0
def z295 : W := mkw 0x99089a64bc157892 0x4a83feffde002009 0x3eaef7abfffefb5c 0xfbfffffffe04701f
def z296 : W := mkw 0x99089a44bc153892 0x4a03faff5c000000 0x3e8ef22b52125950 0xb8f7e9ff38000000
def z297 : W := mkw 0xe1028c2c72a9d3d1 0x089b7f4083bdf009 0xc334bfdcbdffb64d 0xf73bffc0c7fff01f
def z298 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0xc314ba5c10131441 0xb433e9c001fb8000
def z299 : W := mkw 0xe541820a7b01bd88 0xf917781969ae8734 0xdd7ff8f7d640e5fd 0xedfb383bf99f8f7c
def z300 : W := mkw 0x014182024a01b408 0xa012181069068614 0x553d9891c440a4cd 0x6de81820f807881c
def z301 : W := mkw 0xe60a500931ac0d8d 0x7905618b34bb4572 0xbedaefef3a35dfbf 0xc5ff29df3f9bc7f3
def z302 : W := mkw 0x020a500100ac040d 0x2000018234134452 0x36988f8928359e8f 0x45ec09c43e03c093
def z303 : W := mkw 0xfd089a4cbd157992 0x5b87feffdea80120 0xbeeef3ef527e5b7c 0xf9f7ffffff980760
def z304 : W := mkw 0x19089a448c157012 0x02829ef6de000000 0x36ac9389407e1a4c 0x79e4dfe4fe000000
def z305 : W := mkw 0xe5028c0c73a99bd1 0x591f7b4901bdd120 0xcb56fbfeb7df5579 0xf73bffdb01fff760
def z306 : W := mkw 0x01028c0442a99251 0x001a1b400115d000 0x43149b98a5df1449 0x7728dfc00067f000
def z307 : W := mkw 0x00b421708042440a 0x20a08424a2422c99 0xf5bfdf97fdefbfef 0x7fecde24fe67fc9f
def z308 : W := mkw 0x00b4217080424002 0x00a0842482402889 0x61a51710edef3a42 0x3a04d624c664788f
def z309 : W := mkw 0x0000000000000000 0x0000000000000000 0x140ac0831000010c 0x41e0080038000000
def z310 : W := mkw 0x99089a44bc157c9a 0x6a83fefffe020410 0xbebefbaf527edffd 0xfdfffffffe038410
def z311 : W := mkw 0x0000000000000408 0x2000000020020410 0x80100804000084a1 0x0408000000038410
def z312 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x2aa43328427e5a50 0xb817f7ffc6000000
def z313 : W := mkw 0x0000000000000000 0x0000000000000000 0x8010888410000409 0x4528080000038000
def z314 : W := mkw 0xe1028c0c72a997d9 0x281b7b4021bfd410 0xd71efbdfb5df95ed 0xf7fbffc039fff410
def z315 : W := mkw 0x0000000000000408 0x2000000020020410 0x140a4003000081a4 0x00c0000038000410
def z316 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0x43043358a5df1040 0xb213f7c001fc7000
def z317 : W := mkw 0x0000000000000000 0x0000000000000000 0x840ac806100005a1 0x0420000000000400
def z318 : W := mkw 0xe4b42158b1420d8a 0x7925e02d20ea0db0 0xfddffaf75203ddff 0xfdffe83f39fb8ff0
def z319 : W := mkw 0x0000000000000408 0x2000000020020410 0x101000810000800c 0x41c8080038038010
def z320 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0x69c5327042035852 0xb817e03f01f80be0
def z321 : W := mkw 0x0000000000000000 0x0000000000000000 0x65ad9f90ec65becf 0x6d2c1024c604489f
def z322 : W := mkw 0x034bd2034aadb40d 0xa01219927d17c656 0x9a52606f12104130 0x80d329db399b8760
def z323 : W := mkw 0x0108920008053000 0x000218925c000000 0x3eaef3ab52745b5c 0xe9f739fffe000000
def z324 : W := mkw 0x9b4bda47febdfc9f 0xea93ffffff17c656 0xfffffffffe7fffff 0xfdffffffff9fcfff
def z325 : W := mkw 0x0243400342a8840d 0xa01001002117c656 0xc1510c54ac01a4a3 0x04080000019fcfff
def z326 : W := mkw 0x98000844b4104892 0x4a81e66d82000000 0x00000000000a0000 0x1000c60000000000
def z327 : W := mkw 0x0102800042a99001 0x001219000115c000 0xc314bbdcb4551449 0xe53b39c0019fc000
def z328 : W := mkw 0xe34bde0f7aadb7dd 0xa81b7bd27dbfd656 0xffffffffffffffff 0xffffffffffffffff
def z329 : W := mkw 0x024952030804240c 0xa00000927c020656 0x3ceb44234a20ebb6 0x08c4003ffe000fff
def z330 : W := mkw 0xe0000c0c300003d0 0x0809624000a81000 0x00000000018a0000 0x1200c60000603000
def z331 : W := mkw 0x0000000000000000 0x0000000000000000 0xedcffa7652015df3 0xac37203f01980fe0
def z332 : W := mkw 0xe7fff35bfbefbd8f 0xf937f9bf7dffcff6 0xfffffffffe77ffff 0xfdfff9ffffffcfff
def z333 : W := mkw 0x034bd2034aadb40d 0xa01219927d17c656 0x12300589ac74a20c 0x41c819c0fe07c01f
def z334 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0x0000000000020000 0x1000c00000600000
def z335 : W := mkw 0x01f5a372ca43f002 0x80b29c34cb44aa8d 0x6dadbf90efefbedf 0xff3fd63cc7e47b9f
def z336 : W := mkw 0x00b4217080424002 0x00a0842482402889 0x24888f8029af9e8f 0x572cc60406607093
def z337 : W := mkw 0x0100820008013000 0x0002181048000000 0x0824300042400050 0xa8131038c0000000
def z338 : W := mkw 0x99499a46fe15f892 0xca93feffdf048204 0x7faff3bbd67e7b5c 0xf9f7ffffff840b0c
def z339 : W := mkw 0x0041000242008000 0x8010000001048204 0x4101001084002000 0x0000000001840b0c
def z340 : W := mkw 0x98081844b4144892 0x4a81e6ef96000000 0x368ac3ab103e5b0c 0x51e4efc73e000000
def z341 : W := mkw 0x0100800042019000 0x0012180001048000 0x4104301084400040 0xa013100001840000
def z342 : W := mkw 0xe1438e0e7aa9b3d1 0x881b7b5049bdd204 0xcb35bbdcf7df3459 0xff3bfff8c1fffb0c
def z343 : W := mkw 0x0041020208002000 0x8000001048000204 0x0821000042002010 0x08000038c0000b0c
def z344 : W := mkw 0xe0020c0c30a803d1 0x0809634000b95000 0x82108bcc319f1409 0x5728efc0007bf000
def z345 : W := mkw 0x0000000000000000 0x0000000000000000 0x4905301042000050 0xa813003801800b00
def z346 : W := mkw 0xe5f5a35afb43b982 0xd937f83d49ec8ba4 0xedeffa76d6437df3 0xbc37f03fc1fc0fec
def z347 : W := mkw 0x014182024a01b000 0x8012181049048204 0x0020000084402000 0x00001000c004000c
def z348 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xa4caca6610035da3 0x1424e007007804e0
def z349 : W := mkw 0x02be717180ee4007 0x00a085a6965168cb 0x67ed9ff8edfffecf 0x7f2cf7e7c67c78ff
def z350 : W := mkw 0x00b4217080424002 0x00a0842482402889 0x452d9890c5caa4cd 0x7f28d620c064381c
def z351 : W := mkw 0x0008100000040000 0x0000008214000000 0x2280032800345a00 0x000421c706000000
def z352 : W := mkw 0x9b0ada45bcbd7897 0x4a83ffffde114042 0x3eeef7eb7a7f5b5e 0xf9f7fffffe1840e3
def z353 : W := mkw 0x0202400100a80005 0x0000010000114042 0x0040044028010002 0x00000000001840e3
def z354 : W := mkw 0x99008a44bc117892 0x4a83fe7dca000000 0x1c2ef083524a015c 0xf9f3de38f8000000
def z355 : W := mkw 0x0002000000a80001 0x0000010000114000 0x0200034820151000 0x000021c000184000
def z356 : W := mkw 0xe30adc0d72ad93d5 0x081b7bc215bdd042 0xe3d4bffcbdff5e4b 0xf73fffc707fff0e3
def z357 : W := mkw 0x0208500100040004 0x0000008214000042 0x20c0042008204a02 0x00040007060000e3
def z358 : W := mkw 0xe1008c0c720193d0 0x081b7a4001ac9000 0xc114b89495ca0449 0xf73bde0001e7b000
def z359 : W := mkw 0x0000000000000000 0x0000000000000000 0x20c0026000015802 0x00042007001800e0
def z360 : W := mkw 0xe6be7159b1ee0987 0x5925e1af14f949e2 0xefcfff7e7a375ff3 0xbc37e1ff07f84fe3
def z361 : W := mkw 0x020a500100ac0005 0x0000018214114042 0x0200050828340200 0x000001c006004003
def z362 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xcd0ff816520205f1 0xbc33c03801e00f00
def z363 : W := mkw 0x01b4a37088437002 0x00a29c34ca402889 0x7dafff93ffefbfdf 0xffffde3cfe64789f
def z364 : W := mkw 0x00b4217080424002 0x00a0842482402889 0x61810f10adafbe83 0x160cc6040664789f
def z365 : W := mkw 0x030ad20108ad340d 0x200219927c134452 0xbefeffef7a75dfff 0xedff39fffe1bc4f3
def z366 : W := mkw 0x020a500100ac040d 0x2000018234134452 0xa2d00f6c2835dea3 0x040c21c7061bc4f3
def z367 : W := mkw 0x0100800000011000 0x0002180000000000 0x0004b08010400048 0xe133180000000000
def z368 : W := mkw 0xe1028e0c7aa9b3d1 0x081b7b5049bdd000 0xdf3efbdff7df155d 0xfffbfff8f9fff000
def z369 : W := mkw 0x0000020008002000 0x0000001048000000 0x1c2a400342000114 0x08c00038f8000000
def z370 : W := mkw 0xe0020c0c72a883d1 0x0819634001bdd000 0xc3100b5ca59f1401 0x1608e7c001fff000
def z371 : W := mkw 0x0000000000000000 0x0000000000000000 0x0c0ef00252000150 0xa833003800000000
def z372 : W := mkw 0xe5b4a358b9433982 0x5927f83d48e809a0 0xfdeffaf752435dff 0xfdf7f83ff9f80fe0
def z373 : W := mkw 0x0100820008013000 0x0002181048000000 0x102000810040000c 0x41c01800f8000000
def z374 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xe1c10a7400035ca3 0x1404e00701f80fe0
def z375 : W := mkw 0x0000004080004002 0x0080842482000000 0x65ad9b90c46ebecd 0x7d2cd624c604081c
def z376 : W := mkw 0x99499a067e15bc98 0xea137adb7d068614 0x9a12602f12104130 0x80d329db39838700
def z377 : W := mkw 0x0008100000040408 0x2000008234020410 0xb69acbaf1034dfad 0x45ec29c73e038410
def z378 : W := mkw 0x99418a46fe11f892 0xca93fe7dcb048204 0x49253010c64a2050 0xb813d638c1840b0c
def z379 : W := mkw 0x8100880472019090 0x08137a4001048000 0xc314bb9c945e1449 0xf53bffc001878000
def z380 : W := mkw 0xf94b9e4efebdffdb 0xea9bffffffbfd614 0xffbffbfff7fffffd 0xffffffffffffff1c
def z381 : W := mkw 0x184912428c146c0a 0xe28084bffe020614 0x3cab40234220ebb4 0x08c4003ffe000f1c
def z382 : W := mkw 0x6002040800a80341 0x0008010000b95000 0x0000004021810000 0x0200000000787000
def z383 : W := mkw 0x80000040b0000882 0x4801e02d00000000 0xed8ffa3652025df1 0xbc37e03f01800f00
def z384 : W := mkw 0xfdfdbb5eff57fd9a 0xfbb7feffffee8fb4 0xfffffbffd67fffff 0xfdffffffffff8ffc
def z385 : W := mkw 0x19499a064e15f418 0xa2921ed2ff068614 0x12300189847ca20c 0x41c81fc0fe07801c
def z386 : W := mkw 0x64b4211801420100 0x1124000000e809a0 0x0040004000010002 0x00000000007800e0
def z387 : W := mkw 0x00f52172c242c40a 0xa0b08424a346ae9d 0xe5bd9f94edefbeef 0x7f2cd624c7e7ff9f
def z388 : W := mkw 0x00b4217080424002 0x00a0842482402889 0x24ac978069ef1a4e 0x7b24d624c6607083
def z389 : W := mkw 0x024b500342ac840d 0xa01001823517c656 0xf7dbcfffbc35ffaf 0x45ec29c73f9fcfff
def z390 : W := mkw 0x020a500100ac0005 0x0000018214114042 0x36cac7eb38355b0e 0x41e429c73e1840e3
def z391 : W := mkw 0x0000000042008000 0x0010000001048000 0xc110081484000401 0x0408000001878000
def z392 : W := mkw 0xe1438c0e72a997d9 0xa81b7b4021bfd614 0xc315bbdcb5dfb4e9 0xf73bffc001ffff1c
def z393 : W := mkw 0x0041000200000408 0xa000000020020614 0x000100000000a0a0 0x0000000000000f1c
def z394 : W := mkw 0xe1028c0c30a913d1 0x080b7b4000b95000 0x0204b3c831df1048 0xf333ffc000787000
def z395 : W := mkw 0x0000000000000000 0x0000000000000000 0xc1010814000004a1 0x0400000001800f00
def z396 : W := mkw 0xe4f5215af3428d8a 0xf935e02d21ee8fb4 0xeddffa76d603fdf3 0xbc3fe03f01ff8ffc
def z397 : W := mkw 0x0041000242008408 0xa010000021068614 0x001000008400a000 0x000800000007801c
def z398 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0x2ccef26252035952 0xb837e03f007800e0
def z399 : W := mkw 0x98bc3974b4564892 0x4aa1e6ef96402889 0x67ad9fb8edfffecf 0x7f2cf7e7c664789f
def z400 : W := mkw 0x00b4213000420000 0x0020000000402889 0x452d9c90edc1a4cf 0x6f281020c064789f
def z401 : W := mkw 0x9a0a5845b4bc4c9f 0x6a81e7efb6134452 0xb6dacfef383fdfaf 0x55ecefc73e1bc4f3
def z402 : W := mkw 0x0202400100a8040d 0x2000010020134452 0x945accc7380185af 0x45e80800381bc4f3
def z403 : W := mkw 0x8000080430000090 0x0801624000000000 0x02000308001e1000 0x1000e7c000000000
def z404 : W := mkw 0xf90a9c4cf6bddbd3 0x4a9bffef97bdd000 0xe394bbfcb5ff5e49 0xf73fffc707fff000
def z405 : W := mkw 0x1808104084144802 0x428084af96000000 0x2080002000204a00 0x0004000706000000
def z406 : W := mkw 0x6102840842a99341 0x001a190001bdd000 0xc114b8d4b5c10449 0xe73b180001fff000
def z407 : W := mkw 0x80000040b0000882 0x4801e02d00000000 0x2080022000025800 0x1004e00700000000
def z408 : W := mkw 0xfcbc395cb5564992 0x5ba5e6ef96e809a0 0xefcffb7e523f5ff3 0xbc37e7ff07f80fe0
def z409 : W := mkw 0x1808180404144010 0x028006c296000000 0x02000108003c0200 0x000007c006000000
def z410 : W := mkw 0x64b4211801420100 0x1124000000e809a0 0xcd4ff856520105f3 0xac33003801f80fe0
def z411 : W := mkw 0x01b4a170c243d002 0x00b29c248344a889 0xe5bdbf94fdefbecf 0xff3fde24c7e7f89f
def z412 : W := mkw 0x00b4217080424002 0x00a0842482402889 0x24a9070069afba86 0x1a04c624c660789f
def z413 : W := mkw 0x030ad00142ad940d 0x201219823517c452 0xf7deffffbc75dfef 0xe5ff39c73f9fc4f3
def z414 : W := mkw 0x020a500100ac040d 0x2000018234134452 0x36ca476b2835dba6 0x00c421c73e1844f3
def z415 : W := mkw 0x99089a44fe15f892 0x4a93feffdf048000 0xffbefbbfd67e5f5d 0xfdffffffff878000
def z416 : W := mkw 0x98081a44bc146892 0x4a81e6ffde000000 0x3eaa432b423e5b14 0x18c4e7fffe000000
def z417 : W := mkw 0x0000000000000000 0x0000000000000000 0xc104b81410000441 0xa433000001800000
def z418 : W := mkw 0xe5b4a158f3439982 0x5937f82d01ec89a0 0xeddffaf6d6435dfb 0xfd3ff83f01ff8fe0
def z419 : W := mkw 0x0100800042019000 0x0012180001048000 0x0010008084400008 0x4108180000078000
def z420 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0x2ccb4262420359b2 0x1804e03f00780fe0
def z421 : W := mkw 0x0000000000000000 0x0000000000000000 0x452d9b90e5cfb4cd 0x7f28d620c064781c
def z422 : W := mkw 0xe1438e0e7aa9b7d9 0xa81b7b5069bfd614 0x9a12604f12100130 0x80d329d8399b8700
def z423 : W := mkw 0x0002000000a80409 0x2000010020134410 0x961acbcf301595ad 0x45e829c0381bc410
def z424 : W := mkw 0xe1418e0e7a01b3d0 0x881b7a5049ac9204 0x49253010c7ca2050 0xba13d638c1e43b0c
def z425 : W := mkw 0x81008a0438013090 0x08037a5048000000 0x1e2ef38b525e115c 0xf9f3fff8f8000000
def z426 : W := mkw 0x6043040a42a88749 0xa018010021bfd614 0xc1110854a581a4a1 0x0608000001ffff1c
def z427 : W := mkw 0xe000000830000180 0x0801600000a80000 0xcd0ffa56520315f1 0xbc33e03801f80f00
def z428 : W := mkw 0xe5f7af5efbebbfdb 0xf93ffb7d69ffdfb4 0xfffffbfff7dffdff 0xfffffffff9fffffc
def z429 : W := mkw 0x01438e064aa9b659 0xa01a1b506917d614 0x12300189a5dca00c 0x43c81fc0f807f01c
def z430 : W := mkw 0x04b4215081420802 0x5124802d004009a0 0x20c0002000004802 0x00040007000000e0
def z431 : W := mkw 0x00f523728842640a 0xa0a08434ea422e9d 0x7dafdf93efefbfff 0x7fecd63cfe647f9f
def z432 : W := mkw 0x00b4217080424002 0x00a0842482402889 0x61849f90adef1e4b 0x772cd60406647083
def z433 : W := mkw 0x024b520308ac240d 0xa00001927c134656 0xbefbcfef7a35ffbf 0x4dec29fffe1bcfff
def z434 : W := mkw 0x020a500100ac0005 0x0000018214114042 0xa2d08fec38355e0b 0x452c29c7061bc0e3
def z435 : W := mkw 0x99499a46bc157c9a 0xea83fefffe020614 0x3eaff3ab527efbfc 0xf9f7fffffe000f1c
def z436 : W := mkw 0x99089844b4155892 0x4a83feef96000000 0x2284b3a8107e5a48 0xf137ffc706000000
def z437 : W := mkw 0x0000000000000000 0x0000000000000000 0x0c0b4002420001b0 0x0800003800000f00
def z438 : W := mkw 0xe4f5235ab9422d8a 0xf925e03d68ea0fb4 0xfdeffa775203fdf7 0xbcf7e03ff9f80ffc
def z439 : W := mkw 0x0041020208002408 0xa000001068020614 0x102000010000a004 0x00c00000f800001c
def z440 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xe1c4ba7410035c43 0xb437e00701f800e0
def z441 : W := mkw 0xe0b62d7cb0ea43d3 0x08a9e76482f97889 0x67ad9fd8edffbecf 0x7f2cf7e4c67c789f
def z442 : W := mkw 0x00b4217080424002 0x00a0842482402889 0x65ad9c90cc60aecf 0x6d2c1024c604089f
def z443 : W := mkw 0xe20a5c0d30ac07dd 0x280963c234bb5452 0xb6dacfef39bfdfaf 0x57ecefc73e7bf4f3
def z444 : W := mkw 0x020850010004040c 0x2000008234020452 0xb4dacca71820cfaf 0x45ec08073e0384f3
def z445 : W := mkw 0xf90a9e4cbcbd7bd3 0x4a8bffffdeb95000 0x3eaef3eb73ff5b5c 0xfbf7fffffe787000
def z446 : W := mkw 0x190892408c157802 0x42829cbfde000000 0x3caef0a352604b5c 0xe9f7183ffe000000
def z447 : W := mkw 0xe000000830000180 0x0801600000a80000 0x0000024000031000 0x1000e00000780000
def z448 : W := mkw 0xe4b62d5cb1ea0bd3 0x592de36d00f959a0 0xefcffb7e739f5df3 0xbe37e7ff01f87fe0
def z449 : W := mkw 0x00020c0400a80251 0x0008034000115000 0x02000108219c0000 0x020007c000007000
def z450 : W := mkw 0x04b4215081420802 0x5124802d004009a0 0xedcff83652004df3 0xac37003f01800fe0
def z451 : W := mkw 0x00b4217080424002 0x00a0842482402889 0xedafff96ffefbfff 0xff3fd63cc7e47f9f
def z452 : W := mkw 0x00b4217080424002 0x00a0842482402889 0x20a00780adefba0e 0x530cd604c664709f
def z453 : W := mkw 0x020a500100ac040d 0x2000018234134452 0xffdfffff7a35dfff 0xedff29ff3f9bcff3
def z454 : W := mkw 0x020a500100ac040d 0x2000018234134452 0x32d007e92835da0e 0x41cc29c73e1bc0f3
def z455 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0xffaffbbf527e5ffd 0xfdf7ffffff800f00
def z456 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x32a003a9007e5a0c 0x51c4ffc7fe000000
def z457 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0xcf1ffbdef7df15f9 0xff3bfff801ffff00
def z458 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0x021003c8a5df1008 0x5308ffc0007ff000
def z459 : W := mkw 0x00b4215080420002 0x0020802400400880 0x65ad9a90c443bccf 0x7d2cd024c064089c
def z460 : W := mkw 0xe541820a7b01bd88 0xf917781969ae8734 0x9852606712004130 0x80d3281b399b8760
def z461 : W := mkw 0x0000000000000408 0x2000000020020410 0xb4dacae71001ddaf 0x45ec2807381b84f0
def z462 : W := mkw 0xe5f5a35afb43b982 0xd937f83d49ec8ba4 0x49253010c6422050 0xb813d038c1e40b0c
def z463 : W := mkw 0x81008240b8013882 0x4803f83d48000000 0x3caef2a35242595c 0xf9f7f83ff8000000
def z464 : W := mkw 0x64f5211a43428508 0xb134000021ee8fb4 0xc15108548401a4a3 0x0408000001ff8ffc
def z465 : W := mkw 0xe100800872019180 0x0813780001ac8000 0xc114bad494431449 0xf53bf80001ff8000
def z466 : W := mkw 0x04f5235289422c0a 0xf124803d68420fb4 0x3ceb40234200e9b6 0x08c4003ff8000ffc
def z467 : W := mkw 0x01f5a372ca43f40a 0xa0b29c34eb46ae9d 0x75bd9f91edefbecf 0x7fecde24fe67f89f
def z468 : W := mkw 0x00b4217080424002 0x00a0842482402889 0x658d9f1069af1ec3 0x3e24c62406607883
def z469 : W := mkw 0x034bd2034aadb40d 0xa01219927d17c656 0xb6facfefbc75ffaf 0x45ec39c7fe1fc4ff
def z470 : W := mkw 0x020a500100ac0005 0x0000018214114042 0xa6cacf6e38355fa3 0x042421c7061844e3
def z471 : W := mkw 0x99499a46fe15fc9a 0xea93feffff068614 0x3ebef3abd67efb5c 0xf9fffffffe07801c
def z472 : W := mkw 0x98081844b4144892 0x4a81e6ef96000000 0x2e8ef32a523e5b50 0xb837e7ff06000000
def z473 : W := mkw 0xe1438e0e7aa9b7d9 0xa81b7b5069bfd614 0xd334bbddb5dfb44d 0xf7fbffc0f9fff01c
def z474 : W := mkw 0xe0020c0c30a803d1 0x0809634000b95000 0xc304bb5c319f1441 0xb633e7c001f87000
def z475 : W := mkw 0xe4b42178b1424982 0x59a5e42d82e829a9 0x65ed9ff0edeffecf 0x7f2cf627c67c78ff
def z476 : W := mkw 0x0000002000004000 0x0080040082002009 0x452d9d90edeca6cd 0x6f281620c604781f
def z477 : W := mkw 0xe6be7159b1ee0d8f 0x7925e1af34fb4df2 0xb6dacfef3837dfaf 0x55ece9c73e7bc4f3
def z478 : W := mkw 0x020a500100ac040d 0x2000018234134452 0x961acd8f383487ad 0x45e809c03e03c413
def z479 : W := mkw 0xfdbcbb5cbd577992 0x5ba7feffdee809a0 0x3eeef3eb527f5b5e 0xf9f7fffffe7800e0
def z480 : W := mkw 0x19089a040c157010 0x02821ed2de000000 0x1e2ef18b527c035c 0xe9f31ff8fe000000
def z481 : W := mkw 0xe5b6ad5cf3eb9bd3 0x593ffb6d01fdd9a0 0xe3d4bbfcb5df5c4b 0xf73fffc701fff0e0
def z482 : W := mkw 0x01028c0442a99251 0x001a1b400115d000 0xc314b99cb5dc0449 0xe73b1fc00187f000
def z483 : W := mkw 0x00bc317080464002 0x00a084a696402889 0x77afdfbbfdffffcf 0x7fecffe7fe64789f
def z484 : W := mkw 0x00b4217080424002 0x00a0842482402889 0x41251c10edcba4c3 0x3e08d620c064789f
def z485 : W := mkw 0x014992024a05b408 0xa01218927d068614 0xffbffbbfd674fffd 0xedff39ffff878f1c
def z486 : W := mkw 0x014182024a01b408 0xa012181069068614 0xc9353814c640a4f1 0xac1b1038c1878f1c
def z487 : W := mkw 0x0000000000000000 0x0000000000000000 0x0200838810141008 0x412029c000000000
def z488 : W := mkw 0xe10a9c0c72ad93d1 0x081b7bc215bdd000 0xf79efbffb5ff5f4d 0xf7ffffc73ffff000
def z489 : W := mkw 0x0008100000040000 0x0000008214000000 0x348a402300204b04 0x00c400073e000000
def z490 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0xc1143854a5cb0441 0xb61bd60001fff000
def z491 : W := mkw 0x0000000000000000 0x0000000000000000 0x248ac22210005900 0x0024200700000000
def z492 : W := mkw 0xe4bc3158b1460982 0x5925e0af14e809a0 0xffcffbff52375fff 0xfdf7e9ff3ff80fe0
def z493 : W := mkw 0x0008100000040000 0x0000008214000000 0x120001890034020c 0x41c009c03e000000
def z494 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xc9453854420304f3 0xbc13c03801f80fe0
def z495 : W := mkw 0x0000004080004002 0x0080842482000000 0x24ac9f80686f9ecf 0x7d2cd624c6004093
def z496 : W := mkw 0x9b0ada053cbd3c9d 0x6a037bdb7c134452 0x9a52606f12104130 0x80d329db381b8460
def z497 : W := mkw 0x0100820008013408 0x2002181068020410 0x9c3ef887524085fd 0xedfb1838f8038410
def z498 : W := mkw 0x9a0a5845b4bc4897 0x4a81e7ef96114042 0x22c00768283f5a02 0x1004e7c7061840e3
def z499 : W := mkw 0x8102880430a91091 0x08037b4000114000 0x8214bbcc305f1449 0xf53bffc0001bc000
def z500 : W := mkw 0xfb0ade4dfebdffdf 0x6a9bffffffbfd452 0xfffeffffffffdfff 0xfffffffffffff4f3
def z501 : W := mkw 0x1a0852418c146c0e 0x628084bffe020452 0x3cea44234a20cbb6 0x08c4003ffe0004f3
def z502 : W := mkw 0x6000040842008340 0x0018000001ac9000 0x4100001085800000 0x0200000001e43000
def z503 : W := mkw 0x80000040b0000882 0x4801e02d00000000 0xaccefa6652035df3 0xbc37e03f001804e0
def z504 : W := mkw 0xffbefb5dbdff7d9f 0x7ba7fffffefb4df2 0xffffffff7a7fdfff 0xfdfffffffffbcff3
def z505 : W := mkw 0x1b0ada050cbd741d 0x22821fd2fe134452 0x12300589287c820c 0x41c81fc0fe03c013
def z506 : W := mkw 0x64b4211801420100 0x1124000000e809a0 0x4101001000000000 0x0000000001e00b00
def z507 : W := mkw 0x02b6617180ea440f 0x20a08524a2536cdb 0xe5fd9fd4edefbeef 0x7f2cd624c67ffcff
def z508 : W := mkw 0x00b4217080424002 0x00a0842482402889 0x65ad9390c5ee3a4c 0x7b24d624c664380c
def z509 : W := mkw 0x0343c2034aa9b40d 0xa01219106917c656 0xdd7ffcd7fe41a5ff 0xedfb1838f99fcfff
def z510 : W := mkw 0x014182024a01b000 0x8012181049048204 0x5d2ff093d640215c 0xe9f31838f9840b0c
def z511 : W := mkw 0x0002000000a80001 0x0000010000114000 0x8010084420010401 0x04080000001bc000
def z512 : W := mkw 0xe302cc0d72a997dd 0x281b7b4021bfd452 0xc354bfdcbddf94eb 0xf73bffc001fff4f3
def z513 : W := mkw 0x020040010000040c 0x2000000020020452 0x00400400080080a2 0x00000000000004f3
def z514 : W := mkw 0xe1008c0c720193d0 0x081b7a4001ac9000 0x4304b39895de1048 0xf333ffc001e43000
def z515 : W := mkw 0x0000000000000000 0x0000000000000000 0x80400844000104a3 0x04000000001804e0
def z516 : W := mkw 0xe6b66159b1ea0d8f 0x7925e12d20fb4df2 0xeddffe767a03ddf3 0xbc3fe03f01fbcff3
def z517 : W := mkw 0x0202400100a8040d 0x2000010020134452 0x0010040028008000 0x000800000003c013
def z518 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0x6d8ff23252025950 0xb837e03f01e00b00
def z519 : W := mkw 0x99b4ab74bc537892 0x4aa3fe7dca402889 0x6dadbf90efefbedf 0xff3fd63cc664789f
def z520 : W := mkw 0x00b4213000420000 0x0020000000402889 0x65898f90ada5be8f 0x472c00040664789f
def z521 : W := mkw 0x99418a46fe11fc9a 0xea93fe7deb068614 0xdd3ff897d64aa5fd 0xfdfbde38f9878f1c
def z522 : W := mkw 0x0041000242008408 0xa010000021068614 0xd51bc8979400a5ad 0x45e8080039878f1c
def z523 : W := mkw 0x8100880430011090 0x08037a4000000000 0x00043000004a0040 0xb013d60000000000
def z524 : W := mkw 0xf9028e4cfeb9fbd3 0x4a9bff7dcbbdd000 0xcb34bbdcf7df1459 0xff3bfff8c1fff000
def z525 : W := mkw 0x180002408c106802 0x4280843dca000000 0x0820000042000010 0x08000038c0000000
def z526 : W := mkw 0x6002040842a88341 0x0018010001bdd000 0xc3108bdcb5951409 0x472829c001fff000
def z527 : W := mkw 0x80000040b0000882 0x4801e02d00000000 0x0804300042020050 0xb813c03800000000
def z528 : W := mkw 0xfdb4ab5cbd537992 0x5ba7fe7dcae809a0 0xedeffa76524b5df3 0xbc37f63fc1f80fe0
def z529 : W := mkw 0x19008a040c117010 0x02821e50ca000000 0x0020000000480000 0x00001600c0000000
def z530 : W := mkw 0x64b4211801420100 0x1124000000e809a0 0xe5cbca7610015da3 0x0424200701f80fe0
def z531 : W := mkw 0x00b6217080ea4003 0x00a0852482516889 0xe7bd9fdcfdffbecf 0x7f2cffe4c67ff89f
def z532 : W := mkw 0x00b4217080424002 0x00a0842482402889 0x65ad1410cdeaaac6 0x3a04d624c664389f
def z533 : W := mkw 0x014382024aa9b409 0xa01219106917c614 0xdf3ffbdff655b5fd 0xedfb39f8f99fcf1c
def z534 : W := mkw 0x014182024a01b408 0xa012181069068614 0x5d2f7013c640a1f4 0xa8d31038f9840f1c
def z535 : W := mkw 0x990a9a44bcbd7893 0x4a83ffffde114000 0xbebefbef727f5f5d 0xfdfffffffe1bc000
def z536 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x3cae7023426a4b54 0xb8d7d63ffe000000
def z537 : W := mkw 0x0000000000000000 0x0000000000000000 0x80008a4410011401 0x0420200000180000
def z538 : W := mkw 0xe4b62158b1ea0983 0x5925e12d00f949a0 0xefdffbfe72175dfb 0xfd3fe9ff01fbcfe0
def z539 : W := mkw 0x0002000000a80001 0x0000010000114000 0x0210018820140008 0x410809c00003c000
def z540 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0x6dcf7032420249f2 0xb817c03f01e00fe0
def z541 : W := mkw 0x0000000000000000 0x0000000000000000 0x658c9f90adef9ecf 0x772cd60406647093
def z542 : W := mkw 0xe30adc0d72ad97dd 0x281b7bc235bfd452 0x9252606f10104120 0x80d329c3399b8460
def z543 : W := mkw 0x0100800042019408 0x2012180021068410 0xd51ef897944085ed 0xe5fb180039878410
def z544 : W := mkw 0xe20a5c0d30ac03d5 0x080963c214b95042 0x22c0076829bf5a02 0x1204e7c7067870e3
def z545 : W := mkw 0x8108980430051090 0x08037ac214000000 0x368ef3ab107e5b4c 0xf1f7ffc73e000000
def z546 : W := mkw 0x6202440942a8874d 0x2018010021bfd452 0xc1500c54ad8184a3 0x0608000001fff4f3
def z547 : W := mkw 0xe000000830000180 0x0801600000a80000 0xe5cefa7610035de3 0xb437e00701f804e0
def z548 : W := mkw 0xe7befd5df3ef9fdf 0x793ffbef35ffddf2 0xffdfffffffffdfff 0xffffffff3ffffff3
def z549 : W := mkw 0x030adc0542ad965d 0x201a1bc23517d452 0x12100589adfc820c 0x43c81fc03e07f013
def z550 : W := mkw 0x04b4215081420802 0x5124802d004009a0 0x0801000042000010 0x0800003800000b00
def z551 : W := mkw 0x02bc71718046440e 0x20a084a6b6422cdb 0x75efdfb3edefffef 0x7fecd627fe647cff
def z552 : W := mkw 0x00b4217080424002 0x00a0842482402889 0x41259b90e5cf3449 0x7f28d620c064780c
def z553 : W := mkw 0x0349d2034a05b40c 0xa01218927d068656 0xfdfffcb7de60efff 0xedff183fff878fff
def z554 : W := mkw 0x014182024a01b000 0x8012181049048204 0xc935b894d6402459 0xed3b1838c1878b0c
def z555 : W := mkw 0x9b08da45bc157c9e 0x6a83fefffe020452 0x3eeef7ab5a7edbfe 0xf9f7fffffe0004f3
def z556 : W := mkw 0x99008a44bc117892 0x4a83fe7dca000000 0x0a24b388525e1058 0xf933fff8c0000000
def z557 : W := mkw 0x0000000000000000 0x0000000000000000 0x24ca4022000049a2 0x00040007000004e0
def z558 : W := mkw 0xe6bc7159b1460d8e 0x7925e0af34ea0df2 0xfdcffe775a23dff7 0xbcf7e03f3ff80ff3
def z559 : W := mkw 0x020850010004040c 0x2000008234020452 0x1000040108208204 0x00c000003e000013
def z560 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xc905ba5452031451 0xbc33e03801f80b00
def z561 : W := mkw 0xe1b4ad7cf243d3d2 0x08bbfe6483ecb889 0x65adbf90edefbecf 0xff3fd624c7e4789f
def z562 : W := mkw 0x00b4217080424002 0x00a0842482402889 0x24a98f806825be8f 0x4d2c0024c600489f
def z563 : W := mkw 0xe1418e0e7a01b7d8 0xa81b7a5069ae9614 0xdd3ff897d7caa5fd 0xfffbde38f9e7bf1c
def z564 : W := mkw 0x0041020208002408 0xa000001068020614 0x9c3bc8875200a5bd 0x4de80838f8038f1c
def z565 : W := mkw 0xf9089e4cfe15fbd2 0x4a9bfeffdfac9000 0x7faef3bbd7fe5b5c 0xfbf7ffffffe43000
def z566 : W := mkw 0x180812408c146802 0x428084bfde000000 0x3eaac3ab52345b1c 0x49e429fffe000000
def z567 : W := mkw 0xe000000830000180 0x0801600000a80000 0x4104301000020040 0xb013c00001e00000
def z568 : W := mkw 0xe5b4ad5cf3439bd2 0x593ffa6d01ec99a0 0xedcffa76d7cb5df3 0xbe37f63f01fc3fe0
def z569 : W := mkw 0x01008c0442019250 0x001a1a4001049000 0x0000000085c80000 0x0200160000043000
def z570 : W := mkw 0x04b4215081420802 0x5124802d004009a0 0xaccbca6652015db3 0x0c24203f00180fe0
def z571 : W := mkw 0x00b4217080424002 0x00a0842482402889 0xe5efdff6fdefffef 0x7f2cf627c67c7cff
def z572 : W := mkw 0x00b4217080424002 0x00a0842482402889 0x41251590edeea24c 0x7b08d620c664781f
def z573 : W := mkw 0x014182024a01b408 0xa012181069068614 0xfdfffaf7d641fdff 0xedff383ff99f8ffc
def z574 : W := mkw 0x014182024a01b408 0xa012181069068614 0x59353091c640a05c 0xe9db1838f9878b1c
def z575 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0xbeeefbef527f5fff 0xfdf7fffffe1804e0
def z576 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x1a243189427e025c 0xf9d3dff8fe000000
def z577 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0xe7defbfeb5df5deb 0xf73fffc701fff4e0
def z578 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0x43143198a5de0048 0xf31bdfc001e7f000
def z579 : W := mkw 0x00b4215080420002 0x0020802400400880 0x658d9f9068279ecf 0x7d2cc02406604893
def z580 : W := mkw 0xe60a500931ac0d8d 0x7905618b34bb4572 0x9a52606f12104130 0x80d329db399b8760
def z581 : W := mkw 0x0000000000000408 0x2000000020020410 0xdd1ff897520085fd 0xedfb083839838f10
def z582 : W := mkw 0xe6be7159b1ee0987 0x5925e1af14f949e2 0x22c0076828375a02 0x1004e1c7067840e3
def z583 : W := mkw 0x80081040b0040882 0x4801e0af14000000 0x3e8ef3ab52365b5c 0xf9f7e9ff3e000000
def z584 : W := mkw 0x66b6611901ea050d 0x3124010020fb4df2 0xc1510c54280184a3 0x0408000001fbcff3
def z585 : W := mkw 0xe002000830a80181 0x0801610000b94000 0xc314bbdc30171449 0xf53be9c001fbc000
def z586 : W := mkw 0x06bc715181460c0e 0x712480af34420df2 0x3ccb44234a20cbb6 0x08c4003f3e000ff3
def z587 : W := mkw 0x02be717180ee440f 0x20a085a6b6536cdb 0x77bd9f99edffbecf 0x7fecdfe4fe67f89f
def z588 : W := mkw 0x00b4217080424002 0x00a0842482402889 0x65ad9a10c5cb3cc3 0x3e24d624c064388c
def z589 : W := mkw 0x034bd2034aadb40d 0xa01219927d17c656 0xdf3ffd9ffe74a7fd 0xedfb19f8ff87cf1f
def z590 : W := mkw 0x014182024a01b000 0x8012181049048204 0xcd2ff816d64025f1 0xac331038c1840f0c
def z591 : W := mkw 0x9b0ada45bcbd7c9f 0x6a83fffffe134452 0x3ebef7ab7a7edb5c 0xf9fffffffe03c013
def z592 : W := mkw 0x99008a44bc117892 0x4a83fe7dca000000 0x2caef222524a5950 0xb837f63fc0000000
def z593 : W := mkw 0xe30adc0d72ad97dd 0x281b7bc235bfd452 0xd314bfddbdff964d 0xf7fbffc03ffff013
def z594 : W := mkw 0xe1008c0c720193d0 0x081b7a4001ac9000 0xc104ba5495cb1441 0xb633f60001fc3000
def z595 : W := mkw 0xe4b42178b1424982 0x59a5e42d82e829a9 0x6dadbf90efefbedf 0xff3fd63cc7e47b9f
def z596 : W := mkw 0x0000002000004000 0x0080040082002009 0x24a88f80adedbe8f 0x472c1604c604709f
def z597 : W := mkw 0xe5f5a35afb43bd8a 0xf937f83d69ee8fb4 0xdd3ff897d642a5fd 0xfdfbd838f9e78f1c
def z598 : W := mkw 0x014182024a01b408 0xa012181069068614 0x943ac8879440a5ad 0x45e81800f807841c
def z599 : W := mkw 0xfdbcbb5cbd577992 0x5ba7feffdee809a0 0x7faff3bb527e5b5c 0xf9f7ffffffe00b00
def z600 : W := mkw 0x19089a040c157010 0x02821ed2de000000 0x36aac3ab107c5b0c 0x41e43fc7fe000000
def z601 : W := mkw 0xe5b6ad5cf3eb9bd3 0x593ffb6d01fdd9a0 0xcb15bbdcf7df1459 0xff3bfff801fffb00
def z602 : W := mkw 0x01028c0442a99251 0x001a1b400115d000 0x82108bccb5dd1409 0x47283fc0001ff000
def z603 : W := mkw 0x81b4a974b0435092 0x08a3fe6482402889 0x67adbf98fdffbecf 0xff3fffe4c664789f
def z604 : W := mkw 0x00b4217080424002 0x00a0842482402889 0x65a90c10eda1ae87 0x0e0c0024c664789f
def z605 : W := mkw 0x81418a067a01b498 0xa8137a5069068614 0xdf3ffb9fd65eb5fd 0xfdfbfff8f9878f1c
def z606 : W := mkw 0x004102024a00a408 0xa010001069068614 0xdd3b4817c600a5b5 0x0cc80038f9878f1c
def z607 : W := mkw 0x830ad80530ad149d 0x28037bc234134452 0xb6deffef387fdfef 0xf5ffffc73e1bc4f3
def z608 : W := mkw 0x020a500100ac040d 0x2000018234134452 0xb4da4c672821cfa7 0x04cc00073e1bc4f3
def z609 : W := mkw 0x8000000030000080 0x0801600000000000 0x0004b20010021040 0xb033e00000000000
def z610 : W := mkw 0xe5b4a95cb1431992 0x5927fa6d00e809a0 0xefcffbfe525f5dfb 0xfd37ffff01f80fe0
def z611 : W := mkw 0x0100880400011010 0x00021a4000000000 0x02000188005c0008 0x41001fc000000000
def z612 : W := mkw 0x64b4215881420902 0x5124802d00e809a0 0xedcb487642014db3 0x0c04003f01f80fe0
def z613 : W := mkw 0x0000004080004002 0x0080842482000000 0x65ac9b90e5ef1e4d 0x7f2cd624c6647000
def z614 : W := mkw 0xf90a9e0c7ebdbbd1 0x4a1b7bdb5dbdd000 0x9a12606f12104110 0x80d329db399b8000
def z615 : W := mkw 0x010082004a01b000 0x0012181049048000 0xdd3ef897d640055d 0xedfb1838f9878000
def z616 : W := mkw 0xf80a1c4cb4bc4bd3 0x4a89e7ef96b95000 0x2280036821bf5a00 0x1204e7c706787000
def z617 : W := mkw 0x000a100000ac0001 0x0000018214114000 0xb69acbef30355f0d 0x45ec29c73e1bc000
def z618 : W := mkw 0xf9008e4cfe11fbd2 0x4a9bfe7dcbac9000 0x49243010c7ca0050 0xba13d638c1e43000
def z619 : W := mkw 0xe0000048b0000982 0x4801e02d00a80000 0xed8efa7652035d51 0xbc37e03f01f80000
def z620 : W := mkw 0xfdbebf5cfffffbd3 0x5bbfffffdffdd9a0 0xfffffbfff7ff5fff 0xffffffffffffffe0
def z621 : W := mkw 0x04b4211001420000 0x11240000004009a0 0x00410000000000a2 0x0000000000000fe0
def z622 : W := mkw 0x190a9e044ebdf251 0x029a1fd2df15d000 0x12300189a5fc020c 0x43c81fc0fe07f000
def z623 : W := mkw 0x18bc33708c566802 0x42a084bfde402889 0x7dafdfb3efefffdf 0x7fecd63ffe64789f
def z624 : W := mkw 0x00b4213000420000 0x0020000000402889 0x41059f90adcfb4cb 0x7728d6000064789f
def z625 : W := mkw 0x19499242ce15fc0a 0xe2929cbfff068614 0xfdbff8b7d660effd 0xedff183fff878f1c
def z626 : W := mkw 0x0141800242019408 0xa012180021068614 0xc115b8949440a4e9 0xe53b180001878f1c
def z627 : W := mkw 0x1a0a52418cbc6c0f 0x628085bffe134452 0xbefacfef7a35dfbf 0x4dec29fffe1bc4f3
def z628 : W := mkw 0x0202400100a8040d 0x2000010020134452 0x82508fcc381594ab 0x452829c0001bc4f3
def z629 : W := mkw 0x0000004080000802 0x4000802d00000000 0x2c8a402242004910 0x0804003f00000000
def z630 : W := mkw 0xfcbc3358bd566982 0x5ba5e4bfdee809a0 0xfdeffa7752235ff7 0xbcf7e03ffff80fe0
def z631 : W := mkw 0x180812000c146000 0x02800492de000000 0x1020000100200204 0x00c00000fe000000
def z632 : W := mkw 0xe4b4211831420180 0x1925600000e809a0 0xc145ba54100314e3 0xb433e00001f80fe0
def z633 : W := mkw 0x60b62578c2eac343 0x00b8852483fdf889 0xe5bd9fd4edefbecf 0x7f2cd624c7fff89f
def z634 : W := mkw 0x00b4217080424002 0x00a0842482402889 0x24ad9780486ebace 0x7924d624c600089f
def z635 : W := mkw 0x6143860a4aa9b749 0xa01a191069bfd614 0xdd3ff8d7f7c1a5fd 0xeffb1838f9ffff1c
def z636 : W := mkw 0x0141820208013408 0xa002181068020614 0x1c2ff0835240a1fc 0xe9f31838f8000f1c
def z637 : W := mkw 0x620a540942ac874d 0x2018018235bfd452 0xf7dacfffbdb5dfaf 0x47ec29c73ffff4f3
def z638 : W := mkw 0x020850010004040c 0x2000008234020452 0x36cac7ab1834dbae 0x41e429c73e0004f3
def z639 : W := mkw 0x6000000800000100 0x0000000000a80000 0xc100085400010401 0x0400000001f80000
def z640 : W := mkw 0xe4b62558f3ea8bc3 0x593de12d01fdd9a0 0xeddffa76f7835df3 0xbe3fe03f01ffffe0
def z641 : W := mkw 0x0002040042a88241 0x001801000115d000 0x00100000a5800000 0x020800000007f000
def z642 : W := mkw 0x84b42150b1420882 0x5925e02d004009a0 0x2ccff222520259f2 0xb837e03f00000fe0
def z643 : W := mkw 0x80b42170b0424882 0x48a1e42d82402889 0x6dafffb2ffefffdf 0xff3ff63fc664789f
def z644 : W := mkw 0x00b4213000424000 0x00a0040082402889 0x41210d90adeda68f 0x47081600c664789f
def z645 : W := mkw 0x81418242fa01bc8a 0xe813f83d69068614 0xfdbffab7d642fdfd 0xfdfff83ff9878f1c
def z646 : W := mkw 0x014182024a01b408 0xa012181069068614 0xd13108958440a4ad 0x45c81800f9878f1c
def z647 : W := mkw 0x820a5041b0ac0c8f 0x6801e1af34134452 0xbedeffef7a37dfff 0xfdffe9ff3e1bc4f3
def z648 : W := mkw 0x020a500100ac040d 0x2000018234134452 0x92500dcd283586af 0x45c809c03e1bc4f3
def z649 : W := mkw 0xe1028c4cf2a99bd3 0x481bfb6d01bdd000 0xef9efbfef7df5d59 0xff3fffff01fff000
def z650 : W := mkw 0x61028c0c42a99351 0x001a1b4001bdd000 0xc31009dca5dd0409 0x47081fc001fff000
def z651 : W := mkw 0x00b4215080424002 0x00a0842482400880 0x65ad9b90406f1ecf 0x7d24d624c6600880
def z652 : W := mkw 0xfd089a0c3d153990 0x5b077adb5ca80120 0x9a42606f12104130 0x80d329db39980760
def z653 : W := mkw 0x0100820008013000 0x0002181048000000 0xdd2ff897524005fd 0xedf31838f9800f00
def z654 : W := mkw 0xfcbc395cb5564992 0x5ba5e6ef96e809a0 0x22c00368003f5a02 0x1004e7c7067800e0
def z655 : W := mkw 0x0008100000040000 0x0000008214000000 0xb6cacbef10355faf 0x45e429c73e1804e0
def z656 : W := mkw 0xfdb4ab5cbd537992 0x5ba7fe7dcae809a0 0x49253010424a0050 0xb813d638c1e00b00
def z657 : W := mkw 0xe100880c30011190 0x08037a4000a80000 0xc304bbdc105f1449 0xf533ffc001f80000
def z658 : W := mkw 0x1cbc33508d566802 0x53a484bfde4009a0 0x3ceb402342204bb6 0x08c4003ffe000fe0
def z659 : W := mkw 0x19bcbb748c577012 0x02a29ef6de402889 0x77ad9f99edffbecf 0x7fecdfe4fe64789f
def z660 : W := mkw 0x00b4217080420002 0x0020802400402889 0x658d9e10ed83bcc3 0x3e2cc0240064789f
def z661 : W := mkw 0x19499a064e15f418 0xa2921ed2ff068614 0xdf3ff99fd67ca7fd 0xedfb1ff8ff878f1c
def z662 : W := mkw 0x0041000242008408 0xa010000021068614 0xcd1ff816d600a5f1 0xac3b003801878f1c
def z663 : W := mkw 0x1b0ada050cbd741d 0x22821fd2fe134452 0xb6facfef387ddfaf 0x45ec3fc7fe1bc4f3
def z664 : W := mkw 0x0202400100a8040d 0x2000010020134452 0xa4dace663801dda3 0x042c2007001bc4f3
def z665 : W := mkw 0xf90a9e0c7ebdf3d1 0x0a9b7fd2dfbdd000 0xd334bbddb5ff164d 0xf7fbffc0fffff000
def z666 : W := mkw 0xe002040872a883c1 0x0819610001bdd000 0xc114ba54b5831441 0xb63be00001fff000
def z667 : W := mkw 0x64b4217881424102 0x11a4842482e829a9 0xe5ed9fd4edefbeef 0x7f2cd624c7fc7fff
def z668 : W := mkw 0x0000006080004002 0x0080842482002009 0x24ac9780edeeba4c 0x7b2cd624c604701f
def z669 : W := mkw 0x65f5a31a4b43b508 0xb136181069ee8fb4 0xdd7ff8d7d641a5ff 0xedfb1838f9ff8ffc
def z670 : W := mkw 0x014182024a01b408 0xa012181069068614 0x1c3ef083d640a15c 0xe9fb1838f807801c
def z671 : W := mkw 0x66be711901ee050d 0x3124018234fb4df2 0xf7dbcfff3835dfaf 0x45ec29c73ffbcff3
def z672 : W := mkw 0x020a500100ac040d 0x2000018234134452 0x369ac7ab3834db0c 0x41ec29c73e03c013
def z673 : W := mkw 0xe5b6ad1c73eb93d1 0x193f7b4001fdd9a0 0xc355bbdcb5df14eb 0xf73bffc001ffffe0
def z674 : W := mkw 0x81028c0472a992d1 0x081b7b400115d000 0x0214b388b5de1048 0xf33bffc00007f000
def z675 : W := mkw 0xe0b42178b0424182 0x08a1e42482e82889 0xe5adbfd4fdefbecf 0xff3ff624c7fc789f
def z676 : W := mkw 0x00b4217080424002 0x00a0842482402889 0x24a90580edecaa8e 0x4b0c1624c604789f
def z677 : W := mkw 0xe141820a7a01b588 0xa813781069ae8614 0xdd3ffad7d643b5fd 0xfdfbf838f9ff8f1c
def z678 : W := mkw 0x014182024a01b408 0xa012181069068614 0x1c3b4083c640a1bc 0x49c81838f8078f1c
def z679 : W := mkw 0xe20a500930ac058d 0x2801618234bb4452 0xf7deffff3837dfef 0xf5ffe9c73ffbc4f3
def z680 : W := mkw 0x020a500100ac040d 0x2000018234134452 0x36da45ab2834cbae 0x41cc09c73e03c4f3
def z681 : W := mkw 0xf9089a4cbc157992 0x4a83feffdea80000 0xffaefbff527f5f5d 0xfdf7fffffff80000
def z682 : W := mkw 0x19089a448c157812 0x42829effde000000 0x3eaa41ab427c4b1c 0x49c41ffffe000000
def z683 : W := mkw 0x00b4215080420002 0x0020802400400880 0x658d9b90e5cf1ccb 0x7f2cd62400647880
def z684 : W := mkw 0xe5028c0c73a99bd1 0x591f7b4901bdd120 0x8a52606e12104130 0x801329db019b8760
def z685 : W := mkw 0x0100800042019000 0x0012180001048000 0xcd1ff896d64005f9 0xed3b183801878f00
def z686 : W := mkw 0xe4b62d5cb1ea0bd3 0x592de36d00f959a0 0x22c00368219f5802 0x1204e7c7007870e0
def z687 : W := mkw 0x0002000000a80001 0x0000010000114000 0xa6dacbee30155dab 0x452c29c7001bc4e0
def z688 : W := mkw 0xe5b4ad5cf3439bd2 0x593ffa6d01ec99a0 0x49053010c7ca0050 0xba13d63801e43b00
def z689 : W := mkw 0x81008844b0011892 0x4803fa6d00000000 0x2e8ef3aa525e5958 0xf937ffff00000000
def z690 : W := mkw 0x64b6251843ea8341 0x113c010001fdd9a0 0xc1510854a58104a3 0x0608000001ffffe0
def z691 : W := mkw 0x01b6ad74c2ebd253 0x00ba9f648355f889 0x67bd9f98edffbecf 0x7f2cdfe4c667f89f
def z692 : W := mkw 0x00b4217080424002 0x00a0842482402889 0x65ad9e104823bec7 0x3c24c024c660089f
def z693 : W := mkw 0x01438e064aa9b659 0xa01a1b506917d614 0xdf3ff99ff7dca5fd 0xeffb1ff8f987ff1c
def z694 : W := mkw 0x0041020208002408 0xa000001068020614 0xdd2ff8175200a5f5 0xacf30038f9800f1c
def z695 : W := mkw 0x030adc0542ad965d 0x201a1bc23517d452 0xb6dacfefbdfddfaf 0x47ec3fc73e1ff4f3
def z696 : W := mkw 0x020850010004040c 0x2000008234020452 0xb4cace671821dfa7 0x04e420073e1804f3
def z697 : W := mkw 0x990a9e44febdfad3 0x4a9bffffdf15d000 0x3ebef3abf7fe5b5c 0xfbfffffffe07f000
def z698 : W := mkw 0x98081240bc146882 0x4a81e4bfde000000 0x3caef22352225b54 0xb8f7e03ffe000000
def z699 : W := mkw 0x04b4217081424802 0x51a4842d824029a9 0x6defdfb2efefffff 0x7f2cd63fc6647fff
def z700 : W := mkw 0x0000002000004000 0x0080040082002009 0x41249f90adefb64d 0x7728d600c664701f
def z701 : W := mkw 0x05f5a352cb43bc0a 0xf136983d69468fb4 0xfdfff8b7d640edff 0xedff183ff9878ffc
def z702 : W := mkw 0x014182024a01b408 0xa012181069068614 0xd134b8959440a44d 0xe5fb1800f987801c
def z703 : W := mkw 0x06be715181ee0c0f 0x712481af34534df2 0xbedbcfef7a35dfbf 0x4dec29ff3e1bcff3
def z704 : W := mkw 0x020a500100ac040d 0x2000018234134452 0x92108fcd3835960d 0x45e829c03e1bc013
def z705 : W := mkw 0x9dbcbb54bd577892 0x5ba7feffde4009a0 0x3eeff3ab527e5bfe 0xf9f7fffffe000fe0
def z706 : W := mkw 0x99089a043c157090 0x0a837ed2de000000 0x1224b389107e124c 0xf1f3ffc0fe000000
def z707 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x3eaefbab527edfdd 0xfdfffffffe000010
def z708 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x3aa6732b527e5b50 0xb8d7fffffe000000
def z709 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0xc71cbbdcb5df94cd 0xf73bffc001fff010
def z710 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0xc314335cb5df1040 0xb213ffc001fff000
def z711 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xedcffaf65203ddff 0xfd3fe03f01f80ff0
def z712 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xe9c7727652035972 0xb817e03f01f80fe0
def z713 : W := mkw 0x0008100000040000 0x0000008214000000 0x36aed3ab50745b4c 0x69e439e7fe000000
def z714 : W := mkw 0x0202400100a8040d 0x2000010020134452 0xc1510c54ac01a4a3 0x04080000001fccff
def z715 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x7faff3bbd67e7b5c 0xf9f7fffffe04080c
def z716 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x3e8ae3ab123e5b1c 0xd1f7efdf3e000000
def z717 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0xc335bbdcf5df3449 0xff3bffe0c1fff80c
def z718 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0x8210abcc319f1409 0xd73befc001fbf000
def z719 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xedeffa76d6437df3 0xbc37f03fc1fc0fec
def z720 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xaccaea6612035db3 0x9437e01f01f807e0
def z721 : W := mkw 0x0008100000040000 0x0000008214000000 0x3282432b10345b00 0x00c429c73e000000
def z722 : W := mkw 0x0202400100a8040d 0x2000010020134452 0x8050044428010022 0x00000000001bc4e3
def z723 : W := mkw 0x020a500100ac040d 0x2000018234134452 0xb6fedfef7875dfef 0x6dec39e7fe1bc4f3
def z724 : W := mkw 0x020a500100ac040d 0x2000018234134452 0xb2d24f6f3835dfa3 0x04cc29c73e1bc4f3
def z725 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0xc73cbbdcf5df144d 0xff3bffe0c1fff000
def z726 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0xc3102b5cb59f1401 0x961befc001fff000
def z727 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xedeffaf652435dff 0xfd37f03fc1f80fe0
def z728 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xe9c36a7612035db3 0x9417e01f01f80fe0
def z729 : W := mkw 0x0008100000040000 0x0000008214000000 0x368acbab1034df8d 0x45ec29c73e000010
def z730 : W := mkw 0xfdbcbb5cbd577992 0x5ba7feffdee809a0 0xffeffbffd67fffff 0xfdfffffffffc0ffc
def z731 : W := mkw 0x19089a040c157010 0x02821ed2de000000 0x12200189847ca20c 0x41c81fc0fe04001c
def z732 : W := mkw 0x020a500100ac040d 0x2000018234134452 0xf7dbcfffbc35ffaf 0x45ec29c73e1fccff
def z733 : W := mkw 0x020a500100ac040d 0x2000018234134452 0xb6dac7ef38355b2e 0x41e429c73e1bc4e3
def z734 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0xc315bbdcb5dfb4c9 0xf73bffc001fff81c
def z735 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0x8214b3cc31df1048 0xf333ffc001fbf000
def z736 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xedcffa76d603fdf3 0xbc3fe03f01fc0ffc
def z737 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xaccef26652035972 0xb837e03f01f807e0
def z738 : W := mkw 0x0202400100a8040d 0x2000010020134452 0x84588cc4280184af 0x45280000001bc4f3
def z739 : W := mkw 0xfdbcbb5cbd577992 0x5ba7feffdee809a0 0xffcffb7f523f5ff3 0xbcf7efff3ff80fe0
def z740 : W := mkw 0x19089a040c157010 0x02821ed2de000000 0x12000109003c0200 0x00c00fc03e000000
def z741 : W := mkw 0x020a500100ac040d 0x2000018234134452 0xf7dedfffbc75dfef 0x65ec39c73e1fc4f3
def z742 : W := mkw 0x020a500100ac040d 0x2000018234134452 0xb6da476f3835dba6 0x00c429c73e1bc4f3
def z743 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x7faefbbbd67e5f5d 0xfdfffffffe040000
def z744 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x3eaa632b523e5b14 0x98d7effffe000000
def z745 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xedcffaf6d6435dfb 0xfd3ff03f01fc0fe0
def z746 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xaccb6266520359b2 0x9817e03f01f80fe0
def z747 : W := mkw 0x020a500100ac040d 0x2000018234134452 0xb6fbcfef7835ffaf 0x4dec29e7fe1bccff
def z748 : W := mkw 0x020a500100ac040d 0x2000018234134452 0xb2d2cfef38355f2b 0x45ec29c73e1bc4e3
def z749 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x3eaff3ab527efbdc 0xf9f7fffffe00081c
def z750 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x3a86f3ab127e5b58 0xf1f7ffdf3e000000
def z751 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xedeffa765203fdf7 0xbc37e03fc1f80ffc
def z752 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xe9c6fa7612035d73 0xb437e01f01f807e0
def z753 : W := mkw 0x020a500100ac040d 0x2000018234134452 0xf7dfdfff7835dfef 0x6dec29e73e1bccf3
def z754 : W := mkw 0x020a500100ac040d 0x2000018234134452 0xb2d247ef3835db2e 0x41cc29c73e1bc4f3
def z755 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x7faffbbb527e5fdd 0xfdf7fffffe000800
def z756 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x3aa263ab127e5b1c 0xd1d7ffdffe000000
def z757 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0xc71dbbdcf5df14c9 0xff3bffe001fff800
def z758 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0x821023ccb5df1008 0xd31bffc001fff000
def z759 : W := mkw 0x020a500100ac040d 0x2000018234134452 0xb6facfefbc75ffaf 0x45ec39c7fe1fc4ff
def z760 : W := mkw 0x020a500100ac040d 0x2000018234134452 0xb6dacf6f38355fa3 0x04e429c73e1bc4e3
def z761 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x3eaef3abd67efb5c 0xf9fffffffe04001c
def z762 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x3e8ef32b523e5b50 0xb8f7efff3e000000
def z763 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0xc334bbdcb5dfb44d 0xf73bffc0c1fff01c
def z764 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0xc314bb5c319f1441 0xb633efc001fbf000
def z765 : W := mkw 0xfdbcbb5cbd577992 0x5ba7feffdee809a0 0xbeeef3ef527f5b7e 0xf9f7fffffff807e0
def z766 : W := mkw 0x19089a040c157010 0x02821ed2de000000 0x162c9189407c024c 0x69e01fe0fe000000
def z767 : W := mkw 0x01f5a372ca43f40a 0xa0b29c34eb46ae9d 0xb89267073baf1b32 0x92d7ce1c3fe3f783
def z768 : W := mkw 0x99bcbb74bc577892 0x4aa3feffde402889 0x3a82672b3bbf5b12 0x92d7efdf3e607083
def z769 : W := mkw 0x99089a043c153890 0x4a037adb5c000000 0x5f2ff8bbd650e5dd 0xedfb39fbf804081c
def z770 : W := mkw 0xe4b42178b1424982 0x59a5e42d82e829a9 0xa8c267663baf5b32 0x9217e61f07f877e3
def z771 : W := mkw 0xe400000831000980 0x5905600900a80120 0xcd6ff8f6d640e5fd 0xed3b303bc19c0f7c
def z772 : W := mkw 0x0008100000040000 0x0000008214000000 0x77afdbbbd474ffcd 0x6dec39e7fe04081c
def z773 : W := mkw 0x0202400100a8040d 0x2000010020134452 0xc57d9cd4ec41a4ef 0x6d281020c01fccff
def z774 : W := mkw 0xfdbcbb5cbd577992 0x5ba7feffdee809a0 0xbac2636f123f5b32 0x90d7efdf3ff807e0
def z775 : W := mkw 0x19089a040c157010 0x02821ed2de000000 0x572d9999c47ca6cd 0x6de81fe0fe04081c
def z776 : W := mkw 0x0108924088057002 0x00829cb6de000000 0x3eaef3ab527e5b5c 0xf9f7fffffe000000
def z777 : W := mkw 0x02f7613342ea840d 0xa03001002157eedf 0xc1510c54ad81a4a3 0x0608000001ffffff
def z778 : W := mkw 0x0102800042a99001 0x001219000115c000 0xc314bbdcb5df1449 0xf73bffc001fff000
def z779 : W := mkw 0x02fd73738846640e 0xa0a084b6fe422edf 0x3ceb44234a20ebb6 0x08c4003ffe000fff
def z780 : W := mkw 0x00b4215080420002 0x0020802400400880 0xedcffa7652035df3 0xbc37e03f01f80fe0
def z781 : W := mkw 0x034bd2234aadf40d 0xa0921d92ff17e65f 0x12300589adfca20c 0x43c81fc0fe07f01f
def z782 : W := mkw 0x99fdbb76fe57f892 0xcab3feffdf44aa8d 0x7faff3bbd7fe7b5c 0xfbf7ffffffe43b0c
def z783 : W := mkw 0x9808180434140890 0x4a0162cb14000000 0x368ac3ab10345b0c 0x41e429c73e000000
def z784 : W := mkw 0x8100880472019090 0x08137a4001048000 0xc314bb9cb5df1449 0xf73bffc001e7f000
def z785 : W := mkw 0x18fd33728c566c0a 0xe2a084bffe422e9d 0x3cab44234a20ebb6 0x08c4003ffe000f9f
def z786 : W := mkw 0x99089a44fe15f892 0x4a93feffdf048000 0xffbefbbff7ff5f5d 0xffffffffffe7f000
def z787 : W := mkw 0x98081a44bc146892 0x4a81e6ffde000000 0x3eaa402b42304b14 0x08c421fffe000000
def z788 : W := mkw 0x81008a44b8017092 0x0883fe74ca000000 0x3eaef38b527e1b5c 0xf9f7fffcfe000000
def z789 : W := mkw 0x60f7253a42ea8749 0xa038010021fffe9d 0xc1110c54ad81a4a3 0x0608000001ffff9f
def z790 : W := mkw 0x99bcbb54bc577892 0x4aa3feffde400880 0xffaffbbf527f5fff 0xfdf7ffffffe00f80
def z791 : W := mkw 0x99089a043c157890 0x4a837edbde000000 0x122001a9007c420c 0x41c03fc3fe000000
def z792 : W := mkw 0xfd089a4cbd157992 0x5b87feffdea80120 0x3eeef3eb527e5b5c 0xf9f7fffffe180060
def z793 : W := mkw 0x19089a448c157012 0x02829ef6de000000 0x3eaef38b527e1b5c 0xf9f7dffcfe000000
def z794 : W := mkw 0xe5028c0c73a99bd1 0x591f7b4901bdd120 0xc354bbfcb5df5449 0xf73bffc301fff060
def z795 : W := mkw 0x01028c0442a99251 0x001a1b400115d000 0xc314bb9cb5df1449 0xf73bdfc001e7f000
def z796 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x3eaef7ab7a7f5b5e 0xf9f7fffffe004083
def z797 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x1e2ef0ab525a415c 0xf9f3fffbf8000000
def z798 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0xe394bfdcbdff1e4b 0xf73fffc407fff083
def z799 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0xc314b8dc95da0449 0xf73bffc001ffb000
def z800 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xedcfff767a275ff3 0xbc37e03f07f84fe3
def z801 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xcd4ff876520245f1 0xbc33e03b01f80f60
def z802 : W := mkw 0x0008104080044002 0x008084a696000000 0x368ac3ab103e5b0c 0x51e4efc73e000000
def z803 : W := mkw 0x02b6613100ea040d 0x2020010020536cdb 0x80500c44298184a3 0x06080000007bf4f3
def z804 : W := mkw 0x0002000000a80001 0x0000010000114000 0x82108bcc319f1409 0x5728efc0007bf000
def z805 : W := mkw 0x02bc71718046440e 0x20a084a6b6422cdb 0x34ca44230820cba6 0x00c400073e0004f3
def z806 : W := mkw 0x99bcbb74bc577892 0x4aa3feffde402889 0x3eaef3ab53fe5b5c 0xfbf7fffffe603000
def z807 : W := mkw 0x99089a043c153890 0x4a037adb5c000000 0x3eaef3ab52745b5c 0xe9f739fffe000000
def z808 : W := mkw 0xe4b42178b1424982 0x59a5e42d82e829a9 0xedcffa76538b5df3 0xbe37e63f01f83fe0
def z809 : W := mkw 0xe400000831000980 0x5905600900a80120 0xedcffa7652015df3 0xac37203f01980fe0
def z810 : W := mkw 0x0008100000040000 0x0000008214000000 0x160ac0ab1010410c 0x41e029c338000000
def z811 : W := mkw 0x0202400100a8040d 0x2000010020134452 0x80500844000084a1 0x04080000001b8470
def z812 : W := mkw 0xe4b42158b1424982 0x59a5e42d82e809a0 0xedcffb76522f5ff3 0xbc37e63f07f80fe0
def z813 : W := mkw 0xe4b4211831420980 0x5925600900e809a0 0xcd4ff876520145f3 0xac33203b01f80fe0
def z814 : W := mkw 0x0008100000040000 0x0000008214000000 0x368ac7ab38355b0e 0x41e429c73e004083
def z815 : W := mkw 0xfdbcbb7cbd577992 0x5ba7feffdee829a9 0xffefffff7bff5fff 0xfff7fffffff87fe3
def z816 : W := mkw 0x19089a240c157010 0x02821ed2de002009 0x1220058929fc020c 0x43c01fc0fe007003
def z817 : W := mkw 0xe4b42178b1420982 0x5925e02d00e829a9 0xedcffe767b835df3 0xbe37e03f01f87fe3
def z818 : W := mkw 0xe4000048b1000982 0x5905e02d00a80120 0xedcffa7652025df1 0xbc37e03f01980f60
def z819 : W := mkw 0x0202400100a8040d 0x2000010020134452 0xa0d00f4428259ea3 0x040c0004061bc4f3
def z820 : W := mkw 0xfdbcbb5cbd573992 0x5b27faff5ce809a0 0xffeffaff52535dff 0xfdf7f9fff9f80fe0
def z821 : W := mkw 0x19089a040c153010 0x02021ad25c000000 0x122000890050000c 0x41c019c0f8000000
def z822 : W := mkw 0x020a500100ac040d 0x2000018234134452 0xb6dacfef39bfdfaf 0x57ecefc73e7bf4f3
def z823 : W := mkw 0x020a500100ac040d 0x2000018234134452 0xb6daccef1830cfaf 0x45ec29c73e1b84f3
def z824 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x3eaef3ab73ff5b5c 0xfbf7fffffe607000
def z825 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x3eaef0ab52704b5c 0xe9f739fffe000000
def z826 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xedcffb76738f5df3 0xbe37e63f01f87fe0
def z827 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xedcff87652004df3 0xac37203f01980fe0
def z828 : W := mkw 0x99bcbb74bc577892 0x4aa3feffde402889 0x3eaef7ab5a7e5b5e 0xf9f7fffffe000083
def z829 : W := mkw 0x99089a043c153890 0x4a037adb5c000000 0x1e2ef3ab525e515c 0xf9f3fffbf8000000
def z830 : W := mkw 0xe4b42178b1424982 0x59a5e42d82e829a9 0xedcffe765a235ff3 0xbc37e03f07f80fe3
def z831 : W := mkw 0xe400000831000980 0x5905600900a80120 0xcd4ffa76520355f1 0xbc33e03b01f80f60
def z832 : W := mkw 0x99bcbb54bc577892 0x4aa3feffde400880 0x3eaef3ab527f5b5e 0xf9f7fffffe600080
def z833 : W := mkw 0x99089a043c157890 0x4a837edbde000000 0x1e2ef1ab527c435c 0xe9f33ffbfe000000
def z834 : W := mkw 0x99089a64bc157892 0x4a83feffde002009 0x3eaef7ab7bfe5b5c 0xfbf7fffffe007003
def z835 : W := mkw 0x99089a44bc153892 0x4a03faff5c000000 0x3eaef2ab5252595c 0xf9f7f9fff8000000
def z836 : W := mkw 0xfd089a4cbd157992 0x5b87feffdea80120 0xffeffbff527e5ffd 0xfdf7ffffff980f60
def z837 : W := mkw 0x19089a448c157012 0x02829ef6de000000 0x32a00389007e1a0c 0x51c4dfc4fe000000
def z838 : W := mkw 0xe5028c0c73a99bd1 0x591f7b4901bdd120 0xcf5ffbfef7df55f9 0xff3bfffb01ffff60
def z839 : W := mkw 0x01028c0442a99251 0x001a1b400115d000 0x02100388a5df1008 0x5308dfc00067f000
def z840 : W := mkw 0x00bc317080464002 0x00a084a696402889 0x368ac7ab39bf5b0e 0x53e4efc73e607083
def z841 : W := mkw 0x02b6617180ea440f 0x20a08524a2536cdb 0xa0d00f4429af9ea3 0x160cc604067bf4f3
def z842 : W := mkw 0xfd089a0c3d153990 0x5b077adb5ca80120 0xdf6ff8ff525045fd 0xedf339fbf9980f60
def z843 : W := mkw 0x19bcbb748c577012 0x02a29ef6de402889 0x32a0078929ff1a0e 0x53c4dfc4fe607083
def z844 : W := mkw 0x0108920008053000 0x000218925c000000 0x3e8ae3ab12345b1c 0xc1f729df3e000000
def z845 : W := mkw 0x0243400342a8840d 0xa01001002117c656 0x80500c44280184a3 0x04080000019bc7f3
def z846 : W := mkw 0x0000000000000000 0x0000000000000000 0xaccaea6612015db3 0x8437201f019807e0
def z847 : W := mkw 0x034bd2034aadb40d 0xa01219927d17c656 0x121005892834820c 0x41c809c03e03c013
def z848 : W := mkw 0x99499a46fe15f892 0xca93feffdf048204 0x3eaef3ab527e5b5c 0xf9f7ffffff800300
def z849 : W := mkw 0x98081844b4144892 0x4a81e6ef96000000 0x36aed3ab507e5b4c 0x79e4ffe7fe000000
def z850 : W := mkw 0xe1438e0e7aa9b3d1 0x881b7b5049bdd204 0xcb14bbdcb7df1459 0xf73bffd801fff300
def z851 : W := mkw 0xe0020c0c30a803d1 0x0809634000b95000 0xc3149bdcb5df1449 0x7728ffc0007ff000
def z852 : W := mkw 0xe1028e0c7aa9b3d1 0x081b7b5049bdd000 0xdb16fbdfb7df1559 0xf7fbffd839fff000
def z853 : W := mkw 0xe0020c0c72a883d1 0x0819634001bdd000 0xc3149bdca5df1449 0x7728f7c001fff000
def z854 : W := mkw 0x99089a44fe15f892 0x4a93feffdf048000 0xbebef3af527e5b5c 0xf9f7ffffff838000
def z855 : W := mkw 0x98081a44bc146892 0x4a81e6ffde000000 0x3eaed3ab427e5b5c 0x79e4f7fffe000000
def z856 : W := mkw 0x81008a0438013090 0x08037a5048000000 0x1a06f38b125e1158 0xf1f3ffd838000000
def z857 : W := mkw 0x6043040a42a88749 0xa018010021bfd614 0xc1100854a5810421 0x0608000001fff700
def z858 : W := mkw 0x020a500100ac040d 0x2000018234134452 0xbedaefef3a35dfbf 0xc5ff29df3f9bc7f3
def z859 : W := mkw 0x020a500100ac040d 0x2000018234134452 0x36d88fe92835de8f 0x45ec29c73e1bc0f3
def z860 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0xbeaef3af527e5b7c 0xf9f7ffffff800700
def z861 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x36ac93a9407e5a4c 0x79e4ffe7fe000000
def z862 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0xcb16fbdeb7df1579 0xf73bffd801fff700
def z863 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0x43149bd8a5df1449 0x7728ffc0007ff000
def z864 : W := mkw 0xfdbcbb5cbd577992 0x5ba7feffdee809a0 0x7feffbfb527f5fdf 0xfdf7fffffe7808e0
def z865 : W := mkw 0x19089a040c157010 0x02821ed2de000000 0x1a22618b127c031c 0xc1d31fd8fe000000
def z866 : W := mkw 0x014182024a01b408 0xa012181069068614 0xfdbffb97d664bffd 0xedff183cff878f1c
def z867 : W := mkw 0x014182024a01b408 0xa012181069068614 0xd9377817d640a5f1 0xacdb1838f9878f1c
def z868 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0xe79cbbdcb5ff1e4d 0xf73fffc407fff000
def z869 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0xc314385cb5db0441 0xb61bffc001fff000
def z870 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xedcffbf652275fff 0xfd37e03f07f80fe0
def z871 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xc9477876520345f3 0xbc13e03b01f80fe0
def z872 : W := mkw 0xfdbcbb5cbd577992 0x5ba7feffdee809a0 0xffefffff7a7fdfff 0xfdfffffffff84ff3
def z873 : W := mkw 0x19089a040c157010 0x02821ed2de000000 0x12200589287c820c 0x41c81fc0fe004013
def z874 : W := mkw 0x014182024a01b408 0xa012181069068614 0xdd3ffc97fe41a5ff 0xedfb1838f987cf9f
def z875 : W := mkw 0x014182024a01b408 0xa012181069068614 0xdd3ff097d640217c 0xe9f31838f9878f0c
def z876 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0xc314bfdcbddf94cb 0xf73bffc001fff093
def z877 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0xc314b3dc95de1048 0xf333ffc001ffb000
def z878 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xedcffe767a03ddf3 0xbc3fe03f01f84ff3
def z879 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xedcff27652025970 0xb837e03f01f80f60
def z880 : W := mkw 0xfdbcbb5cbd577992 0x5ba7feffdee809a0 0xffeffa7f525b5df3 0xbcf7fffff9f80fe0
def z881 : W := mkw 0x19089a040c157010 0x02821ed2de000000 0x1220000900580000 0x00c01fc0f8000000
def z882 : W := mkw 0x014182024a01b408 0xa012181069068614 0xdd3ffb97f645b5fd 0xedfb1838f987cf1c
def z883 : W := mkw 0x014182024a01b408 0xa012181069068614 0xdd3f7017d640a1f4 0xa8d31838f9878f1c
def z884 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x3eaefbab727f5f5d 0xfdfffffffe004000
def z885 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x3eae702b527a4b54 0xb8d7fffffe000000
def z886 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xedcffbf672075dfb 0xfd3fe03f01f84fe0
def z887 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xedcf7076520249f2 0xb817e03f01f80fe0
def z888 : W := mkw 0x014182024a01b408 0xa012181069068614 0xfdbffc97de60afff 0xedff183cff878f9f
def z889 : W := mkw 0x014182024a01b408 0xa012181069068614 0xd937f897d6402579 0xedfb1838f9878f0c
def z890 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x3eaef7ab5a7edbde 0xf9f7fffffe000093
def z891 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x1a26f3ab525e5158 0xf9f3fffbf8000000
def z892 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xedcffe765a23dff7 0xbc37e03f07f80ff3
def z893 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xc947fa7652035571 0xbc33e03b01f80f60
def z894 : W := mkw 0x014182024a01b408 0xa012181069068614 0xfdbffa97d641bdff 0xedff183cf9878f9c
def z895 : W := mkw 0x014182024a01b408 0xa012181069068614 0xd9377097d640a17c 0xe9db1838f9878f1c
def z896 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x3eaefbab527f5fdf 0xfdf7fffffe000080
def z897 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x1a2671ab527e435c 0xf9d3fffbfe000000
def z898 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0xe79cbbdcb5df1ccb 0xf73fffc401fff080
def z899 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0xc31431dcb5de0048 0xf31bffc001fff000
def z900 : W := mkw 0x014182024a01b408 0xa012181069068614 0xdd3ffd97fe64a7fd 0xedfb1838ff87cf1f
def z901 : W := mkw 0x014182024a01b408 0xa012181069068614 0xdd3ff817d64025f1 0xacf31838f9878f0c
def z902 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x3eaef7ab7a7edb5c 0xf9fffffffe004013
def z903 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x3eaef22b525a5950 0xb8f7fffff8000000
def z904 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0xc314bfdcbdff964d 0xf73bffc007fff013
def z905 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0xc314ba5c95db1441 0xb633ffc001ffb000
def z906 : W := mkw 0xfdbcbb5cbd577992 0x5ba7feffdee809a0 0xffeff3ff527e5b7c 0xf9f7fffffff80f60
def z907 : W := mkw 0x19089a040c157010 0x02821ed2de000000 0x36a88389007c1a0c 0x41e41fc4fe000000
def z908 : W := mkw 0x02be717180ee440f 0x20a085a6b6536cdb 0xd377507fd5da6160 0x3ac0ffe3f87fbc6c
def z909 : W := mkw 0x99bcbb74bc577892 0x4aa3feffde402889 0x5b27703bd7da6150 0xbad3fffbf864380c
def z910 : W := mkw 0x99089a043c153890 0x4a037adb5c000000 0x3e8aefab3a35df9f 0xc5ff29df3e004093
def z911 : W := mkw 0xe4b42178b1424982 0x59a5e42d82e829a9 0xc9677076d7ca6170 0xba13f63bc1fc3f6c
def z912 : W := mkw 0xe400000831000980 0x5905600900a80120 0xaccaefe63a25dfbf 0xc53f201f079847f3
def z913 : W := mkw 0xfdbcbb5cbd577992 0x5ba7feffdee809a0 0xdb67707f525a4170 0xb8d3fffbf9f80f60
def z914 : W := mkw 0x19089a040c157010 0x02821ed2de000000 0x36a88f89287d9e8f 0x45ec1fc4fe004093
def z915 : W := mkw 0x02b6617180ea440f 0x20a08524a2536cdb 0xc1751c54edcba4e3 0x3e08d620c07ffcff
def z916 : W := mkw 0x00bc317080464002 0x00a084a696402889 0x77afd3bbd5fe7b4c 0x7be4ffe7fe64380c
def z917 : W := mkw 0xe4bc3158b1464982 0x59a5e4af96e809a0 0xffeffbff527f5fff 0xfdf7fffffff80fe0
def z918 : W := mkw 0x0008100000044000 0x0080048296000000 0x12200189007c020c 0x41c01fc0fe000000
def z919 : W := mkw 0x8102880430a91091 0x08037b4000114000 0xc314bbdcb5df1449 0xf73bffc0007ff000
def z920 : W := mkw 0x1abc73718c566c0e 0x62a084bffe422cdb 0x3ceb44234a20ebb6 0x08c4003ffe000cff
def z921 : W := mkw 0xe6b66179b1ea0d8f 0x7925e12d20fb6dfb 0xeddffe76ff83fdf3 0xbe3fe03f01ffffff
def z922 : W := mkw 0x0202402100a8040d 0x200001002013645b 0x00100400ad80a000 0x020800000007f01f
def z923 : W := mkw 0xf9028e0c7eb9bbd1 0x4a1b7b5949bdd000 0xcb14bbdcb7df1459 0xf73bffd801fff000
def z924 : W := mkw 0x6002040842a88341 0x0018010001bdd000 0xc3149bdcb5df1449 0x7728ffc001fff000
def z925 : W := mkw 0x81089844b0055092 0x0883fee696000000 0x36aef3ab507e5b4c 0xf9f7ffe7fe000000
def z926 : W := mkw 0x62b6653942ea874d 0x2038010021fffcdb 0xc1510c54ad81a4a3 0x0608000001fffcff
def z927 : W := mkw 0xf9089e4cfe15fbd2 0x4a9bfeffdfac9000 0x3eaef3ab527e5b5c 0xf9f7ffffff800000
def z928 : W := mkw 0x180812408c146802 0x428084bfde000000 0x3eaed3ab527e5b5c 0x79e4fffffe000000
def z929 : W := mkw 0x99bcbb54bc577892 0x4aa3feffde400880 0xffeffbff527f5fff 0xfdf7fffffe780ce0
def z930 : W := mkw 0x99089a043c157890 0x4a837edbde000000 0x1a202189027c021c 0xc1d31fd8fe000000
def z931 : W := mkw 0x0000000000000408 0x2000000020020410 0xdd3ff897d640a5fd 0xedfb1838f9878f1c
def z932 : W := mkw 0xe6be7179b1ee4987 0x59a5e5af96f969eb 0x22c0076829bf5a02 0x1204e7c7067870e3
def z933 : W := mkw 0x80081040b0044882 0x4881e4af96000000 0x3eaef3ab527e5b5c 0xf9f7fffffe000000
def z934 : W := mkw 0x66b6613901ea050d 0x3124010020fb6dfb 0xc1510c54ad81a4a3 0x0608000001ffffff
def z935 : W := mkw 0xe002000830a80181 0x0801610000b94000 0xc314bbdcb5df1449 0xf73bffc001fff000
def z936 : W := mkw 0x06bc717181464c0e 0x71a484afb6422dfb 0x3ceb44234a20ebb6 0x08c4003ffe000fff
def z937 : W := mkw 0xfd089a4cbd157992 0x5b87feffdea80120 0x3eaef3ab527e5b5c 0xf9f7ffffff800300
def z938 : W := mkw 0x19089a448c157012 0x02829ef6de000000 0x36aed3ab507e5b4c 0x79e4ffe7fe000000
def z939 : W := mkw 0xe5028c0c73a99bd1 0x591f7b4901bdd120 0xcb14bbdcb7df1459 0xf73bffd801fff300
def z940 : W := mkw 0x01028c0442a99251 0x001a1b400115d000 0xc3149bdcb5df1449 0x7728ffc0007ff000
def z941 : W := mkw 0x00bc315080464002 0x00a084a696400880 0xf7efdbff507f5fef 0x7de4ffe7fe780ce0
def z942 : W := mkw 0x02b6617180ea040f 0x2020812420536cdb 0xe5dfde76fd83fde3 0x3e2ce027007ffcff
def z943 : W := mkw 0xe4b42158b1424982 0x59a5e42d82e809a0 0xedeffa76524b5df3 0xbc37f63fc1f80fe0
def z944 : W := mkw 0xe4b4211831420980 0x5925600900e809a0 0xedcbea7612015db3 0x8437201f01f80fe0
def z945 : W := mkw 0xfdbcbb7cbd577992 0x5ba7feffdee829a9 0xffeffbffd7ff7fff 0xfff7fffffffc3fec
def z946 : W := mkw 0x19089a240c157010 0x02821ed2de002009 0x1220018985fc220c 0x43c01fc0fe04300c
def z947 : W := mkw 0xe4b42178b1420982 0x5925e02d00e829a9 0xedcffa76d7837df3 0xbe37e03f01fc3fec
def z948 : W := mkw 0xe4000048b1000982 0x5905e02d00a80120 0xaccefa6652035df3 0xbc37e03f019807e0
def z949 : W := mkw 0xfdbcbb5cbd573992 0x5b27faff5ce809a0 0xffcffbff52375fff 0xfdf7e9ff3ff80fe0
def z950 : W := mkw 0x19089a040c153010 0x02021ad25c000000 0x120001890034020c 0x41c009c03e000000
def z951 : W := mkw 0x014182024a01b408 0xa012181069068614 0xdd3ff897d7caa5fd 0xfffbde38f9e7bf1c
def z952 : W := mkw 0x014182024a01b408 0xa012181069068614 0x9c3be8875200a5bd 0xcdfb0838f9838f1c
def z953 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x7faef3bbd7fe5b5c 0xfbf7fffffe643000
def z954 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x3eaae3ab52345b1c 0xc9f729fffe000000
def z955 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xedcffa76d7cb5df3 0xbe37f63f01fc3fe0
def z956 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xaccbea6652015db3 0x8c37203f01980fe0
def z957 : W := mkw 0x99bcbb74bc577892 0x4aa3feffde402889 0x3eaff3ab527e7b5c 0xf9f7fffffe00080c
def z958 : W := mkw 0x99089a043c153890 0x4a037adb5c000000 0x3e8ef3ab127e5b5c 0xf1f7ffdf3e000000
def z959 : W := mkw 0xe4b42178b1424982 0x59a5e42d82e829a9 0xedeffa7652037df3 0xbc37e03fc1f80fec
def z960 : W := mkw 0xe400000831000980 0x5905600900a80120 0xedcefa7612035df3 0xb437e01f01f807e0
def z961 : W := mkw 0x99bcbb54bc577892 0x4aa3feffde400880 0x7faff3bb527e5b5c 0xf9f7fffffe600800
def z962 : W := mkw 0x99089a043c157890 0x4a837edbde000000 0x3eaae3ab127c5b1c 0xc1f73fdffe000000
def z963 : W := mkw 0x99089a64bc157892 0x4a83feffde002009 0x3eaef3abd7fe7b5c 0xfbf7fffffe04300c
def z964 : W := mkw 0x99089a44bc153892 0x4a03faff5c000000 0x3e8ef3ab52365b5c 0xf9f7e9ff3e000000
def z965 : W := mkw 0xfd089a4cbd157992 0x5b87feffdea80120 0xbeeefbef527f5fff 0xfdf7ffffff9807e0
def z966 : W := mkw 0x19089a448c157012 0x02829ef6de000000 0x12241189407e024c 0x79c0dfe0fe000000
def z967 : W := mkw 0xe5028c0c73a99bd1 0x591f7b4901bdd120 0xefdefbfeb7df5dfb 0xf73fffdf01fff7e0
def z968 : W := mkw 0x01028c0442a99251 0x001a1b400115d000 0x43141198a5de0048 0x7308dfc00067f000
def z969 : W := mkw 0xfd089a0c3d153990 0x5b077adb5ca80120 0xbecaebef12355fbf 0xc5f729df3f9807e0
def z970 : W := mkw 0x19bcbb748c577012 0x02a29ef6de402889 0x53251199c5fe224c 0x7bc0dfe0fe64380c
def z971 : W := mkw 0x0108920008053000 0x000218925c000000 0x1e2ef0ab5250415c 0xe9f339fbf8000000
def z972 : W := mkw 0x0243400342a8840d 0xa01001002117c656 0xc15108548400a4a1 0x04080000019f8f7c
def z973 : W := mkw 0x0000000000000000 0x0000000000000000 0xcd4ff876520045f1 0xac33203b01980f60
def z974 : W := mkw 0x034bd2034aadb40d 0xa01219927d17c656 0x123000898450a00c 0x41c819c0f807801c
def z975 : W := mkw 0x99499a46fe15f892 0xca93feffdf048204 0x7faffbbbd67effdd 0xfdffffffff840b1c
def z976 : W := mkw 0x98081844b4144892 0x4a81e6ef96000000 0x3282432b103e5b00 0x10c4efc73e000000
def z977 : W := mkw 0xe1438e0e7aa9b3d1 0x881b7b5049bdd204 0xcf3dbbdcf7dfb4dd 0xff3bfff8c1fffb1c
def z978 : W := mkw 0xe0020c0c30a803d1 0x0809634000b95000 0x8210034c319f1000 0x1200efc0007bf000
def z979 : W := mkw 0xe4bc3158b1460982 0x5925e0af14e809a0 0xffcffa7f52135df3 0xbcf7e9ff39f80fe0
def z980 : W := mkw 0x0008100000040000 0x0000008214000000 0x1200000900100000 0x00c009c038000000
def z981 : W := mkw 0xe6b66159b1ea0d8f 0x7925e12d20fb4df2 0xeddffa7652035df3 0xbc37e03f01fb8fe0
def z982 : W := mkw 0x0202400100a8040d 0x2000010020134452 0x0010000000000000 0x0000000000038000
def z983 : W := mkw 0x8108980430051090 0x08037ac214000000 0x1206f3ab105e5148 0xf1f3ffc338000000
def z984 : W := mkw 0x6202440942a8874d 0x2018010021bfd452 0xc1500854a5810421 0x0608000001fff460
def z985 : W := mkw 0xf9089e4cfe15fbd2 0x4a9bfeffdfac9000 0x7faefbbbf7ff5f5d 0xffffffffffe47000
def z986 : W := mkw 0x180812408c146802 0x428084bfde000000 0x3eaa402b52304b14 0x08c429fffe000000
def z987 : W := mkw 0x014182024a01b408 0xa012181069068614 0xdd7ff8f7d640e5fd 0xedfb383bf99f8f7c
def z988 : W := mkw 0x014182024a01b408 0xa012181069068614 0x5d3db891c640a4dd 0xedfb1838f9878b1c
def z989 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0xbeeef3ef527e5b7c 0xf9f7fffffe180460
def z990 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x3eacb389427e1a5c 0xf9f7dffcfe000000
def z991 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0xc356fbfeb5df5569 0xf73bffc301fff460
def z992 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0x4314bb98a5df1449 0xf73bdfc001e7f000
def z993 : W := mkw 0x80081040b0040882 0x4801e0af14000000 0x3e8ef22b52125950 0xb8f7e9ff38000000
def z994 : W := mkw 0x66b6611901ea050d 0x3124010020fb4df2 0xc1510854000104a3 0x0400000001fb8fe0
def z995 : W := mkw 0xfdbcbb5cbd577992 0x5ba7feffdee809a0 0x7faffbbb527f5fdf 0xfdf7ffffffe00b80
def z996 : W := mkw 0x19089a040c157010 0x02821ed2de000000 0x122241ab107c430c 0x41c03fc3fe000000
def z997 : W := mkw 0x0008100000040000 0x0000008214000000 0x9242406f10104120 0x00c029c338180460
def z998 : W := mkw 0x0202400100a8040d 0x2000010020134452 0x8052406610004120 0x00002003001b8460
def z999 : W := mkw 0x014182024a01b408 0xa012181069068614 0xdd3ffb97d64eb5fd 0xfdfbde38f9878f1c
def z1000 : W := mkw 0x014182024a01b408 0xa012181069068614 0xdd3b6817d600a5b5 0x8cdb0838f9878f1c
def z1001 : W := mkw 0x020a500100ac040d 0x2000018234134452 0xb6dedfef387fdfef 0x75ecffc73e1bc4f3
def z1002 : W := mkw 0x020a500100ac040d 0x2000018234134452 0xb6da4c6f3831cfa7 0x04cc29c73e1bc4f3
def z1003 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xedcffbf6524f5dfb 0xfd37f63f01f80fe0
def z1004 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xedcb687652014db3 0x8c17203f01f80fe0
def z1005 : W := mkw 0xe4b42158b1424982 0x59a5e42d82e809a0 0xedeffa7652235ff7 0xbc37e03fc7f80fe0
def z1006 : W := mkw 0xe4b4211831420980 0x5925600900e809a0 0xc947fa76120355f3 0xb433e01b01f80fe0
def z1007 : W := mkw 0x99bcbb343c573890 0x4a237adb5c402889 0x5b036c3bbf91e593 0x86db29db3864789f
def z1008 : W := mkw 0xe4b4213831420980 0x5925600900e829a9 0xc9436c76bf81e5b3 0x861b201b01fc7fff
def z1009 : W := mkw 0xe4000048b1004982 0x5985e42d82a80120 0xaceef3e6526e5b7c 0xf937f63fc7980760
def z1010 : W := mkw 0x0202404180a8440f 0x20808524a2134452 0xa4fc9fc4686f9eef 0x7d2cd624c61bc4f3
def z1011 : W := mkw 0xfdbcbb1c3d573990 0x5b277adb5ce809a0 0xdb43687f121145b3 0x84d329db39f80fe0
def z1012 : W := mkw 0x99bcbb74bc577892 0x4aa3feffde402889 0x3eab642b5a30eb96 0x88d729fffe00089f
def z1013 : W := mkw 0x99089a043c153890 0x4a037adb5c000000 0x5b06fbbbb7df5559 0xf7fbffdb38647000
def z1014 : W := mkw 0x99089a243c157890 0x4a837edbde002009 0x1a2265abbffce31c 0xc3db3fdbfe04701f
def z1015 : W := mkw 0x99bcbb54bc573892 0x4a23faff5c400880 0x7f8ffa3b52135dd3 0xbcf7e9ff38600880
def z1016 : W := mkw 0x0108920008053000 0x000218925c000000 0x7fafffbbfe75ffdf 0xedff39fffe04489f
def z1017 : W := mkw 0x0243400342a8840d 0xa01001002117c656 0x8050004400000020 0x00000000019b8760
def z1018 : W := mkw 0x99fdbb76fe57f892 0xcab3feffdf44aa8d 0x7fafffbbffffffdf 0xffffffffffe47b9f
def z1019 : W := mkw 0x98bc3974b4564892 0x4aa1e6ef96402889 0x368acfab39bfdf8f 0x57ecefc73e607093
def z1020 : W := mkw 0xe1028e0c7aa9b3d1 0x081b7b5049bdd000 0xdf3ffbdff7dfb5dd 0xfffbfff8f9fff81c
def z1021 : W := mkw 0xe0020c0c72a883d1 0x0819634001bdd000 0x8210034c219f1000 0x1200e7c001fbf000
def z1022 : W := mkw 0x99bcbb74fe57f892 0x4ab3feffdf44a889 0xffbfffbfffffffdf 0xffffffffffe7f89f
def z1023 : W := mkw 0x98bc3b74bc566892 0x4aa1e6ffde402889 0x3eab472b6bbffb96 0x1ac4e7fffe60789f
def z1024 : W := mkw 0x81008a0438013090 0x08037a5048000000 0x5f2ffb9bf7dfb5dd 0xfffbfff8f864781c
def z1025 : W := mkw 0x6043040a42a88749 0xa018010021bfd614 0x8010004400000020 0x00000000019b8700
def z1026 : W := mkw 0x99bcbb74bc577892 0x4aa3feffde402889 0xffafffbfffffffff 0xffffffffffe47f9f
def z1027 : W := mkw 0x99bcbb74bc577892 0x4aa3feffde402889 0x32a007a9adfffa0e 0x53ccffc7fe64709f
def z1028 : W := mkw 0xfdbcbb7cbd577992 0x5ba7feffdee829a9 0x7feffffbffffffdf 0xfffffffffe7c78ff
def z1029 : W := mkw 0x19089a240c157010 0x02821ed2de002009 0x5f2ffd9bfffca7dd 0xeffb1ff8fe04781f
def z1030 : W := mkw 0xe4bc3158b1460982 0x5925e0af14e809a0 0xffcfffff7a37dfff 0xfdffe9ff3ff84ff3
def z1031 : W := mkw 0x0008100000040000 0x0000008214000000 0x120005892834820c 0x41c809c03e004013
def z1032 : W := mkw 0x8108980430051090 0x08037ac214000000 0x778effbbbdffdfcf 0xf7ffffc73e647093
def z1033 : W := mkw 0x6202440942a8874d 0x2018010021bfd452 0x8050004400000020 0x00000000019b8460
def z1034 : W := mkw 0xf9bcbf7cfe57fbd2 0x4abbfeffdfecb889 0x7fafffbbffffffdf 0xffffffffffe4789f
def z1035 : W := mkw 0x18bc33708c566802 0x42a084bfde402889 0x3eabcfab7a35ff9f 0x4dec29fffe00489f
def z1036 : W := mkw 0x99bcbb74bc577892 0x4aa3feffde402889 0xffefffffffffffff 0xfffffffffe7c7cff
def z1037 : W := mkw 0x99bcbb74bc577892 0x4aa3feffde402889 0x5b253599effea25c 0xfbdbdff8fe64781f
def z1038 : W := mkw 0x80bc3150b0460882 0x4821e0af14400880 0x7f8fffbb7a37dfdf 0xfdffe9ff3e604893
def z1039 : W := mkw 0x6602400901a8050d 0x3104010020bb4572 0x8050004400000020 0x00000000019b8760
def z1040 : W := mkw 0xfdbcbb7cbd577992 0x5ba7feffdee829a9 0x7fafffbbffffffdf 0xffffffffffe47b9f
def z1041 : W := mkw 0x19089a240c157010 0x02821ed2de002009 0x36aacfabbdfdff8f 0x47ec3fc7fe04709f
def z1042 : W := mkw 0x0008100000040000 0x0000008214000000 0xb6cacfef3835dfaf 0x45ec29c73e1844f3
def z1043 : W := mkw 0x0202400100a8040d 0x2000010020134452 0xa4daca6610015da3 0x04242007001b84e0
def z1044 : W := mkw 0xe5028c0c73a993d1 0x191f7b4001bdd120 0xc354bbdcb5df1469 0xf73bffc001fff760
def z1045 : W := mkw 0x81028c0472a992d1 0x081b7b400115d000 0x4314bb98b5df1449 0xf73bffc00067f000
def z1046 : W := mkw 0xf9bcbb7cbc577992 0x4aa3feffdee82889 0xffafffffffffffdf 0xfffffffffffc789f
def z1047 : W := mkw 0x19bcbb748c577812 0x42a29effde402889 0x3eab45abeffceb9e 0x4bcc1ffffe04789f
def z1048 : W := mkw 0x9dbcbb74bd577892 0x5ba7feffde4029a9 0x7fefffbbffffffff 0xfffffffffe647fff
def z1049 : W := mkw 0x99089a243c157090 0x0a837ed2de002009 0x5324bf99bdffb64d 0xf7fbffc0fe64701f
def z1050 : W := mkw 0x00bc313000460000 0x0020008214402889 0x778bcfbbbdb5ff8f 0x47ec29c73e64789f
def z1051 : W := mkw 0x19bcbb340c577010 0x02a21ed2de402889 0x53210d99adfda68f 0x47c81fc0fe64789f
def z1052 : W := mkw 0x014182024a01b408 0xa012181069068614 0xdd3ff897f7c1a5fd 0xeffb1838f9e7ff1c
def z1053 : W := mkw 0x014182024a01b408 0xa012181069068614 0x9c3ff0875240a1fc 0xe9f31838f9838f1c
def z1054 : W := mkw 0x020a500100ac040d 0x2000018234134452 0xf7dacfffbdb5dfaf 0x47ec29c73e7ff4f3
def z1055 : W := mkw 0x020a500100ac040d 0x2000018234134452 0xb6dac7ef1834dbae 0x41e429c73e1b84f3
def z1056 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xedcffa76f7835df3 0xbe3fe03f01fc7fe0
def z1057 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xaccff266520259f2 0xb837e03f01980fe0
def z1058 : W := mkw 0xe4b42178b1420982 0x5925e02d00e829a9 0xedcffe765a03fdf3 0xbc37e03f01f80fff
def z1059 : W := mkw 0xe4000048b1000982 0x5905e02d00a80120 0xedcefa7652035d71 0xbc37e03f01f80760
def z1060 : W := mkw 0x0108920008053000 0x000218925c000000 0x1a02602b12104110 0x80d329db38000000
def z1061 : W := mkw 0x0243400342a8840d 0xa01001002117c656 0xe5fd9fd4ec65beef 0x6d2c1024c79fcfff
def z1062 : W := mkw 0x99499a067e15b890 0xca137adb5d048204 0x5b27703bd6506150 0xa8d339fbf9840b0c
def z1063 : W := mkw 0x9808180434140890 0x4a0162cb14000000 0x1202402b10104100 0x00c029c338000000
def z1064 : W := mkw 0x99089a047e15b890 0x4a137adb5d048000 0xdb16f8bf96504559 0xe5fb39db39878000
def z1065 : W := mkw 0x98081a043c142890 0x4a0162db5c000000 0x1a02402b02104110 0x00c021db38000000
def z1066 : W := mkw 0x81008a0438013090 0x08037a5048000000 0x1a02600b12100110 0x80d329d838000000
def z1067 : W := mkw 0x6043040a42a88749 0xa018010021bfd614 0xc53d9bd4e5cfb4ed 0x7f28d620c1ffff1c
def z1068 : W := mkw 0x99089a043c153890 0x4a037adb5c000000 0xdf0ff83f521045f1 0xacf329fb39800f00
def z1069 : W := mkw 0x99089a043c153890 0x4a037adb5c000000 0x1200002900104000 0x00c029c338000000
def z1070 : W := mkw 0xfdbcbb5cbd573992 0x5b27faff5ce809a0 0x3ac2626b12135912 0x90d7e9df387800e0
def z1071 : W := mkw 0x19089a040c153010 0x02021ad25c000000 0x1a02600b12100110 0x80d309d838000000
def z1072 : W := mkw 0xe6b66159b1ea0d8f 0x7925e12d20fb4df2 0xeddffff67a27dfff 0xfd3fe03f07fbcff3
def z1073 : W := mkw 0x0202400100a8040d 0x2000010020134452 0x001005802824820c 0x410800000603c013
def z1074 : W := mkw 0x8108980430051090 0x08037ac214000000 0x1202602b10104100 0x80d329c338000000
def z1075 : W := mkw 0x6202440942a8874d 0x2018010021bfd452 0xe5dc9fd4adef9eef 0x772cd60407fff4f3
def z1076 : W := mkw 0xf9089e0c7e15bbd0 0x4a1b7adb5dac9000 0x5b06703b97da4150 0xb2d3ffdb39e43000
def z1077 : W := mkw 0x180812000c142800 0x4200009b5c000000 0x1a02402b12104110 0x00c029db38000000
def z1078 : W := mkw 0x99089a043c153890 0x4a037adb5c000000 0xbecaea6f12115db3 0x84f729df381804e0
def z1079 : W := mkw 0x99089a043c153890 0x4a037adb5c000000 0x1a00200902100010 0x80d309d838000000
def z1080 : W := mkw 0x8008100030040880 0x4801608b14000000 0x1a02602b12104110 0x80d329db38000000
def z1081 : W := mkw 0x66b6615981ea050f 0x3124812420fb4df2 0xe5dd9fd468279eef 0x7d2cc02407fbcff3
def z1082 : W := mkw 0xfdbcbb5cbd573992 0x5b27faff5ce809a0 0x5b07703b52124150 0xb8d3e9fb39e00b00
def z1083 : W := mkw 0x19089a040c153010 0x02021ad25c000000 0x1202402b10104100 0x00c029c338000000
def z1084 : W := mkw 0xe1028c0c72a99bd1 0x481b7b4901bdd000 0xcb16fbfeb7df5559 0xf73bffdb01fff000
def z1085 : W := mkw 0x61028c0c42a99351 0x001a1b4001bdd000 0xc3149bdca5df1449 0x7728dfc001fff000
def z1086 : W := mkw 0x0008100000040000 0x0000008214000000 0xb6caca6f10115da3 0x04e429c7381804e0
def z1087 : W := mkw 0x0202400100a8040d 0x2000010020134452 0xa4dacfe63825dfaf 0x452c2007061bc4f3
def z1088 : W := mkw 0xf9089a0c3c153990 0x4a037adb5ca80000 0xdb06fa7f12135551 0xb4f3e9db39f80000
def z1089 : W := mkw 0x19089a040c153810 0x42021adb5c000000 0x1a02402b02104110 0x00c009db38000000
def z1090 : W := mkw 0x9dbcbb54bd573892 0x5b27faff5c4009a0 0x3ecb602b521049b2 0x88d729ff38000fe0
def z1091 : W := mkw 0x99089a043c153090 0x0a037ad25c000000 0x1200200910100000 0x80d329c038000000
def z1092 : W := mkw 0x0008100000040000 0x0000008214000000 0x368ed3ab107e5b4c 0x71e4ffc73e000000
def z1093 : W := mkw 0x0202400100a8040d 0x2000010020134452 0xc1500c54ad8184a3 0x06080000007ff4f3
def z1094 : W := mkw 0x0008100000040000 0x0000008214000000 0x368a402b10304b04 0x00c429c73e000000
def z1095 : W := mkw 0x0202400100a8040d 0x2000010020134452 0x80500444080080a2 0x00000000001b84f3
def z1096 : W := mkw 0x0008100000040000 0x0000008214000000 0x368acbab30355f0d 0x45ec29c73e004000
def z1097 : W := mkw 0xfdbcbb5cbd577992 0x5ba7feffdee809a0 0xffeffbfff7ff5fff 0xfffffffffffc7fe0
def z1098 : W := mkw 0x19089a040c157010 0x02821ed2de000000 0x12200189a5fc020c 0x43c81fc0fe047000
def z1099 : W := mkw 0x0202400100a8040d 0x2000010020134452 0x80508fc4280594ab 0x45280000001bc4f3
def z1100 : W := mkw 0xfdbcbb5cbd577992 0x5ba7feffdee809a0 0xffeffa7f52335ff7 0xbcf7e9fffff80fe0
def z1101 : W := mkw 0x19089a040c157010 0x02821ed2de000000 0x1220000900300204 0x00c009c0fe000000
def z1102 : W := mkw 0x014182024a01b408 0xa012181069068614 0xdd3ffa97d643b5fd 0xfdfbd838f9e78f1c
def z1103 : W := mkw 0x014182024a01b408 0xa012181069068614 0x9c3b6087d640a1bc 0xc9db1838f9878f1c
def z1104 : W := mkw 0x020a500100ac040d 0x2000018234134452 0xf7dedfff3837dfef 0x75ece9c73e7bc4f3
def z1105 : W := mkw 0x020a500100ac040d 0x2000018234134452 0xb6da45ef3834cbae 0x41cc29c73e1bc4f3
def z1106 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x7faefbbb527f5f5d 0xfdf7fffffe600000
def z1107 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x3eaa61ab527c4b1c 0xc9d73ffffe000000
def z1108 : W := mkw 0x014182024a01b408 0xa012181069068614 0xdd3ff997f7cca5fd 0xeffb1e38f987ff1c
def z1109 : W := mkw 0x014182024a01b408 0xa012181069068614 0xdd3ff8175200a5f5 0xacf30838f9838f1c
def z1110 : W := mkw 0x020a500100ac040d 0x2000018234134452 0xb6dacfefbdfddfaf 0x47ec3fc73e1ff4f3
def z1111 : W := mkw 0x020a500100ac040d 0x2000018234134452 0xb6dace6f1831dfa7 0x04e429c73e1b84f3
def z1112 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x3eaef3abf7fe5b5c 0xfbfffffffe047000
def z1113 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x3eaef22b52325b54 0xb8f7e9fffe000000
def z1114 : W := mkw 0xfdbcbb5cbd577992 0x5ba7feffdee809a0 0xbeeff3ef527e5bfe 0xf9f7ffffff980fe0
def z1115 : W := mkw 0x19089a040c157010 0x02821ed2de000000 0x12249389007e124c 0x71e0dfc0fe000000
def z1116 : W := mkw 0xe1b6ad7cf2ebd3d3 0x08bbff6483fdf889 0xa6b9244c5830aa86 0x881729e4c79b889f
def z1117 : W := mkw 0xe4b42178b1424982 0x59a5e42d82e829a9 0xaceb64665a20ebb6 0x8817203fc7980fff
def z1118 : W := mkw 0xe400000831000980 0x5905600900a80120 0xc946fbf6b7cf5579 0xf73bf61b01fc7760
def z1119 : W := mkw 0x0008100000040000 0x0000008214000000 0x778edbbbb5ff5f4d 0x77ecffc73e647000
def z1120 : W := mkw 0x0202400100a8040d 0x2000010020134452 0xc1549fd4adcf94eb 0x7728d600007ff4f3
def z1121 : W := mkw 0x020850010004040c 0x2000008234020452 0x75cedfb3adefdfef 0x77ecd6073e6474f3
def z1122 : W := mkw 0xfdbcbb5cbd577992 0x5ba7feffdee809a0 0xbeeb606f52304bb6 0x88d729ffff980fe0
def z1123 : W := mkw 0x19089a040c157010 0x02821ed2de000000 0x53249b99a5ff164d 0x77e8dfc0fe647000
def z1124 : W := mkw 0x99089a44fe15f892 0x4a93feffdf048000 0xffbffbbfd67effdd 0xfdffffffff87881c
def z1125 : W := mkw 0x98081a44bc146892 0x4a81e6ffde000000 0x3a82432b023e5b10 0x10c4e7df3e000000
def z1126 : W := mkw 0x00b6217080ea4003 0x00a0852482516889 0xa6b98fcc7835be8f 0x4d2c29e4c61bc89f
def z1127 : W := mkw 0xf9bcbf7cfe57fbd2 0x4abbfeffdfecb889 0x7faff3bbd7fe7b5c 0xfbf7ffffffe4380c
def z1128 : W := mkw 0x180812000c142800 0x4200009b5c000000 0x3e8ac3ab12345b1c 0x41e429df3e000000
def z1129 : W := mkw 0xf9bcbb5cbc577992 0x4aa3feffdee80880 0xffaffbff527f5fdf 0xfdf7fffffff80880
def z1130 : W := mkw 0x19089a040c157810 0x42821edbde000000 0x1a2241ab027c431c 0x41c01fdbfe000000
def z1131 : W := mkw 0x9d089a44bd157892 0x5b87feffde000120 0x3eeef3ab527e5b7c 0xf9f7fffffe000760
def z1132 : W := mkw 0x99089a44bc157092 0x0a83fef6de000000 0x36acb389507e1a4c 0xf9f7ffe4fe000000
def z1133 : W := mkw 0x0008104080044002 0x008084a696000000 0x36aac3ab50345b0c 0x49e429e7fe000000
def z1134 : W := mkw 0x02b6613100ea040d 0x2020010020536cdb 0x80510c442801a4a3 0x04080000001bccff
def z1135 : W := mkw 0x0008100000040000 0x0000008214000000 0x1202c3ab10145108 0x41e029c338000000
def z1136 : W := mkw 0x0202400100a8040d 0x2000010020134452 0x8050084420010421 0x04080000001bc460
def z1137 : W := mkw 0x0008100000040000 0x0000008214000000 0x368ac7ab1834db8e 0x41e429c73e000093
def z1138 : W := mkw 0xfdbcbb7cbd577992 0x5ba7feffdee829a9 0xffefffff5a7fffff 0xfdf7fffffff80fff
def z1139 : W := mkw 0x19089a240c157010 0x02821ed2de002009 0x12200589087ca20c 0x41c01fc0fe00001f
def z1140 : W := mkw 0x0202400100a8040d 0x2000010020134452 0xa4d80c4428218ea7 0x040c0004061bc4f3
def z1141 : W := mkw 0xfdbcbb5cbd573992 0x5b27faff5ce809a0 0xffcffbff525f5dfb 0xfdf7ffff39f80fe0
def z1142 : W := mkw 0x19089a040c153010 0x02021ad25c000000 0x12000189005c0008 0x41c01fc038000000
def z1143 : W := mkw 0x99bcbb54bc577892 0x4aa3feffde400880 0x3eaff3ab527e5bde 0xf9f7fffffe000880
def z1144 : W := mkw 0x99089a043c157890 0x4a837edbde000000 0x1a26f3ab127e535c 0xf1f3ffdbfe000000
def z1145 : W := mkw 0x99089a64bc157892 0x4a83feffde002009 0x3eaef7ab5a7efb5c 0xf9f7fffffe00001f
def z1146 : W := mkw 0x99089a44bc153892 0x4a03faff5c000000 0x3e8ef3ab525e5958 0xf9f7ffff38000000
def z1147 : W := mkw 0xfd089a4cbd157992 0x5b87feffdea80120 0xffeefbff527f5f7d 0xfdf7fffffff80760
def z1148 : W := mkw 0x19089a448c157012 0x02829ef6de000000 0x36a80189407c0a0c 0x49c41fe4fe000000
def z1149 : W := mkw 0x00bc317080464002 0x00a084a696402889 0x36abc7ab5834fb8e 0x49e429e7fe00089f
def z1150 : W := mkw 0x02b6617180ea440f 0x20a08524a2536cdb 0xa4f90c446821aea7 0x0c0c0024c61bccff
def z1151 : W := mkw 0xfd089a0c3d153990 0x5b077adb5ca80120 0xdb46fbff125f5579 0xf5f3ffdb39f80760
def z1152 : W := mkw 0x19bcbb748c577012 0x02a29ef6de402889 0x36a90589487caa8e 0x49c41fe4fe00089f
def z1153 : W := mkw 0x81008a0438013090 0x08037a5048000000 0x1e2ef08b5250015c 0xe9f339f8f8000000
def z1154 : W := mkw 0x6043040a42a88749 0xa018010021bfd614 0xc11108548400a4a1 0x04080000019f8f1c
def z1155 : W := mkw 0x8108980430051090 0x08037ac214000000 0x368ae3ab10345b0c 0xc1f729c73e000000
def z1156 : W := mkw 0x6202440942a8874d 0x2018010021bfd452 0x80500c44280184a3 0x04080000019bc4f3
def z1157 : W := mkw 0xf9089a4cbc157992 0x4a83feffdea80000 0xbeaef3ef527e5b5c 0xf9f7ffffff980000
def z1158 : W := mkw 0x19089a448c157812 0x42829effde000000 0x3eaed3ab427e5b5c 0x79e4dffffe000000
def z1159 : W := mkw 0x9dbcbb54bd577892 0x5ba7feffde4009a0 0x7feffbbb527f5fff 0xfdf7fffffe600fe0
def z1160 : W := mkw 0x99089a043c157090 0x0a837ed2de000000 0x12202189107c020c 0xc1d33fc0fe000000
def z1161 : W := mkw 0x0008104080040002 0x000080a614000000 0x368ed3ab50365b4c 0x79e4e9e73e000000
def z1162 : W := mkw 0x02b6611100ea040d 0x2020010020534cd2 0xc1510c54280184a3 0x04080000007bccf3
def z1163 : W := mkw 0x0008100000040000 0x0000008214000000 0x120241ab1034430c 0x41c029c33e000000
def z1164 : W := mkw 0x0202400100a8040d 0x2000010020134452 0x8050044428008020 0x00080000001bc473
def z1165 : W := mkw 0x0008100000040000 0x0000008214000000 0x368acbab10355f8f 0x45e429c73e000080
def z1166 : W := mkw 0x0202400100a8040d 0x2000010020134452 0xa4d88e4428019ca3 0x042c0004001bc4f3
def z1167 : W := mkw 0xe400002831004980 0x5985640982a82129 0x886265e6bfece33c 0xc31b361bc79c777f
def z1168 : W := mkw 0x00bc315080460002 0x002080a614400880 0x778fdbbb50375fcf 0x7de4e9e73e600880
def z1169 : W := mkw 0x02b6615180ea040f 0x2020812420534cd2 0xe5dd9e5468039ce3 0x3c2cc024007bccf3
def z1170 : W := mkw 0xfd089a0c3d157990 0x5b877edbdea80120 0x9a6261ef127c433c 0xc1d33fdbff980760
def z1171 : W := mkw 0x19bcbb548c577012 0x02a29ef6de400880 0x77ad9b99407f1ecf 0x7de4dfe4fe600880
def z1172 : W := mkw 0x0000000000000000 0x0000000000000000 0xedeffff6fe65ffff 0xed3f303fc79c4fff
def z1173 : W := mkw 0x034bd2034aadb40d 0xa01219927d17c656 0x1210000900100000 0x00c009c038038000
def z1174 : W := mkw 0x020a500100ac040d 0x2000018234134452 0xfffffffffe75ffff 0xedff39ffff9fcfff
def z1175 : W := mkw 0x020a500100ac040d 0x2000018234134452 0x32d0076928355a02 0x00c429c73e1bc0e3
def z1176 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0xffaffbbfd67efffd 0xfdffffffff840f1c
def z1177 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x32800329003e5a00 0x10c4efc73e000000
def z1178 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0xcf3ffbdef7dfb5fd 0xff3bfff8c1ffff1c
def z1179 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0x02100348219f1000 0x1200efc0007bf000
def z1180 : W := mkw 0xfdbcbb7cbd577992 0x5ba7feffdee829a9 0x3eeef7eb7bff5b5e 0xfbf7fffffe7870e3
def z1181 : W := mkw 0x19089a040c153010 0x02021ad25c000000 0x1e2ef08b5250015c 0xe9f319f8f8000000
def z1182 : W := mkw 0xe4bc3178b1464982 0x59a5e4af96e829a9 0xffefffffffffffff 0xfffffffffffc7fff
def z1183 : W := mkw 0xe6b66179b1ea4d8f 0x79a5e52da2fb6dfb 0xedfffff6ffefffff 0xff3ff63fc7ffffff
def z1184 : W := mkw 0x014182024a01b408 0xa012181069068614 0xfdfffff7fe65ffff 0xedff383fff9fcfff
def z1185 : W := mkw 0x014182024a01b408 0xa012181069068614 0x59353011c6402050 0xa8d31838f9878b0c
def z1186 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0xbeeeffef7a7fdfff 0xfdfffffffe1844f3
def z1187 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x1a243009425a0050 0xb8d3dff8f8000000
def z1188 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0xe7defffebdffdfef 0xf73fffc707fff4f3
def z1189 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0x4314301885da0040 0xb213dfc001e7b000
def z1190 : W := mkw 0xfdbcbb7cbd577992 0x5ba7feffdee829a9 0x7faff3bbd7fe7b5c 0xfbf7ffffffe43b0c
def z1191 : W := mkw 0x19089a040c153010 0x02021ad25c000000 0x368ac3ab10345b0c 0x41e429c73e000000
def z1192 : W := mkw 0xf9089a4cbc157992 0x4a83feffdea80000 0xffaefbfff7ff5f5d 0xfffffffffffc7000
def z1193 : W := mkw 0x19089a448c157812 0x42829effde000000 0x3eaa402b42304b14 0x08c409fffe000000
def z1194 : W := mkw 0x9dbcbb74bd577892 0x5ba7feffde4029a9 0x3eeff7ab5a7efbfe 0xf9f7fffffe000fff
def z1195 : W := mkw 0x99089a043c153090 0x0a037ad25c000000 0x1204b389105e1048 0xf1f3ffc038000000
def z1196 : W := mkw 0x0008100000044000 0x0080048296000000 0x36aac3ab107c5b0c 0x41e43fc7fe000000
def z1197 : W := mkw 0x0202402100a8040d 0x200001002013645b 0x80500c44ad81a4a3 0x06080000001ff4ff
def z1198 : W := mkw 0x0008100000040000 0x0000008214000000 0x368ac22b10105900 0x00e429c738000000
def z1199 : W := mkw 0x0202400100a8040d 0x2000010020134452 0x80500844000104a3 0x04000000001b84e0
def z1200 : W := mkw 0x0008100000040000 0x0000008214000000 0x368ac7ab3834db0c 0x41ec29c73e004013
def z1201 : W := mkw 0x0202400100a8040d 0x2000010020134452 0x80500dc4282586af 0x45080000061bc4f3
def z1202 : W := mkw 0x0008102000044000 0x0080048296002009 0x36aac7abbdfcfb0c 0x43ec3fc7fe04701f
def z1203 : W := mkw 0x0202402100a8440d 0x20800500a213645b 0x80700dc4adeda6af 0x47081600c61ff4ff
def z1204 : W := mkw 0x0000000000000000 0x0000000000000000 0x8842606612004130 0x8013201b01980760
def z1205 : W := mkw 0x034bd2034aadb40d 0xa01219927d17c656 0x77bd9f99ec75becf 0x6dec19e4fe07c89f
def z1206 : W := mkw 0xe408100831040980 0x5905608b14a80120 0xbecae3ef12345b3c 0xc1f729df3f980760
def z1207 : W := mkw 0x0008100000040000 0x0000008214000000 0x3688838900341a0c 0x41e409c43e000000
def z1208 : W := mkw 0xe602400931a80d8d 0x7905610920bb4572 0x88526c663a01c5b3 0x841b201b019bc7f3
def z1209 : W := mkw 0x0202400100a8040d 0x2000010020134452 0x00100c0028018483 0x040800000003c093
def z1210 : W := mkw 0x8008100030040880 0x4801608b14000000 0x3e8ae3ab12345b1c 0xc1f729df3e000000
def z1211 : W := mkw 0x6602400901a8050d 0x3104010020bb4572 0x80500c44280184a3 0x04080000019bc7f3
def z1212 : W := mkw 0x0008100000040000 0x0000008214000000 0xb6cac3ef10345b2c 0x41e429c73e180460
def z1213 : W := mkw 0x0202400100a8040d 0x2000010020134452 0x80524c663801c5a3 0x04082003001bc4f3
def z1214 : W := mkw 0x99bcbb74bc577892 0x4aa3feffde402889 0x7faff7bbffff7b5e 0xfbf7fffffe64788f
def z1215 : W := mkw 0x99089a043c153890 0x4a037adb5c000000 0x1e0ae0ab1210411c 0xc1f329db38000000
def z1216 : W := mkw 0xe4b42178b1424982 0x59a5e42d82e829a9 0xedefff76ffef7ff3 0xbe37f63fc7fc7fef
def z1217 : W := mkw 0xe400000831000980 0x5905600900a80120 0x8c4ae866120045b1 0x8433201b01980760
def z1218 : W := mkw 0x00b4217080424002 0x00a0842482402889 0x75afdf93fdefbfcf 0x7fecde24fe64789f
def z1219 : W := mkw 0x00b4217080424002 0x00a0842482402889 0x61a51f10edefbec3 0x3e0cd624c664789f
def z1220 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0xd71efbdfb5df154d 0xf7fbffc039fff000
def z1221 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0xc3143b5ca5df1441 0xb61bf7c001fff000
def z1222 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xfdcffaf752035dff 0xfdf7e83f39f80fe0
def z1223 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xe9c53a7442035cf3 0xbc17e03f01f80fe0
def z1224 : W := mkw 0x00b4217080424002 0x00a0842482402889 0xe5bd9f94fdefbecf 0x7f2cde24c667f89f
def z1225 : W := mkw 0x00b4217080424002 0x00a0842482402889 0x65ad1710edefbac6 0x3a04d624c664789f
def z1226 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0xbebefbaf527e5f5d 0xfdfffffffe038000
def z1227 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x3eae732b427e5b54 0xb8d7f7fffe000000
def z1228 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xeddffaf652035dfb 0xfd3fe83f01fb8fe0
def z1229 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0x6dcf7272420359f2 0xb817e03f01f80fe0
def z1230 : W := mkw 0x8100880430011090 0x08037a4000000000 0x160ef38b105e114c 0xf1f3ffc038000000
def z1231 : W := mkw 0x6002040842a88749 0x2018010021bfd410 0xc1100854a58184a1 0x0608000001fff410
def z1232 : W := mkw 0x00b4217080424002 0x00a0842482402889 0xe5afdf96fdefbfef 0x7f2cd624c6647c9f
def z1233 : W := mkw 0x00b4217080424002 0x00a0842482402889 0x61a51790edefba4e 0x7b0cd624c664789f
def z1234 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0xbeaefbaf527e5ffd 0xfdf7fffffe000400
def z1235 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x3aa433a9427e5a5c 0xf9d7fffffe000000
def z1236 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0xc71efbdeb5df15e9 0xf73bffc001fff400
def z1237 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0x431433d8a5df1048 0xf31bffc001fff000
def z1238 : W := mkw 0xfdbcbb5cbd577992 0x5ba7feffdee809a0 0x7feff3fb527f5b5e 0xf9f7fffffff80be0
def z1239 : W := mkw 0x19089a040c157010 0x02821ed2de000000 0x162ac18b107c030c 0x41e01fc0fe000000
def z1240 : W := mkw 0x034bd2034aadb005 0x801219925d15c246 0x6be53778ee757a52 0xa81731ffc79c4bef
def z1241 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x7fafffbbfe7fffdf 0xfdfffffffe04489f
def z1242 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x1a02602b121a4110 0x90d3efdb38000000
def z1243 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0xe7bdbfdcfdffbecf 0xff3fffe4c7fff89f
def z1244 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0x8210204c119a0000 0x9213efc001fbb000
def z1245 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xedeffff6fe67ffff 0xfd3ff03fc7fc4fff
def z1246 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0x8842606612024130 0x9013e01b01f80760
def z1247 : W := mkw 0x0343c2034aa9b40d 0xa01219106917c656 0xc9753c54ee41a4f3 0xac1b1038c19fcfff
def z1248 : W := mkw 0x014992024a05b000 0x801218925d048204 0x7faff3bbd6747b5c 0xe9f739ffff840b0c
def z1249 : W := mkw 0x01bcb37088477002 0x00a29cb6de402889 0x7fafffbbffffffdf 0xfffffffffe64789f
def z1250 : W := mkw 0xe5bcb358b9473982 0x5927f8bf5ce809a0 0xffeffbff52775fff 0xfdf7f9fffff80fe0
def z1251 : W := mkw 0x0108920008053000 0x000218925c000000 0x122001890074020c 0x41c019c0fe000000
def z1252 : W := mkw 0x80000040b0000882 0x4801e02d00000000 0xedcffa7652035df3 0xbc37e03f01980fe0
def z1253 : W := mkw 0x1b4bda074ebdf41d 0xa2921fd2ff17c656 0x12300589ac7ca20c 0x41c81fc0fe07c01f
def z1254 : W := mkw 0x02f76173c2eac40f 0xa0b08524a357eedf 0xe5fd9fd4edefbeef 0x7f2cd624c7ffffff
def z1255 : W := mkw 0xe6f7615bf3ea8d8f 0xf935e12d21ffcff6 0xeddffe76fe03fdf3 0xbc3fe03f01ffcfff
def z1256 : W := mkw 0x0243400342a8840d 0xa01001002117c656 0x00100400ac00a000 0x000800000007c01f
def z1257 : W := mkw 0xfcb4295cb5524992 0x5ba5e66d82e809a0 0xedcffa76520b5df3 0xbc37e63f01f80fe0
def z1258 : W := mkw 0x64b4211801420100 0x1124000000e809a0 0xedcffa7652015df3 0xac37203f01f80fe0
def z1259 : W := mkw 0x0000000000000000 0x0000000000000000 0x65ad9f90edefbecf 0x7f2cd624c664789f
def z1260 : W := mkw 0xe34bde0f7aadb7dd 0xa81b7bd27dbfd656 0x9a52606f12104130 0x80d329db399b8760
def z1261 : W := mkw 0x81089a0438053090 0x08037ad25c000000 0x3eaef3ab527e5b5c 0xf9f7fffffe000000
def z1262 : W := mkw 0x6243440b42a8874d 0xa018010021bfd656 0xc1510c54ad81a4a3 0x0608000001ffffff
def z1263 : W := mkw 0xe000000830000180 0x0801600000a80000 0xedcffa7652035df3 0xbc37e03f01f80fe0
def z1264 : W := mkw 0x034bde074aadb65d 0xa01a1bd27d17d656 0x12300589adfca20c 0x43c81fc0fe07f01f
def z1265 : W := mkw 0xf9089e4cbc157bd2 0x4a8bfeffdea81000 0x3eaef3ab53fe5b5c 0xfbf7fffffe603000
def z1266 : W := mkw 0x190892408c157802 0x42829cbfde000000 0x3eaef3ab52745b5c 0xe9f739fffe000000
def z1267 : W := mkw 0xe4b42d5cb1420bd2 0x592de26d00e819a0 0xedcffa76538b5df3 0xbe37e63f01f83fe0
def z1268 : W := mkw 0x04b4215081420802 0x5124802d004009a0 0xedcffa7652015df3 0xac37203f01980fe0
def z1269 : W := mkw 0x00b4217080424002 0x00a0842482402889 0xedeffff6ffefffff 0xff3ff63fc7fc7fff
def z1270 : W := mkw 0x00b4217080424002 0x00a0842482402889 0x00200580adeea20c 0x5308d600c664701f
def z1271 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0xffeffbff527f5fff 0xfdf7ffffff980fe0
def z1272 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x12200189007e020c 0x51c0dfc0fe000000
def z1273 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0xefdffbfef7df5dfb 0xff3fffff01ffffe0
def z1274 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0x02100188a5de0008 0x5308dfc00067f000
def z1275 : W := mkw 0x81089240b8053882 0x4803f8bf5c000000 0x3eaef3ab52765b5c 0xf9f7f9fffe000000
def z1276 : W := mkw 0x66f7611b43ea850d 0xb134010021ffcff6 0xc1510c54ac01a4a3 0x0408000001ffcfff
def z1277 : W := mkw 0x03fff373caeff40f 0xa0b29db6ff57eedf 0x77bd9f99edffbecf 0x7fecdfe4fe67f89f
def z1278 : W := mkw 0xfdbcbb5cbd577992 0x5ba7feffdee809a0 0x3eaef3ab527e5b5c 0xf9f7fffffe600000
def z1279 : W := mkw 0x19089a040c157010 0x02821ed2de000000 0x3eaef3ab527c5b5c 0xe9f73ffffe000000
def z1280 : W := mkw 0x0108920008053000 0x000218925c000000 0xffeffbff52755fff 0xedf739ffff980fe0
def z1281 : W := mkw 0x0243400342a8840d 0xa01001002117c656 0xeddffe76fe01fdf3 0xac3f203f019fcfff
def z1282 : W := mkw 0x99bcbb74bc577892 0x4aa3feffde402889 0x3eaeffab7bffdfdf 0xfffffffffe607093
def z1283 : W := mkw 0x99089a043c153890 0x4a037adb5c000000 0x1a26702b52504150 0xa8d339fbf8000000
def z1284 : W := mkw 0xe4b42178b1424982 0x59a5e42d82e829a9 0xedcffff67bafdfff 0xff3fe63f07f87ff3
def z1285 : W := mkw 0xe400000831000980 0x5905600900a80120 0xc947707652004170 0xa813203b01980f60
def z1286 : W := mkw 0xe1028e0c7aa9b3d1 0x081b7b5049bdd000 0xcb34bbdcf7df1459 0xff3bfff8c1fff000
def z1287 : W := mkw 0xe0020c0c72a883d1 0x0819634001bdd000 0xc3108bdcb59f1409 0x5728efc001fff000
def z1288 : W := mkw 0x99499a067e15b890 0xca137adb5d048204 0x1a02602b12104110 0x80d329db39800300
def z1289 : W := mkw 0xfdfdbb5eff57f992 0xdbb7feffdfec8ba4 0xffeffbffd67f7fff 0xfdf7fffffffc0fec
def z1290 : W := mkw 0x19499a064e15f010 0x82921ed2df048204 0x12200189847c220c 0x41c01fc0fe04000c
def z1291 : W := mkw 0xe1438c0e72a993d1 0x881b7b4001bdd204 0xc315bbdcb5df3449 0xf73bffc001fffb0c
def z1292 : W := mkw 0xe1028c0c30a913d1 0x080b7b4000b95000 0x8214bbcc31df1449 0xf73bffc0007bf000
def z1293 : W := mkw 0x98bc3974b4564892 0x4aa1e6ef96402889 0x77afdfbbfdffffcf 0x7fecffe7fe64789f
def z1294 : W := mkw 0xfcbc395cb5564992 0x5ba5e6ef96e809a0 0xffcffbff523f5fff 0xfdf7efff3ff80fe0
def z1295 : W := mkw 0x1808180404144010 0x028006c296000000 0x12000189003c020c 0x41c00fc03e000000
def z1296 : W := mkw 0x99089a44fe15f892 0x4a93feffdf048000 0x7faef3bbd67e5b5c 0xf9f7ffffff840000
def z1297 : W := mkw 0x98081a44bc146892 0x4a81e6ffde000000 0x3eaac3ab523e5b1c 0x59e4effffe000000
def z1298 : W := mkw 0x99499a46bc157892 0xca83feffde000204 0x3eaff3ab527e7b5c 0xf9f7fffffe000b0c
def z1299 : W := mkw 0x99089844b4155892 0x4a83feef96000000 0x368ef3ab107e5b4c 0xf1f7ffc73e000000
def z1300 : W := mkw 0x00b4217080424002 0x00a0842482402889 0x6dadbf90efefbedf 0xff3fd63cc7e47b9f
def z1301 : W := mkw 0x00b4217080424002 0x00a0842482402889 0x24a88f80adefbe8f 0x572cd604c664709f
def z1302 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x7faff3bb527e5b5c 0xf9f7ffffff800b00
def z1303 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x36aac3ab107e5b0c 0x51e4ffc7fe000000
def z1304 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0xcb15bbdcf7df1459 0xff3bfff801fffb00
def z1305 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0x82108bccb5df1409 0x5728ffc0007ff000
def z1306 : W := mkw 0x99499a46fe15f892 0xca93feffdf048204 0x3eaef3abd67e7b5c 0xf9f7fffffe04000c
def z1307 : W := mkw 0x98081844b4144892 0x4a81e6ef96000000 0x3e8ef3ab523e5b5c 0xf9f7efff3e000000
def z1308 : W := mkw 0xe1438e0e7aa9b3d1 0x881b7b5049bdd204 0xc334bbdcb5df3449 0xf73bffc0c1fff00c
def z1309 : W := mkw 0xe0020c0c30a803d1 0x0809634000b95000 0xc314bbdc319f1449 0xf73befc001fbf000
def z1310 : W := mkw 0xfdbcbb5cbd577992 0x5ba7feffdee809a0 0xbeeefbef527f5fff 0xfdf7fffffe7804e0
def z1311 : W := mkw 0x19089a040c157010 0x02821ed2de000000 0x1a243189427c025c 0xe9d31ff8fe000000
def z1312 : W := mkw 0xfcbc395cb5564992 0x5ba5e6ef96e809a0 0xb6cacbef103f5faf 0x55e4efc73e7804e0
def z1313 : W := mkw 0x19499a064e15f010 0x82921ed2df048204 0x5b253199c67c225c 0xe9d31ff8ff840b0c
def z1314 : W := mkw 0x99bcbb74bc577892 0x4aa3feffde402889 0x7faffbbbd7feffdd 0xfffffffffe64381c
def z1315 : W := mkw 0x99089a043c153890 0x4a037adb5c000000 0x3a82632b12345b10 0x80d729df3e000000
def z1316 : W := mkw 0xe4b42178b1424982 0x59a5e42d82e829a9 0xedeffaf6d7cbfdff 0xff3ff63fc1fc3ffc
def z1317 : W := mkw 0xe400000831000980 0x5905600900a80120 0xa8c2626612015932 0x8017201f019807e0
def z1318 : W := mkw 0xe302cc0d72a993d5 0x081b7b4001bdd042 0xc354bfdcbddf144b 0xf73bffc001fff0e3
def z1319 : W := mkw 0xe1008c0c720193d0 0x081b7a4001ac9000 0xc314bb9c95de1449 0xf73bffc001e7b000
def z1320 : W := mkw 0x9b08da45bc157896 0x4a83feffde000042 0x3eeef7ab5a7e5b5e 0xf9f7fffffe0000e3
def z1321 : W := mkw 0x99008a44bc117892 0x4a83fe7dca000000 0x1e2ef38b525e115c 0xf9f3fff8f8000000
def z1322 : W := mkw 0xf9089e4cfe15fbd2 0x4a9bfeffdfac9000 0xffbefbbfd7fe5f5d 0xffffffffffe7b000
def z1323 : W := mkw 0x180812408c146802 0x428084bfde000000 0x3eaa432b42345b14 0x08c421fffe000000
def z1324 : W := mkw 0x00b4217080424002 0x00a0842482402889 0x65ed9ff0edeffecf 0x7f2cf627c67c78ff
def z1325 : W := mkw 0x00b4217080424002 0x00a0842482402889 0x452d9d90edeea6cd 0x7f28d620c664781f
def z1326 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x3eeef3eb527f5b5e 0xf9f7fffffe1800e0
def z1327 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x1e2ef18b527e035c 0xf9f3dff8fe000000
def z1328 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0xe3d4bbfcb5df5c4b 0xf73fffc701fff0e0
def z1329 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0xc314b99cb5de0449 0xf73bdfc001e7f000
def z1330 : W := mkw 0xfdbcbb5cbd577992 0x5ba7feffdee809a0 0xffaffbbf527e5ffd 0xfdf7ffffffe00f00
def z1331 : W := mkw 0x19089a040c157010 0x02821ed2de000000 0x32a003a9007c5a0c 0x41c43fc7fe000000
def z1332 : W := mkw 0xe4b42178b1424982 0x59a5e42d82e829a9 0xedcfff76ffaffff3 0xbe3fe63f07fc7fff
def z1333 : W := mkw 0xe400000831000980 0x5905600900a80120 0x8c4ef06652004170 0xa833203b01980760
def z1334 : W := mkw 0x00b4217080424002 0x00a0842482402889 0x6dafff92ffefbfdf 0xff3fd63cc664789f
def z1335 : W := mkw 0x00b4217080424002 0x00a0842482402889 0x61a10f90adefbe8f 0x570cd604c664789f
def z1336 : W := mkw 0x020a500100ac040d 0x2000018234134452 0xbedeffef7a35dfff 0xedff29ff3e1bc4f3
def z1337 : W := mkw 0x020a500100ac040d 0x2000018234134452 0xb2d00fed2835deaf 0x45cc29c73e1bc4f3
def z1338 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0xcf1efbdef7df1559 0xff3bfff801fff000
def z1339 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0xc3100bdca5df1409 0x5708ffc001fff000
def z1340 : W := mkw 0xe1028e0c7aa9b3d1 0x081b7b5049bdd000 0xd334bbddb5df144d 0xf7fbffc0f9fff000
def z1341 : W := mkw 0xe0020c0c72a883d1 0x0819634001bdd000 0xc314bb5cb59f1441 0xb63be7c001fff000
def z1342 : W := mkw 0x98491846f614cc9a 0xea91e6efb7068614 0xe3910b3c843efea1 0x140ce7c707878f1c
def z1343 : W := mkw 0x610286084aa9b341 0x001a191049bdd000 0xdd3ef8d7f7c1055d 0xeffb1838f9fff000
def z1344 : W := mkw 0xe4b42158b1424982 0x59a5e42d82e809a0 0xedeffbf6d66fffff 0xfd3ff63fc7fc0ffc
def z1345 : W := mkw 0xe4b4211831420980 0x5925600900e809a0 0x8842606612014132 0x8013201b01f807e0
def z1346 : W := mkw 0x8141880672019498 0xa8137a4021068614 0xc315bb9c945eb4e9 0xf53bffc001878f1c
def z1347 : W := mkw 0xe4b42178b1424982 0x59a5e42d82e829a9 0xedeffff67bef5fff 0xff37f63fc7f87fe3
def z1348 : W := mkw 0xe400000831000980 0x5905600900a80120 0xc9436876120045b1 0x8413201b01980f60
def z1349 : W := mkw 0x024b500300ac040d 0xa000018234134656 0xb6dbcfef3835ffaf 0x45ec29c73e1bcfff
def z1350 : W := mkw 0x020a500100ac0005 0x0000018214114042 0xb6dacfef38355f0f 0x45ec29c73e1bc0e3
def z1351 : W := mkw 0x00b4217080424002 0x00a0842482402889 0xe5ad9f94edefbeef 0x7f2cd624c7e47f9f
def z1352 : W := mkw 0x00b4217080424002 0x00a0842482402889 0x24ac9780edefba4e 0x7b2cd624c664709f
def z1353 : W := mkw 0x020a500100ac040d 0x2000018234134452 0xf7dbcfff3835dfaf 0x45ec29c73f9bcff3
def z1354 : W := mkw 0x020a500100ac040d 0x2000018234134452 0x36dac7eb3835db0e 0x41ec29c73e1bc0f3
def z1355 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0xc315bbdcb5df14e9 0xf73bffc001ffff00
def z1356 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0x0214b3c8b5df1048 0xf33bffc0007ff000
def z1357 : W := mkw 0xe4b42178b1420982 0x5925e02d00e829a9 0xedeffef6ffc3fdff 0xff3ff03fc1fc7fff
def z1358 : W := mkw 0xe4000048b1000982 0x5905e02d00a80120 0xa8c2626612025930 0x9017e01f01980760
def z1359 : W := mkw 0xe4b4295cb1420992 0x5925e26d00e809a0 0xefcffb7e521f5df3 0xbc37e7ff01f80fe0
def z1360 : W := mkw 0x64b4215881420902 0x5124802d00e809a0 0xedcff87652014df3 0xac37003f01f80fe0
def z1361 : W := mkw 0x99bcbb74bc577892 0x4aa3feffde402889 0x3eaff7ab7bfffbde 0xfbf7fffffe60789f
def z1362 : W := mkw 0x99089a043c153890 0x4a037adb5c000000 0x1a06f0ab12504158 0xe1f339db38000000
def z1363 : W := mkw 0xe4b42178b1424982 0x59a5e42d82e829a9 0xedefff767baffff7 0xbe37e63fc7f87fff
def z1364 : W := mkw 0xe400000831000980 0x5905600900a80120 0xc946f87612004571 0xa433201b01980760
def z1365 : W := mkw 0x0108900000051000 0x0002188214000000 0x368ef3ab10745b4c 0xe1f739c73e000000
def z1366 : W := mkw 0x0202400142a8840d 0x201001002117c452 0xc1500c54ac0184a3 0x04080000019fc4f3
def z1367 : W := mkw 0x0008100000040000 0x0000008214000000 0x368a432b00345b04 0x00c421c73e000000
def z1368 : W := mkw 0x0202400100a8040d 0x2000010020134452 0x00400440280180a2 0x00000000001844f3
def z1369 : W := mkw 0x99089a047e15b890 0x4a137adb5d048000 0x9a12602f12104110 0x80d329db39838000
def z1370 : W := mkw 0x0008100000040000 0x0000008214000000 0xb69acbaf10345f0d 0x45ec29c73e038000
def z1371 : W := mkw 0xfdbcbb5cff57f992 0x5bb7feffdfec89a0 0xfffffbffd67f5fff 0xfdffffffffff8fe0
def z1372 : W := mkw 0x19089a044e15f010 0x02921ed2df048000 0x12300189847c020c 0x41c81fc0fe078000
def z1373 : W := mkw 0x98bc3b74bc566892 0x4aa1e6ffde402889 0x7fafdfbbefffffdf 0x7fecf7fffe64789f
def z1374 : W := mkw 0x0202400100a8040d 0x2000010020134452 0x80508cc4380184ab 0x45280800001bc4f3
def z1375 : W := mkw 0xfcbc3b5cbd566992 0x5ba5e6ffdee809a0 0xffeffb7f523f5ff7 0xbcf7e7fffff80fe0
def z1376 : W := mkw 0x18081a040c146010 0x028006d2de000000 0x12200109003c0204 0x00c007c0fe000000
def z1377 : W := mkw 0x00b4217080424002 0x00a0842482402889 0xe5adbf94fdefbecf 0xff3fd624c7e4789f
def z1378 : W := mkw 0x00b4217080424002 0x00a0842482402889 0x24a90780edefba8e 0x5b0cd624c664789f
def z1379 : W := mkw 0x020a500100ac040d 0x2000018234134452 0xf7deffff3835dfef 0xe5ff29c73f9bc4f3
def z1380 : W := mkw 0x020a500100ac040d 0x2000018234134452 0x36da47eb2835dbae 0x41cc29c73e1bc4f3
def z1381 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0xffaefbbf527e5f5d 0xfdf7ffffff800000
def z1382 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x3eaa43ab427e5b1c 0x59c4fffffe000000
def z1383 : W := mkw 0x99089a44fe15f892 0x4a93feffdf048000 0x3ebef3abd67e5b5c 0xf9fffffffe078000
def z1384 : W := mkw 0x98081a44bc146892 0x4a81e6ffde000000 0x3eaef32b523e5b54 0xb8f7e7fffe000000
def z1385 : W := mkw 0xfdbcbb5cbd577992 0x5ba7feffdee809a0 0x3eeff3eb527f5bfe 0xf9f7fffffe780fe0
def z1386 : W := mkw 0x19089a040c157010 0x02821ed2de000000 0x1224b189107c024c 0xe1f31fc0fe000000
def z1387 : W := mkw 0xe0430e0e38a827d9 0xa809635068bb5614 0x1e2b434b639fb1b4 0x1ac0e7f8f8787f1c
def z1388 : W := mkw 0x0108900042059000 0x0012188215048000 0xf79efbbf94745f4d 0xe5ff39c73f878000
def z1389 : W := mkw 0x0302c00142a9940d 0x201219002117c452 0xc154bcd4bc4184eb 0xe53b1800019fc4f3
def z1390 : W := mkw 0xfcbc3b5cbd566992 0x5ba5e6ffdee809a0 0x3eeb436b423f5bb6 0x18c4e7fffe780fe0
def z1391 : W := mkw 0x19089a044e15f010 0x02921ed2df048000 0xd334b99d947c064d 0xe5fb1fc0ff878000
def z1392 : W := mkw 0x020a500100ac040d 0x2000018234134452 0xf7ffdffffdffffef 0x7fecffe7fe7ffcff
def z1393 : W := mkw 0x020a500100ac040d 0x2000018234134452 0xb2d2446f18304b22 0x00c429c73e1b84e3
def z1394 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x7faffbbbf7ffffdd 0xfffffffffe64781c
def z1395 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x3a82602b12304b10 0x80d729df3e000000
def z1396 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xedeffbf6f7cffdff 0xff3ff63fc1fc7ffc
def z1397 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xa8c2606612004932 0x8017201f019807e0
def z1398 : W := mkw 0x0000000000000000 0x0000000000000000 0x160ac38b1014110c 0x41e029c038000000
def z1399 : W := mkw 0xe1438e0e7aa9b7d9 0xa81b7b5069bfd614 0xc9353854e7cba4f1 0xbe1bd638c1ffff1c
def z1400 : W := mkw 0x0002000000a80409 0x2000010020134410 0x80100844200184a1 0x04080000001bc410
def z1401 : W := mkw 0xe1418e0e7a01b3d0 0x881b7a5049ac9204 0x5f2ff39bd7de315c 0xfbf3fff8f9e43b0c
def z1402 : W := mkw 0xf9499e4efe15fbd2 0xca9bfeffdfac9204 0x7faff3bbd7fe7b5c 0xfbf7ffffffe43b0c
def z1403 : W := mkw 0x1808104084144802 0x428084af96000000 0x368ac3ab10345b0c 0x41e429c73e000000
def z1404 : W := mkw 0x81b4ab74b8437092 0x08a3fe74ca402889 0x7fafff9bffffbfdf 0xfffffffcfe64789f
def z1405 : W := mkw 0x020a500100ac040d 0x2000018234134452 0xa0d00c642821cea3 0x040c0007061bc4f3
def z1406 : W := mkw 0xe5b4ab5cb9433992 0x5927fa7d48e809a0 0xffeffbff525f5dff 0xfdf7fffff9f80fe0
def z1407 : W := mkw 0x01008a0408013010 0x00021a5048000000 0x12200189005c000c 0x41c01fc0f8000000
def z1408 : W := mkw 0x60f7257ac2eac74b 0xa0b88524a3fffe9d 0xe5bd9fd4edefbeef 0x7f2cd624c7ffff9f
def z1409 : W := mkw 0x0208500100040004 0x0000008214000042 0x36cac7ab18345b0e 0x41e429c73e0000e3
def z1410 : W := mkw 0xe4f7255af3ea8fcb 0xf93de12d21ffdfb4 0xeddffa76f783fdf3 0xbe3fe03f01fffffc
def z1411 : W := mkw 0x0043040242a88649 0xa01801002117d614 0x00100000a580a000 0x020800000007f01c
def z1412 : W := mkw 0xe1008a0c38013190 0x08037a5048a80000 0xdf2ffbdf525f15fd 0xfdf3fff8f9f80f00
def z1413 : W := mkw 0xe043040a72a887c9 0xa819610021bfd614 0xcd1ffa56f783b5f1 0xbe3be03801ffff1c
def z1414 : W := mkw 0xf9089a4cbc157992 0x4a83feffdea80000 0xffaffbff527f5ffd 0xfdf7fffffff80f00
def z1415 : W := mkw 0x19089a448c157812 0x42829effde000000 0x32a001a9007c4a0c 0x41c41fc7fe000000
def z1416 : W := mkw 0x81008a44b8013892 0x4803fa7d48000000 0x3eaef3ab525e595c 0xf9f7fffff8000000
def z1417 : W := mkw 0x64f7251a43ea8749 0xb13c010021ffdfb4 0xc1510854a581a4a3 0x0608000001fffffc
def z1418 : W := mkw 0x04b4217081424802 0x51a4842d824029a9 0x65ed9fb0edeffecf 0x7f2cd627c66478ff
def z1419 : W := mkw 0x0000002000004000 0x0080040082002009 0x452d9f90edefb6cd 0x7f28d620c664781f
def z1420 : W := mkw 0x9dbcbb54bd577892 0x5ba7feffde4009a0 0x3eeef3ab527e5b5e 0xf9f7fffffe0000e0
def z1421 : W := mkw 0x99089a043c157090 0x0a837ed2de000000 0x1e2ef38b527e135c 0xf9f3fff8fe000000
def z1422 : W := mkw 0x99bcbb74bc577892 0x4aa3feffde402889 0x7faeffbbffff5f5f 0xfffffffffe647083
def z1423 : W := mkw 0x99089a043c153890 0x4a037adb5c000000 0x1e2a602b52104114 0x88d329fbf8000000
def z1424 : W := mkw 0xe4b42178b1424982 0x59a5e42d82e829a9 0xedcffff6ffef5ffb 0xff3ff63f07fc7fe3
def z1425 : W := mkw 0xe400000831000980 0x5905600900a80120 0x8c4b6066520041b0 0x8813203b01980f60
def z1426 : W := mkw 0x0008120008042000 0x000000925c000000 0x3eaac3ab52345b1c 0x49e429fffe000000
def z1427 : W := mkw 0x0243400300a8040d 0xa000010020134656 0x80510c442801a4a3 0x04080000001bcfff
def z1428 : W := mkw 0x00b4217080424002 0x00a0842482402889 0x6dafdf92efefbfff 0x7f2cd63cc6647f9f
def z1429 : W := mkw 0x00b4217080424002 0x00a0842482402889 0x61a49f90adefbe4f 0x772cd604c664709f
def z1430 : W := mkw 0x020a500100ac040d 0x2000018234134452 0xbedbcfef7a35dfbf 0x4dec29ff3e1bcff3
def z1431 : W := mkw 0x020a500100ac040d 0x2000018234134452 0xb2d08fed3835de0f 0x45ec29c73e1bc0f3
def z1432 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x3eaff3ab527e5bfc 0xf9f7fffffe000f00
def z1433 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x32a4b3a9107e5a4c 0xf1f7ffc7fe000000
def z1434 : W := mkw 0xfdbcbb5cbd577992 0x5ba7feffdee809a0 0xffeefbff527f5f5f 0xfdf7fffffff800e0
def z1435 : W := mkw 0x19089a040c157010 0x02821ed2de000000 0x1e2a418b427c031c 0x49c01ff8fe000000
def z1436 : W := mkw 0x99bcbb74bc577892 0x4aa3feffde402889 0x7fafffbbde7effdf 0xfdfffffffe04089f
def z1437 : W := mkw 0x99089a043c153890 0x4a037adb5c000000 0x1a02632b121e5110 0x90d3efdb38000000
def z1438 : W := mkw 0xe4b42178b1424982 0x59a5e42d82e829a9 0xedeffef6de63ffff 0xfd3ff03fc7fc0fff
def z1439 : W := mkw 0xe400000831000980 0x5905600900a80120 0x8842626612035130 0x9013e01b01f80760
def z1440 : W := mkw 0x8008180430040090 0x080162c214000000 0x368ac3ab103e5b0c 0x51e4efc73e000000
def z1441 : W := mkw 0x6202440900a8074d 0x2008010020bb5452 0x80500c44298184a3 0x06080000007bf4f3
def z1442 : W := mkw 0xf9089a4cbc157992 0x4a83feffdea80000 0x3eaef3eb527f5b5c 0xf9f7fffffe780000
def z1443 : W := mkw 0x19089a448c157812 0x42829effde000000 0x3eaef1ab527c4b5c 0xe9f71ffffe000000
def z1444 : W := mkw 0x04b4217081424802 0x51a4842d824029a9 0xedefffb6ffefffff 0xff3fd63fc7e47fff
def z1445 : W := mkw 0x0000002000004000 0x0080040082002009 0x00200780adefb20c 0x5308d600c664701f
def z1446 : W := mkw 0x9dbcbb54bd577892 0x5ba7feffde4009a0 0xffeffbbf527e5fff 0xfdf7ffffff800fe0
def z1447 : W := mkw 0x99089a043c157090 0x0a837ed2de000000 0x12200389007e120c 0x51c0ffc0fe000000
def z1448 : W := mkw 0x99bcbb74bc577892 0x4aa3feffde402889 0x3eaef7abfffffb5e 0xfbfffffffe64709f
def z1449 : W := mkw 0x99089a043c153890 0x4a037adb5c000000 0x1e0ef02b52104150 0xa8f329fb38000000
def z1450 : W := mkw 0x0008100000040000 0x0000008214000000 0x3e8ef3ab52345b5c 0xe9f729ff3e000000
def z1451 : W := mkw 0x0202400100a8040d 0x2000010020134452 0xc1510c54280184a3 0x04080000019bcff3
def z1452 : W := mkw 0x0008100000040000 0x0000008214000000 0x328003a900345a0c 0x41c429c73e000000
def z1453 : W := mkw 0x0202400100a8040d 0x2000010020134452 0x0050044028018002 0x00080000001bc0f3
def z1454 : W := mkw 0x99089a043c153890 0x4a037adb5c000000 0x9a02602f12104130 0x80d329db39800700
def z1455 : W := mkw 0x0008100000040000 0x0000008214000000 0xb68acbaf10345fad 0x45e429c73e000400
def z1456 : W := mkw 0x99bcbb74bc577892 0x4aa3feffde402889 0x77ad9fb9edfffecf 0x7fecffe7fe64789f
def z1457 : W := mkw 0x0202400100a8040d 0x2000010020134452 0x845acc46380185a3 0x04280000001bc4f3
def z1458 : W := mkw 0xe5f5a35afb43bd8a 0xf937f83d69ee8fb4 0x30f002e18443f80e 0x51ccf807f87f80fc
def z1459 : W := mkw 0x0008100000040000 0x0000008214000000 0xff8ffbbf52345ffd 0xedf729ff3f800f00
def z1460 : W := mkw 0x0202400100a8040d 0x2000010020134452 0xcd5ffc567a0185f3 0xac3b0038019bcff3
def z1461 : W := mkw 0xfdbcbb5cbd577992 0x5ba7feffdee809a0 0x32e003e9007f5a0e 0x51c4ffc7fe7800e0
def z1462 : W := mkw 0x19089a040c157010 0x02821ed2de000000 0xdf2ff99f527c07fd 0xedf31ff8ff800f00
def z1463 : W := mkw 0x99bcbb54bc577892 0x4aa3feffde400880 0x7faffbbbd67fffdf 0xfdfffffffe64089c
def z1464 : W := mkw 0x99089a043c157890 0x4a837edbde000000 0x1a02612b123c4310 0x80d32fdb3e000000
def z1465 : W := mkw 0xfdfdbb5eff57f992 0xdbb7feffdfec8ba4 0x7faff3bbd67e7b5c 0xf9f7ffffffe40b0c
def z1466 : W := mkw 0x1808180404144010 0x028006c296000000 0x368ac3ab103c5b0c 0x41e42fc73e000000
def z1467 : W := mkw 0xf9089a4cfe15f992 0x4a93feffdfac8000 0xffbefbffd67f5f5d 0xfdffffffffff8000
def z1468 : W := mkw 0x18081a448c146812 0x428086ffde000000 0x3eaa412b423c4b14 0x08c407fffe000000
def z1469 : W := mkw 0x99bcbb74bc577892 0x4aa3feffde402889 0x7fafffbb7bff5fdf 0xfff7fffffe607883
def z1470 : W := mkw 0x99089a043c153890 0x4a037adb5c000000 0x1a2260ab1250411c 0xc1d339dbf8000000
def z1471 : W := mkw 0x0108920008053000 0x000218925c000000 0x36aac3ab10745b0c 0x41e439c7fe000000
def z1472 : W := mkw 0x0243400342a8840d 0xa01001002117c656 0x80500c44ac01a4a3 0x04080000001fc4ff
def z1473 : W := mkw 0x81008a0438013090 0x08037a5048000000 0x1224b389105e104c 0xf1f3ffc0f8000000
def z1474 : W := mkw 0x6043040a42a88749 0xa018010021bfd614 0xc1100854a581a401 0x0608000001fff01c
def z1475 : W := mkw 0x99089a64bc157892 0x4a83feffde002009 0x7fafffbbfffeffdd 0xfffffffffe04781f
def z1476 : W := mkw 0x99089a44bc153892 0x4a03faff5c000000 0x3a82622b12125910 0x90d7e9df38000000
def z1477 : W := mkw 0xe4bc3158b1460982 0x5925e0af14e809a0 0x36cac3eb10375b0e 0x51e4e9c73e7800e0
def z1478 : W := mkw 0x0008100000040000 0x0000008214000000 0x160ac18b1034030c 0x41e009c03e000000
def z1479 : W := mkw 0xe6b66159b1ea0d8f 0x7925e12d20fb4df2 0xa0d00e642803dca3 0x140ce007007bc4f3
def z1480 : W := mkw 0x0202400100a8040d 0x2000010020134452 0x80100c04280084a1 0x040800000003c413
def z1481 : W := mkw 0x80081040b0040882 0x4801e0af14000000 0x368ac3ab10365b0c 0x51e4e9c73e000000
def z1482 : W := mkw 0x66b6611901ea050d 0x3124010020fb4df2 0x80500c44280184a3 0x04080000007bc4f3
def z1483 : W := mkw 0xfd089a0c3d153990 0x5b077adb5ca80120 0x1a42606b12104110 0x80d329db38180060
def z1484 : W := mkw 0x0008100000040000 0x0000008214000000 0x36cac3eb10355b0e 0x41e429c73e1800e0
def z1485 : W := mkw 0x19bcbb748c577012 0x02a29ef6de402889 0x7fafff9bffffbfdf 0xffffdffcfe64789f
def z1486 : W := mkw 0x0202400100a8040d 0x2000010020134452 0xa0d00e642801dca3 0x040c2007001bc4f3
def z1487 : W := mkw 0x0008102000044000 0x0080048296002009 0x12200589adfca20c 0x43c81fc0fe04701f
def z1488 : W := mkw 0xe4b42178b1424982 0x59a5e42d82e829a9 0xedeffe76ffcbfdf3 0xbe3ff63fc1fc7fff
def z1489 : W := mkw 0xe400000831000980 0x5905600900a80120 0xaccae26612005930 0x8037201f01980760
def z1490 : W := mkw 0x00b4217080424002 0x00a0842482402889 0x67ad9f98fdffbecf 0x7f2cffe4c664789f
def z1491 : W := mkw 0x00b4217080424002 0x00a0842482402889 0x65ad1c10edebaec7 0x3e0cd624c664789f
def z1492 : W := mkw 0x014182024a01b408 0xa012181069068614 0xdf3ffb9fd654b5fd 0xedfb39f8f9878f1c
def z1493 : W := mkw 0x014182024a01b408 0xa012181069068614 0xdd3f7817c640a5f5 0xacdb1038f9878f1c
def z1494 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xefcffbfe52175dfb 0xfd37e9ff01f80fe0
def z1495 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xedcf787642034df3 0xbc17c03f01f80fe0
def z1496 : W := mkw 0x00b4217080424002 0x00a0842482402889 0x65afdfb2fdefffcf 0x7f2cf627c664789f
def z1497 : W := mkw 0x00b4217080424002 0x00a0842482402889 0x41251d90edefa6cf 0x7f08d620c664789f
def z1498 : W := mkw 0x014182024a01b408 0xa012181069068614 0xfdbffab7d640fdfd 0xedff383ff9878f1c
def z1499 : W := mkw 0x014182024a01b408 0xa012181069068614 0xd9353895c640a4fd 0xeddb1838f9878f1c
def z1500 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0xe79efbfeb5df5d49 0xf73fffc701fff000
def z1501 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0xc31439dca5df0449 0xf71bdfc001fff000
def z1502 : W := mkw 0xe408100831040980 0x5905608b14a80120 0x9a42606f12104130 0x80d329db39980760
def z1503 : W := mkw 0x00bc317080464002 0x00a084a696402889 0x77ad9f99edffbecf 0x7fecdfe4fe64789f
def z1504 : W := mkw 0xe302cc0d72a997dd 0x281b7b4021bfd452 0xc1543c54adcb84e3 0xb61bd60001fff4f3
def z1505 : W := mkw 0xe1089c0c720593d0 0x081b7ac215ac9000 0x778ef3bb95fe5b4c 0xf3f7ffc73fe43000
def z1506 : W := mkw 0xe6b66159b1ea0d8f 0x7925e12d20fb4df2 0xc9553c546a0384f3 0xbc1bc03801fbcff3
def z1507 : W := mkw 0xe4bc3158b1460982 0x5925e0af14e809a0 0x7f8ff3bb52365b5c 0xf9f7e9ff3fe00b00
def z1508 : W := mkw 0xe008100830040180 0x0801608214a80000 0xf78efbff10375f4d 0xf5f7e9c73ff80000
def z1509 : W := mkw 0x0008100000040000 0x0000008214000000 0x368a41ab00344b0c 0x41c409c73e000000
def z1510 : W := mkw 0x04bc315081460802 0x512480af144009a0 0x3ecbc3ab52345bbe 0x49e429ff3e000fe0
def z1511 : W := mkw 0x0008100000040000 0x0000008214000000 0x120083891034120c 0x41e029c03e000000
def z1512 : W := mkw 0x9b02ca45bcb97c9f 0x6a83ff7dea134452 0x88743c446a4b84f3 0xbc1bd638c01bc4f3
def z1513 : W := mkw 0x64bc311801460100 0x1124008214e809a0 0xf7cbcbff10355faf 0x45e429c73ff80fe0
def z1514 : W := mkw 0xe4b42158b1424982 0x59a5e42d82e809a0 0xedeffff67a6fdfff 0xfd3ff63fc7f84ff3
def z1515 : W := mkw 0xe4b4211831420980 0x5925600900e809a0 0xc943607612004130 0x8013201b01f80f60
def z1516 : W := mkw 0x82024041b0a80c8f 0x6801e12d20134452 0xacdefe667a03ddf3 0xbc3fe03f001bc4f3
def z1517 : W := mkw 0x0202402100a8440d 0x20800500a213645b 0x00300580adeca20c 0x43081600c607f01f
def z1518 : W := mkw 0xe4b42178b1424982 0x59a5e42d82e829a9 0xedeffbf6d7ef7fff 0xff37f63fc7fc3fec
def z1519 : W := mkw 0xe400000831000980 0x5905600900a80120 0x88426866120145b3 0x8413201b019807e0
def z1520 : W := mkw 0xe1438e0e7aa9b3d1 0x881b7b5049bdd204 0xdf3ffbdff7df355d 0xfffbfff8f9fffb0c
def z1521 : W := mkw 0xe0020c0c30a803d1 0x0809634000b95000 0x82100b4c219f1401 0x1608e7c0007bf000
def z1522 : W := mkw 0x0341c2034a01b40c 0xa012181069068656 0xdd7ffc97de40a5ff 0xedfb1838f9878fff
def z1523 : W := mkw 0x014182024a01b000 0x8012181049048204 0xdd3ff897d640255d 0xedfb1838f9878b0c
def z1524 : W := mkw 0x00b4217080424002 0x00a0842482402889 0xe5ed9fd4edefbeef 0x7f2cd624c67c7cff
def z1525 : W := mkw 0x00b4217080424002 0x00a0842482402889 0x65ad9790edeeba4c 0x7b2cd624c664781f
def z1526 : W := mkw 0x014182024a01b408 0xa012181069068614 0xdd7ff8d7d641a5ff 0xedfb1838f99f8ffc
def z1527 : W := mkw 0x014182024a01b408 0xa012181069068614 0x5d3ff093d640a15c 0xe9fb1838f9878b1c
def z1528 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0xc354bbdcb5df14eb 0xf73bffc001fff4e0
def z1529 : W := mkw 0xe1028c0c72a993d1 0x081b7b4001bdd000 0x4314b398b5de1048 0xf33bffc001e7f000
def z1530 : W := mkw 0xe602400931a80d8d 0x7905610920bb4572 0x8852606612004130 0x8013201b019b8760
def z1531 : W := mkw 0x02b6617180ea440f 0x20a08524a2536cdb 0x65bd9f90edefbecf 0x7f2cd624c667f89f
def z1532 : W := mkw 0xe202400930a8058d 0x2801610020bb4452 0xc154be54380394e3 0xb43be00001fbc4f3
def z1533 : W := mkw 0x0202400100a8040d 0x2000010020134452 0x00500400280080a2 0x000800000003c4f3
def z1534 : W := mkw 0x06b6615181ea0c0f 0x7124812d20534df2 0xacdb4c666a01cdb3 0x0c0c003f001bcff3
def z1535 : W := mkw 0x0202400100a8040d 0x2000010020134452 0x80100c4428018401 0x04080000001bc013
def z1536 : W := mkw 0xe4b42178b1420982 0x5925e02d00e829a9 0xedcffff6ffa7ffff 0xff3fe03f07fc7fff
def z1537 : W := mkw 0xe4000048b1000982 0x5905e02d00a80120 0x8846706652024170 0xb813e03b01980760
def z1538 : W := mkw 0x99bcbb74bc577892 0x4aa3feffde402889 0x7faff7bbdffefbde 0xfbf7fffffe64389f
def z1539 : W := mkw 0x99089a043c153890 0x4a037adb5c000000 0x1a02e3ab12145118 0xc1f329db38000000
def z1540 : W := mkw 0xe4b42178b1424982 0x59a5e42d82e829a9 0xedeffe76dfebfff7 0xbe37f63fc7fc3fff
def z1541 : W := mkw 0xe400000831000980 0x5905600900a80120 0x8842ea6612015531 0x8433201b01980760
def z1542 : W := mkw 0x0100820008013000 0x0002181048000000 0x1e2ef38b5254115c 0xe9f339f8f8000000
def z1543 : W := mkw 0x0043000242a88409 0xa01001002117c614 0xc1110854a401a4a1 0x04080000019fcf1c
def z1544 : W := mkw 0x00b4217080424002 0x00a0842482402889 0xe5ad9fd4fdefbecf 0x7f2cf624c67c789f
def z1545 : W := mkw 0x00b4217080424002 0x00a0842482402889 0x65ad1590edeeaace 0x7b0cd624c664789f
def z1546 : W := mkw 0x014182024a01b408 0xa012181069068614 0xdd3ffad7d641b5fd 0xedfb3838f99f8f1c
def z1547 : W := mkw 0x014182024a01b408 0xa012181069068614 0x5d3f7093c640a1fc 0xe9db1838f9878f1c
def z1548 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0xbeaefbef527f5f5d 0xfdf7fffffe180000
def z1549 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x3eae71ab427e4b5c 0xf9d7dffffe000000
def z1550 : W := mkw 0xfdbcbb5cbd577992 0x5ba7feffdee809a0 0x7feff3bb527e5bfe 0xf9f7ffffffe00fe0
def z1551 : W := mkw 0x19089a040c157010 0x02821ed2de000000 0x12208389107c120c 0x41e03fc0fe000000
def z1552 : W := mkw 0xe308dc0d720597dc 0x281b7ac235ae9452 0x75ce74338deacbe6 0xb2d7d6073fe434f3
def z1553 : W := mkw 0x014182024a01b408 0xa012181069068614 0xfdbfff97ffefbfff 0xffffde3cffe7ff9f
def z1554 : W := mkw 0x014182024a01b408 0xa012181069068614 0x9833600752002130 0x88d30838f9838f0c
def z1555 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x7faeffbbffffdfdf 0xfffffffffe647093
def z1556 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x1a22602b52104110 0x88d329fbf8000000
def z1557 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0xedcffff6ffefdfff 0xff3ff63f07fc7ff3
def z1558 : W := mkw 0xe4b42158b1420982 0x5925e02d00e809a0 0x8843606652004130 0x8813203b01980f60
def z1559 : W := mkw 0x81bcb974b0475092 0x08a3fee696402889 0x77afffbbfdffffcf 0xffffffe7fe64789f
def z1560 : W := mkw 0xe5bcb95cb1471992 0x5927faef14e809a0 0xffcffbff527f5fff 0xfdf7ffff3ff80fe0
def z1561 : W := mkw 0x0108980400051010 0x00021ac214000000 0x12000189007c020c 0x41c01fc03e000000
def z1562 : W := mkw 0x62b66579c2eac74f 0x20b88524a3fffcdb 0xe5fd9fd4edefbeef 0x7f2cd624c7fffcff
def z1563 : W := mkw 0xe6b66559f3ea8fcf 0x793de12d21ffddf2 0xeddffe76ff83ddf3 0xbe3fe03f01fffff3
def z1564 : W := mkw 0x0202440142a8864d 0x201801002117d452 0x00100400ad808000 0x020800000007f013
def z1565 : W := mkw 0xe108980c30051190 0x08037ac214a80000 0xf7cefbff107f5fef 0xf5f7ffc73ff804e0
def z1566 : W := mkw 0xe202440972a887cd 0x2819610021bfd452 0xe5defe76bd83dde3 0xb63fe00701fff4f3
def z1567 : W := mkw 0xf9089a4cbc157992 0x4a83feffdea80000 0xffeefbff527f5fff 0xfdf7fffffff804e0
def z1568 : W := mkw 0x19089a448c157812 0x42829effde000000 0x1a200189427c021c 0x49c01ff8fe000000
def z1569 : W := mkw 0x81089844b0051892 0x4803faef14000000 0x3e8ef3ab527e5b5c 0xf9f7ffff3e000000
def z1570 : W := mkw 0x66b6651943ea874d 0x313c010021ffddf2 0xc1510c54ad8184a3 0x0608000001fffff3
def z1571 : W := mkw 0x04b4217081424802 0x51a4842d824029a9 0x6dad9f90efefbedf 0x7f2cd63cc6647b9f
def z1572 : W := mkw 0x0000002000004000 0x0080040082002009 0x65ac9f90adefbecf 0x772cd604c664709f
def z1573 : W := mkw 0x9dbcbb54bd577892 0x5ba7feffde4009a0 0x3eaff3ab527e5b5c 0xf9f7fffffe000b00
def z1574 : W := mkw 0x99089a043c157090 0x0a837ed2de000000 0x36aef3ab107e5b4c 0xf1f7ffc7fe000000
def z1575 : W := mkw 0x99bcbb74bc577892 0x4aa3feffde402889 0x7faffbbbf7ff7f5d 0xfffffffffe64780c
def z1576 : W := mkw 0x99089a043c153890 0x4a037adb5c000000 0x3e8a602b12304b14 0x80d729df3e000000
def z1577 : W := mkw 0xe4b42178b1424982 0x59a5e42d82e829a9 0xedeffbf6f7cf7dfb 0xff3ff63fc1fc7fec
def z1578 : W := mkw 0xe400000831000980 0x5905600900a80120 0xacca6066120049b2 0x8017201f019807e0
def z1579 : W := mkw 0x99499a46fe15f892 0xca93feffdf048204 0xffbffbbfd67e7f5d 0xfdffffffff878b0c
def z1580 : W := mkw 0x98081844b4144892 0x4a81e6ef96000000 0x368a432b003e5b04 0x10c4e7c73e000000
def z1581 : W := mkw 0x00b4217080424002 0x00a0842482402889 0x65efdfb2edefffef 0x7f2cd627c6647cff
def z1582 : W := mkw 0x00b4217080424002 0x00a0842482402889 0x41259f90edefb64d 0x7f28d620c664781f
def z1583 : W := mkw 0x014182024a01b408 0xa012181069068614 0xfdfff8b7d640edff 0xedff183ff9878ffc
def z1584 : W := mkw 0x014182024a01b408 0xa012181069068614 0xd935b895d640a45d 0xedfb1838f9878b1c
def z1585 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x3eeef3ab527e5bfe 0xf9f7fffffe0004e0
def z1586 : W := mkw 0x99089a44bc157892 0x4a83feffde000000 0x1a24b389527e125c 0xf9f3fff8fe000000
def z1587 : W := mkw 0xfdbcbb5cbd577992 0x5ba7feffdee809a0 0xffaffbff527f5f5d 0xfdf7fffffff80b00
def z1588 : W := mkw 0x19089a040c157010 0x02821ed2de000000 0x36aa41ab007c4b0c 0x41c41fc7fe000000
def z1589 : W := mkw 0x99bcbb74bc577892 0x4aa3feffde402889 0x3eafffab7a7fffdf 0xfdfffffffe00489f
def z1590 : W := mkw 0x99089a043c153890 0x4a037adb5c000000 0x1a06702b125a4150 0xb0d3ffdb38000000
def z1591 : W := mkw 0xe4b42178b1424982 0x59a5e42d82e829a9 0xedeffff67a27ffff 0xfd3fe03fc7f84fff
def z1592 : W := mkw 0xe400000831000980 0x5905600900a80120 0xc946707612024170 0xb013e01b01f80760
def z1593 : W := mkw 0xf9089e0c7e15bbd0 0x4a1b7adb5dac9000 0x1a02602b12104110 0x80d329db39800000
def z1594 : W := mkw 0xfdbcbf5cff57fbd2 0x5bbffeffdfec99a0 0xffeffbffd7ff5fff 0xfff7fffffffc3fe0
def z1595 : W := mkw 0x19089e044e15f250 0x029a1ed2df049000 0x1220018985fc020c 0x43c01fc0fe043000
def z1596 : W := mkw 0x18bc33708c566802 0x42a084bfde402889 0x7fafdfbbffffffdf 0x7fecfffffe64789f
def z1597 : W := mkw 0xfcbc3358bd566982 0x5ba5e4bfdee809a0 0xffeffbff52375fff 0xfdf7e9fffff80fe0
def z1598 : W := mkw 0x180812000c146000 0x02800492de000000 0x122001890034020c 0x41c009c0fe000000
def z1599 : W := mkw 0x1cbc33508d566802 0x53a484bfde4009a0 0xbeebcbef52355fbf 0x4de429fffe180fe0
def z1600 : W := mkw 0xf9089e0c7e15f3d0 0x0a9b7ed2dfac9000 0x5324319985fe024c 0xf3d3dfc0ffe43000
def z1601 : W := mkw 0xf9089a4cbc157992 0x4a83feffdea80000 0x7faef3bb527e5b5c 0xf9f7ffffffe00000
def z1602 : W := mkw 0x19089a448c157812 0x42829effde000000 0x3eaac3ab527c5b1c 0x49e43ffffe000000
def z1603 : W := mkw 0x01418e064a01b658 0xa01a1a5069069614 0xdd3ff897d7c8a5fd 0xeffb1e38f987bf1c
def z1604 : W := mkw 0x0041020208002408 0xa000001068020614 0xdd3ff8975200a5fd 0xedfb0838f9838f1c
def z1605 : W := mkw 0x99089e44fe15fad2 0x4a9bfeffdf049000 0x3eaef3abd7fe5b5c 0xfbf7fffffe043000
def z1606 : W := mkw 0x98081240bc146882 0x4a81e4bfde000000 0x3eaef3ab52365b5c 0xf9f7e9fffe000000
def z1607 : W := mkw 0x04b4217081424802 0x51a4842d824029a9 0xedefdff6ffefffff 0x7f2cf63fc67c7fff
def z1608 : W := mkw 0x0000002000004000 0x0080040082002009 0x41241590adeea24c 0x7308d600c664701f
def z1609 : W := mkw 0x9dbcbb54bd577892 0x5ba7feffde4009a0 0xbeeffbef527f5fff 0xfdf7fffffe180fe0
def z1610 : W := mkw 0x99089a043c157090 0x0a837ed2de000000 0x12243189007e024c 0xf1d3dfc0fe000000
def z1611 : W := mkw 0x99bcbb74bc577892 0x4aa3feffde402889 0x7faff7bbfffefb5c 0xfbfffffffe64781f
def z1612 : W := mkw 0x99089a043c153890 0x4a037adb5c000000 0x3e8ae22b12105910 0x80f729df38000000
def z1613 : W := mkw 0x99089a043c153890 0x4a037adb5c000000 0x9a42606f12104130 0x80d329db38180460
def z1614 : W := mkw 0x99bcbb74bc577892 0x4aa3feffde402889 0x7fadbf99efffbedf 0xffffdffcfe64789f
def z1615 : W := mkw 0xe6be7159b1ee0d8f 0x7925e1af34fb4df2 0x5b1535996a36825c 0xf9dbc9f83fe3cb13
def z1616 : W := mkw 0xfdbcbb5cbd577992 0x5ba7feffdee809a0 0x5b253199427e025c 0xf9d3dff8ffe00b00
def z1617 : W := mkw 0x19089a040c157010 0x02821ed2de000000 0xb6eacbef107d5faf 0x45e43fc7fe1804e0
def z1618 : W := mkw 0x99bcbb54bc577892 0x4aa3feffde400880 0x7fafffbb7a7fdfdf 0xfdfffffffe604893
def z1619 : W := mkw 0x99089a043c157890 0x4a837edbde000000 0x1a22602b12584110 0x80d33fdbf8000000
def z1620 : W := mkw 0x80bc3170b0464882 0x48a1e4af96402889 0x7fafffbbffffffdf 0xfffffffffe64789f
def z1621 : W := mkw 0x66b6617981ea450f 0x31a48524a2fb6dfb 0xe5fd9fd4edefbeef 0x7f2cd624c7ffffff
def z1622 : W := mkw 0x0008104080044002 0x008084a696000000 0x36ac9389407e1a4c 0x79e4dfe4fe000000
def z1623 : W := mkw 0x02b6613100ea040d 0x2020010020536cdb 0x41110c10ad81a483 0x060800000067f89f
def z1624 : W := mkw 0x0002000000a80001 0x0000010000114000 0x43149b98a5df1449 0x7728dfc00067f000
def z1625 : W := mkw 0x02bc71718046440e 0x20a084a6b6422cdb 0x34a904014820aa86 0x08c40024fe00089f
def z1626 : W := mkw 0x99bcbb74bc577892 0x4aa3feffde402889 0x7faffbbbd7ff7fdf 0xfff7fffffe64388c
def z1627 : W := mkw 0x99089a043c153890 0x4a037adb5c000000 0x1a0261ab1234431c 0xc1d329db3e000000
def z1628 : W := mkw 0x0108920008053000 0x000218925c000000 0x1e2ef18b5274035c 0xe9f319f8fe000000
def z1629 : W := mkw 0x0243400342a8840d 0xa01001002117c656 0xc1110c14ac00a4a1 0x040800000187cf1f
def z1630 : W := mkw 0x99499a46fe15f892 0xca93feffdf048204 0xffaffbbfd67e7ffd 0xfdf7ffffff840f0c
def z1631 : W := mkw 0x98081844b4144892 0x4a81e6ef96000000 0x328003a9003e5a0c 0x51c4efc73e000000
def z1632 : W := mkw 0xe1438e0e7aa9b3d1 0x881b7b5049bdd204 0xcf3ffbdef7df35f9 0xff3bfff8c1ffff0c
def z1633 : W := mkw 0xe0020c0c30a803d1 0x0809634000b95000 0x021003c8219f1008 0x5308efc0007bf000
def z1634 : W := mkw 0x8108980430051090 0x08037ac214000000 0x1204b389107e124c 0xf1f3ffc03e000000
def z1635 : W := mkw 0x6202440942a8874d 0x2018010021bfd452 0xc1100c54ad818401 0x0608000001fff013
def z1636 : W := mkw 0xf9089e4cfe15fbd2 0x4a9bfeffdfac9000 0xffaefbffd7ff5f5d 0xfff7fffffffc3000
def z1637 : W := mkw 0x180812408c146802 0x428084bfde000000 0x3eaa41ab42344b1c 0x49c409fffe000000
def z1638 : W := mkw 0x99089a64bc157892 0x4a83feffde002009 0x3eaeffabffffffdf 0xfffffffffe04709f
def z1639 : W := mkw 0x99089a44bc153892 0x4a03faff5c000000 0x1a06702b52124150 0xb8d3e9fb38000000
def z1640 : W := mkw 0xfd089a0c3d153990 0x5b077adb5ca80120 0x1a02602b12104110 0x80d329db39800300
def z1641 : W := mkw 0x19bcbb748c577012 0x02a29ef6de402889 0x77afdfbbfdffffcf 0x7fecffe7fe64789f
def z1642 : W := mkw 0xe4b42178b1424982 0x59a5e42d82e829a9 0xedeffe76ffa3fff7 0xbe3fe03fc7fc7fff
def z1643 : W := mkw 0xe400000831000980 0x5905600900a80120 0x8846f26612025170 0xb033e01b01980760
def z1644 : W := mkw 0x01418a064a01b418 0xa0121a5069068614 0xdf3ff99fd65ca5fd 0xedfb1ff8f9878f1c
def z1645 : W := mkw 0x004102024a00a408 0xa010001069068614 0xdd3ff817d600a5f5 0xacfb0038f9878f1c
def z1646 : W := mkw 0x780a1648cebceb43 0x429885bfdfbdd000 0xfdba4877e7a14f15 0x0ecc003ffffff000
def z1647 : W := mkw 0xe4b42158b1424982 0x59a5e42d82e809a0 0xedeffbf6f7ef5fff 0xff3ff63fc7fc7fe0
def z1648 : W := mkw 0xe4b4211831420980 0x5925600900e809a0 0x88436066120041b2 0x8013201b01980fe0
def z1649 : W := mkw 0x04b4217081424002 0x11a48424824029a9 0x65ed9f90edefbeef 0x7f2cd624c6647fff
def z1650 : W := mkw 0x0000006080004002 0x0080842482002009 0x65ac9f90edefbe4d 0x7f2cd624c664701f
def z1651 : W := mkw 0xe4b42178b1420982 0x5925e02d00e829a9 0xedcffff6ffcffdfb 0xff3ff63f01fc7fff
def z1652 : W := mkw 0xe4000048b1000982 0x5905e02d00a80120 0xacca606652004930 0x8817203f01980760
def z1653 : W := mkw 0x00b4217080424802 0x40a0842d82402889 0x6dafdfb2efefffdf 0x7f2cd63fc664789f
def z1654 : W := mkw 0x00b4213000424000 0x00a0040082402889 0x41259f90adefb6cf 0x7728d600c664789f
def z1655 : W := mkw 0xe4b42178b1424982 0x59a5e42d82e829a9 0xedeffff65a6fffff 0xfd37f63fc7f80fff
def z1656 : W := mkw 0xe400000831000980 0x5905600900a80120 0xc942687612014531 0x8413201b01f80760
def z1657 : W := mkw 0x7dbcbb1c0d577110 0x13a61ed2dee809a0 0xd36109dd007d06af 0x45c01fc0fff80fe0
def z1658 : W := mkw 0x0202400100a8040d 0x2000010020134452 0x24988f8028259e8f 0x452c00040603c093
def z1659 : W := mkw 0xe1028e0c7aa9b3d1 0x081b7b5049bdd000 0xdf3ffbdff7df15fd 0xfffbfff8f9ffff00
def z1660 : W := mkw 0xe0020c0c72a883d1 0x0819634001bdd000 0x02100348a59f1000 0x1208e7c0007ff000
def z1661 : W := mkw 0x00bc317080464002 0x00a084a696402889 0xf7efdffffdffffef 0x7fecffe7fe7c7cff
def z1662 : W := mkw 0x1dbcbb548d577812 0x53a69effde4009a0 0x3eeb41ab427c4bbe 0x49c41ffffe000fe0
def z1663 : W := mkw 0xf9089a0c3c157190 0x0a837ed2dea80000 0xd324bbdd107f164d 0xf5f3ffc0fff80000
def z1664 : W := mkw 0x0008100000040000 0x0000008214000000 0x36888f8928359e8f 0x45ec09c43e004093
def z1665 : W := mkw 0x02b6617180ea440f 0x20a08524a2536cdb 0xe5ffdff6fdefffef 0x7f2cf627c67ffcff
def z1666 : W := mkw 0x99bcbb74bc577892 0x4aa3feffde402889 0x3eaff7abfffefbde 0xfbfffffffe04789f
def z1667 : W := mkw 0x99089a043c153890 0x4a037adb5c000000 0x1a06f22b12125150 0xb0f3e9db38000000
def z1668 : W := mkw 0x8008100030040080 0x0801608214000000 0x368ef3ab10365b4c 0xf1f7e9c73e000000
def z1669 : W := mkw 0x6202400900a8050d 0x2000010020bb4452 0xc1500c54280184a3 0x0408000001fbc4f3
def z1670 : W := mkw 0xf9089a0c3c153990 0x4a037adb5ca80000 0x9a02606f12104110 0x80d329db39980000
def z1671 : W := mkw 0x0008100000040000 0x0000008214000000 0xb68acbef10355f0d 0x45e429c73e180000
def z1672 : W := mkw 0x19bcbb748c577812 0x42a29effde402889 0x7fafdfbbefffffdf 0x7fecdffffe64789f
def z1673 : W := mkw 0x0202400100a8040d 0x2000010020134452 0x80508e44380194a3 0x04282000001bc4f3
def z1674 : W := mkw 0x05b6ad54c3eb9a53 0x513e9b6d0155d9a0 0x2edb41aae7dc49ba 0x4b0c1fff0007ffe0
def z1675 : W := mkw 0x99bcbb54bc577892 0x4aa3feffde400880 0x7faffbbbf7ff5fdf 0xfffffffffe647880
def z1676 : W := mkw 0x99089a043c157890 0x4a837edbde000000 0x1a22602b12304314 0x80d329dbfe000000
def z1677 : W := mkw 0x99089a44fe15f892 0x4a93feffdf048000 0xffbffbbfd67e5ffd 0xfdffffffff878f00
def z1678 : W := mkw 0x98081a44bc146892 0x4a81e6ffde000000 0x32a00329003e5a04 0x10c4e7c7fe000000
def z1679 : W := mkw 0xfdbcbf5cff57fbd2 0x5bbffeffdfec99a0 0x7faff3bbd7fe5b5c 0xfbf7ffffffe43b00
def z1680 : W := mkw 0x180812000c146000 0x02800492de000000 0x36aac3ab10345b0c 0x41e429c7fe000000
def z1681 : W := mkw 0x99bcbb74bc577892 0x4aa3feffde402889 0x7fafffbb5a7fffdf 0xfdf7fffffe60089f
def z1682 : W := mkw 0x99089a043c153890 0x4a037adb5c000000 0x1a0261ab125c4118 0xc1d33fdb38000000
def z1683 : W := mkw 0x01008a0408013010 0x00021a5048000000 0x1e2ef18b525c015c 0xe9f31ff8f8000000
def z1684 : W := mkw 0x0043040242a88649 0xa01801002117d614 0xc1110814a580a4a1 0x060800000187ff1c
def z1685 : W := mkw 0x0108980400051010 0x00021ac214000000 0x368ac3ab107c5b0c 0x41e43fc73e000000
def z1686 : W := mkw 0x0202440142a8864d 0x201801002117d452 0x80500c44ad8184a3 0x06080000001ff4f3
def z1687 : W := mkw 0x99089a64bc157892 0x4a83feffde002009 0x7faeffbbffffff5d 0xfffffffffe64701f
def z1688 : W := mkw 0x99089a44bc153892 0x4a03faff5c000000 0x3e8a602b52104910 0x88d729ff38000000
def z1689 : W := mkw 0x0008104080040802 0x400080af14000000 0x3e8ac3ab52345b1c 0x49e429ff3e000000
def z1690 : W := mkw 0x06b6611101ea040d 0x3124010020534df2 0x80510c44280184a3 0x04080000001bcff3
def z1691 : W := mkw 0x9d089a043d153890 0x5b077adb5c000120 0x1a42602b12104130 0x80d329db38000760
def z1692 : W := mkw 0x0008100000040000 0x0000008214000000 0x36cac3ab10345bae 0x41e429c73e0004e0
def z1693 : W := mkw 0x99bcbb74bc577092 0x0aa3fef6de402889 0x77adbf99fdffbecf 0xffffffe4fe64789f
def z1694 : W := mkw 0x0202400100a8040d 0x2000010020134452 0xa4da4c662801cda3 0x040c0007001bc4f3

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bk6 : List (List (List (ℕ × List W))) :=
  [[[(0,[z1,z2,z3,z4,z455,z5,z6]),(1,[z1,z2,z3,z545,z5,z6])],[(1,[z1,z2,z3,z233,z5,z6]),(1,[z1,z235,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z281,z6]),(0,[z31,z1,z2,z3,z200,z5,z6]),(0,[z175,z1,z2,z3,z34,z5,z6])],[(1,[z165,z2,z3,z4,z5,z29]),(0,[z1,z2,z3,z4,z5,z6,z475]),(0,[z1,z2,z3,z4,z5,z6,z616])],[(0,[z1,z46,z2,z3,z4,z5,z6]),(0,[z1,z74,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z301]),(0,[z391,z1,z2,z3,z4,z5,z6])],[(1,[z2,z3,z105,z4,z5,z29]),(0,[z1,z37,z2,z3,z338,z5,z6]),(0,[z1,z2,z3,z631,z34,z5,z6]),(0,[z1,z2,z3,z682,z195,z5,z6])],[(0,[z1,z2,z3,z4,z168,z5,z30]),(0,[z31,z1,z2,z3,z5,z494,z6]),(0,[z522,z1,z2,z3,z4,z5,z6])],[(1,[z493,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z186,z6])],[(0,[z39,z1,z9,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z98,z6]),(0,[z1,z2,z3,z27,z5,z6,z196]),(0,[z1,z2,z3,z4,z200,z5,z30]),(0,[z1,z2,z3,z4,z5,z6,z318])],[(0,[z552,z1,z2,z3,z4,z5,z6]),(0,[z183,z1,z2,z3,z575,z5,z6])],[],[(0,[z1,z2,z3,z4,z5,z6,z162]),(0,[z1,z646,z2,z3,z4,z5,z6])],[(0,[z1,z2,z123,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z462])],[(0,[z1,z2,z3,z5,z30,z6,z33])],[(0,[z159,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z32,z3,z5,z30]),(0,[z1,z2,z3,z4,z5,z422,z6]),(0,[z1,z486,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z38,z29])],[(0,[z1,z2,z3,z4,z5,z166,z29]),(0,[z1,z2,z3,z4,z203,z5,z6]),(0,[z1,z611,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z294,z3,z4,z5,z6]),(0,[z1,z2,z32,z3,z210,z5,z6]),(0,[z1,z2,z3,z4,z519,z5,z6]),(0,[z1,z2,z3,z207,z4,z5,z6])],[(0,[z8,z1,z2,z3,z28,z5,z6]),(0,[z532,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z706,z5,z6])],[(0,[z1,z2,z3,z405,z4,z5,z6])],[(0,[z201,z1,z2,z3,z4,z5,z30]),(0,[z1,z37,z3,z4,z5,z6,z176])],[(0,[z1,z2,z3,z365,z4,z5,z6]),(0,[z459,z1,z2,z3,z4,z5,z6]),(0,[z181,z31,z1,z2,z3,z5,z6])],[(0,[z1,z1,z2,z3,z4,z5,z30]),(0,[z1,z2,z32,z3,z4,z5,z6])],[(0,[z1,z2,z3,z227,z28,z5,z6])],[(0,[z581,z1,z2,z3,z4,z5,z6])],[],[(0,[z1,z2,z3,z4,z5,z6,z29]),(0,[z1,z2,z3,z4,z465,z5,z6]),(0,[z1,z2,z3,z623,z4,z5,z6])],[(0,[z165,z1,z2,z3,z27,z5,z6]),(0,[z31,z1,z2,z3,z4,z5,z29])],[(1,[z1,z2,z3,z4,z5,z25]),(0,[z1,z2,z3,z27,z5,z178,z6]),(0,[z1,z2,z3,z193,z27,z5,z6]),(0,[z1,z2,z3,z240,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z30,z301]),(0,[z1,z2,z3,z399,z4,z5,z6])],[(0,[z1,z37,z9,z3,z4,z5,z6]),(0,[z183,z1,z2,z3,z4,z5,z186])],[(1,[z1,z2,z3,z96,z5,z6]),(0,[z131,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z485,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z601]),(0,[z1,z2,z3,z210,z5,z6,z33])],[(0,[z89,z1,z2,z3,z4,z5,z136])]],
   [[(0,[z247,z1,z2,z3,z4,z5,z6]),(0,[z175,z451,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z529,z4,z5,z6])],[(0,[z1,z2,z3,z28,z168,z5,z6]),(0,[z1,z602,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z6,z33,z620])],[(0,[z1,z2,z3,z63,z4,z5,z6]),(0,[z169,z1,z2,z3,z27,z5,z6]),(0,[z165,z1,z2,z238,z4,z5,z6])],[(0,[z1,z2,z26,z3,z4,z5,z30]),(0,[z1,z2,z141,z92,z3,z5,z6]),(0,[z151,z2,z3,z4,z27,z5,z6]),(0,[z1,z2,z3,z584,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z38,z6])],[(0,[z1,z2,z3,z4,z5,z166,z6]),(0,[z1,z510,z2,z32,z3,z5,z6])],[(0,[z14,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z140,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z228])],[(0,[z139,z1,z2,z3,z4,z5,z6]),(1,[z152,z2,z3,z28,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z538])],[(0,[z1,z2,z3,z469,z4,z5,z6])],[(0,[z660,z1,z2,z3,z34,z5,z6])],[(0,[z167,z1,z2,z3,z4,z5,z30]),(0,[z1,z2,z3,z5,z178,z6,z33])],[(0,[z1,z2,z3,z4,z378,z5,z6]),(0,[z31,z1,z2,z3,z210,z5,z6])],[(0,[z183,z1,z2,z3,z27,z5,z6]),(0,[z1,z306,z2,z3,z4,z30,z6]),(0,[z1,z2,z434,z3,z4,z5,z6]),(1,[z451,z2,z3,z4,z5,z6])],[(0,[z1,z50,z2,z3,z4,z5,z6]),(0,[z1,z2,z185,z3,z5,z6,z33])],[(1,[z1,z2,z32,z3,z5,z29]),(0,[z629,z1,z2,z3,z4,z5,z6])],[(0,[z7,z1,z2,z3,z27,z5,z6]),(0,[z165,z31,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z6]),(0,[z1,z173,z2,z3,z4,z38,z6]),(0,[z1,z2,z3,z4,z5,z6,z516]),(0,[z1,z2,z32,z3,z209,z5,z6]),(0,[z1,z2,z3,z195,z5,z6,z33])]],
   [[(0,[z31,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z204,z4,z5,z6]),(1,[z1,z2,z3,z576,z5,z6]),(0,[z1,z2,z3,z34,z210,z4,z5])],[(0,[z1,z2,z3,z4,z5,z30,z29]),(0,[z1,z2,z3,z4,z5,z6,z595])],[],[(0,[z175,z1,z2,z3,z4,z5,z29]),(0,[z634,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z110,z105,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z418]),(0,[z31,z1,z173,z2,z3,z5,z6]),(0,[z1,z2,z3,z546,z4,z5,z6])],[(0,[z31,z89,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z166,z109,z6]),(0,[z1,z177,z2,z3,z4,z5,z30]),(0,[z1,z2,z110,z3,z4,z174,z6]),(1,[z1,z574,z3,z4,z5,z6])],[(1,[z1,z2,z3,z4,z19,z6]),(0,[z165,z1,z2,z3,z28,z5,z6]),(0,[z1,z2,z3,z706,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z25,z6]),(0,[z89,z1,z2,z92,z4,z5,z6]),(0,[z1,z497,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z195,z5,z30]),(0,[z1,z2,z185,z3,z4,z5,z184]),(0,[z1,z2,z3,z586,z4,z5,z6])],[(0,[z1,z2,z3,z27,z203,z5,z6]),(0,[z1,z236,z2,z3,z4,z5,z6]),(0,[z31,z1,z199,z2,z3,z5,z6])],[(0,[z1,z91,z2,z3,z4,z5,z6]),(0,[z285,z1,z2,z3,z4,z5,z29]),(0,[z1,z2,z3,z4,z5,z443,z6]),(0,[z491,z31,z1,z2,z3,z5,z6]),(0,[z1,z611,z2,z3,z34,z5,z6])],[(0,[z1,z2,z3,z36,z27,z5,z6]),(0,[z1,z2,z255,z3,z4,z5,z6]),(0,[z541,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z158,z6])],[(0,[z1,z2,z3,z4,z5,z29,z184]),(0,[z1,z2,z3,z333,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z220]),(0,[z169,z1,z2,z3,z28,z5,z6]),(0,[z1,z2,z3,z4,z200,z5,z6])],[(1,[z1,z2,z3,z325,z5,z6]),(0,[z1,z2,z3,z379,z4,z5,z6])]],
   [[(0,[z8,z1,z2,z3,z5,z6,z33]),(0,[z1,z37,z2,z3,z28,z5,z6])],[(0,[z151,z1,z2,z32,z3,z5,z6]),(1,[z1,z2,z3,z27,z5,z30]),(0,[z183,z31,z1,z2,z3,z5,z6])],[(0,[z1,z37,z2,z3,z340,z5,z6]),(0,[z1,z2,z3,z4,z5,z494,z6]),(0,[z1,z2,z517,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z81,z6]),(0,[z88,z1,z2,z105,z4,z5,z6]),(0,[z1,z2,z3,z4,z160,z5,z6]),(0,[z1,z2,z3,z27,z5,z6,z29]),(0,[z1,z2,z3,z4,z5,z398,z6])],[(0,[z1,z2,z3,z202,z27,z5,z6]),(0,[z1,z2,z214,z3,z4,z5,z6]),(0,[z7,z31,z1,z2,z3,z5,z6]),(1,[z1,z2,z32,z3,z5,z6]),(0,[z1,z2,z3,z566,z182,z5,z6])],[(0,[z179,z1,z2,z3,z27,z5,z6]),(0,[z1,z2,z110,z3,z4,z5,z30])],[(0,[z1,z2,z3,z383,z4,z5,z6]),(0,[z439,z1,z2,z3,z4,z5,z6]),(0,[z31,z484,z1,z2,z3,z5,z6]),(0,[z579,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z30,z6]),(1,[z571,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z677,z6])],[(0,[z183,z1,z2,z3,z28,z5,z6])],[(1,[z1,z2,z3,z296,z5,z6]),(0,[z1,z2,z3,z4,z5,z109,z30]),(0,[z39,z1,z3,z4,z174,z5,z6]),(0,[z175,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z182,z5,z109,z6])],[(0,[z175,z452,z2,z3,z4,z5,z6]),(0,[z181,z1,z2,z3,z5,z6,z33]),(0,[z687,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z117,z105,z4,z6]),(0,[z7,z1,z2,z3,z28,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z448]),(0,[z1,z2,z3,z529,z34,z5,z6])],[(0,[z1,z2,z3,z205,z27,z5,z6])],[(0,[z1,z2,z3,z4,z447,z5,z6]),(0,[z539,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z639,z4,z5,z6])],[(0,[z1,z2,z3,z27,z5,z38,z6]),(0,[z1,z199,z2,z3,z27,z5,z6]),(0,[z1,z2,z3,z4,z585,z5,z6]),(0,[z1,z2,z3,z5,z6,z196,z33])],[]],
   [[(0,[z99,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z120]),(0,[z1,z2,z3,z231,z4,z5,z6]),(0,[z285,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z168,z109,z6]),(0,[z181,z1,z2,z3,z4,z182,z6])],[],[(0,[z1,z2,z3,z4,z5,z6,z188]),(0,[z165,z1,z2,z3,z240,z5,z6]),(0,[z393,z1,z2,z3,z4,z5,z6])],[(0,[z88,z1,z2,z3,z4,z5,z30]),(0,[z1,z2,z3,z28,z195,z5,z6]),(0,[z35,z2,z3,z4,z5,z30,z6]),(0,[z1,z2,z361,z3,z4,z5,z6]),(1,[z1,z2,z3,z575,z5,z6]),(0,[z1,z2,z3,z583,z5,z6,z184])],[(0,[z1,z2,z238,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z94,z5,z6]),(0,[z1,z177,z2,z3,z4,z5,z29]),(1,[z31,z1,z2,z3,z5,z30]),(0,[z1,z2,z32,z185,z3,z5,z6])],[(0,[z0,z1,z2,z11,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z69]),(0,[z1,z2,z3,z36,z28,z5,z6]),(0,[z1,z2,z32,z3,z168,z5,z6])],[(0,[z1,z2,z3,z4,z441,z5,z6]),(0,[z1,z2,z664,z3,z4,z5,z6])],[(1,[z1,z2,z3,z128,z5,z6]),(0,[z1,z2,z3,z4,z174,z166,z6]),(0,[z1,z2,z3,z635,z4,z5,z6]),(0,[z1,z2,z3,z699,z4,z5,z6])],[],[(0,[z183,z1,z2,z3,z4,z578,z6]),(0,[z1,z2,z3,z208,z205,z4,z6])],[(0,[z1,z2,z92,z3,z4,z5,z30]),(0,[z1,z2,z3,z4,z5,z29,z176]),(0,[z1,z2,z3,z410,z4,z5,z6])],[(1,[z1,z2,z3,z28,z5,z30]),(0,[z1,z2,z3,z600,z4,z5,z6])],[],[(0,[z1,z2,z3,z403,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z202,z28,z5,z6]),(0,[z165,z1,z2,z3,z4,z6,z196]),(1,[z1,z2,z3,z4,z195,z196])],[(0,[z72,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z180,z27,z5,z6]),(0,[z1,z2,z3,z34,z27,z5,z6])],[(0,[z1,z2,z3,z4,z180,z5,z6]),(0,[z1,z2,z3,z270,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z528]),(0,[z1,z2,z3,z4,z5,z577,z6])],[(0,[z89,z1,z2,z3,z27,z5,z6]),(0,[z152,z1,z2,z3,z4,z5,z29]),(0,[z39,z1,z173,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z630])],[],[(0,[z165,z1,z2,z3,z5,z6,z33]),(0,[z1,z2,z3,z4,z5,z6,z305]),(0,[z1,z2,z3,z4,z5,z314,z6]),(0,[z31,z201,z1,z2,z3,z5,z6]),(1,[z1,z2,z3,z5,z6,z681])],[(0,[z1,z2,z3,z4,z5,z6,z148]),(0,[z1,z2,z110,z3,z4,z5,z29]),(0,[z1,z2,z3,z545,z4,z5,z6])],[(0,[z1,z2,z3,z213,z4,z5,z6]),(1,[z1,z2,z237,z4,z5,z6]),(0,[z170,z1,z3,z36,z4,z5,z6])],[(0,[z1,z2,z3,z205,z28,z5,z6]),(0,[z1,z2,z3,z690,z4,z5,z6])],[(0,[z183,z572,z2,z3,z4,z5,z6])],[(0,[z1,z199,z2,z3,z28,z5,z6]),(1,[z1,z2,z3,z4,z5,z264]),(0,[z1,z2,z470,z3,z4,z5,z6]),(0,[z1,z2,z32,z3,z5,z512,z6])],[(0,[z1,z300,z2,z3,z4,z5,z6]),(0,[z331,z1,z2,z3,z36,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z479]),(0,[z1,z2,z559,z3,z4,z5,z6])],[(0,[z16,z1,z2,z3,z4,z5,z6]),(0,[z88,z1,z2,z3,z4,z100,z6]),(0,[z89,z1,z2,z3,z4,z5,z134]),(0,[z167,z1,z2,z3,z259,z5,z6]),(0,[z1,z173,z2,z3,z415,z5,z6]),(0,[z1,z177,z2,z3,z4,z5,z6])],[(0,[z1,z80,z2,z3,z4,z5,z6]),(0,[z111,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z4,z5,z6]),(0,[z169,z1,z2,z3,z5,z6,z33])],[(0,[z0,z1,z2,z3,z4,z5,z23]),(0,[z1,z2,z3,z480,z5,z178,z6])],[(0,[z1,z2,z3,z96,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z30,z299]),(0,[z1,z2,z3,z4,z5,z320,z6]),(0,[z170,z1,z2,z32,z3,z5,z6]),(1,[z1,z2,z3,z333,z4,z5]),(0,[z1,z37,z2,z3,z5,z6,z33]),(0,[z1,z2,z3,z436,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z29,z33]),(0,[z1,z2,z3,z210,z4,z5,z30]),(0,[z412,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z34,z174,z5,z6])],[(0,[z1,z2,z3,z233,z5,z6,z29]),(0,[z31,z1,z2,z185,z3,z5,z6]),(0,[z1,z2,z3,z637,z4,z5,z6]),(0,[z660,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z684])],[(1,[z1,z2,z13,z4,z5,z6]),(0,[z181,z1,z2,z3,z27,z5,z6]),(0,[z31,z1,z2,z3,z168,z5,z6]),(0,[z1,z2,z3,z4,z5,z440,z6])],[(0,[z1,z245,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z194,z4,z5,z30]),(0,[z170,z1,z2,z106,z4,z5,z6]),(0,[z1,z2,z513,z32,z3,z5,z6])],[(0,[z1,z2,z3,z4,z51,z5,z6]),(0,[z88,z1,z2,z3,z94,z5,z6])],[(0,[z1,z2,z106,z105,z4,z5,z6]),(0,[z151,z1,z2,z3,z27,z5,z6]),(0,[z1,z2,z3,z28,z27,z5,z6]),(0,[z336,z1,z2,z3,z4,z5,z6])],[(1,[z1,z2,z3,z113,z5,z6]),(0,[z1,z2,z32,z3,z36,z5,z6])],[(1,[z31,z1,z2,z3,z5,z29]),(0,[z1,z2,z32,z32,z3,z5,z6]),(0,[z183,z1,z2,z3,z5,z6,z33])],[(0,[z1,z9,z2,z3,z4,z5,z30]),(0,[z35,z1,z2,z3,z295,z5,z6]),(0,[z1,z2,z3,z4,z271,z5,z30])],[(0,[z152,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z172,z27,z5,z6]),(0,[z1,z2,z3,z190,z4,z5,z6]),(0,[z1,z199,z2,z3,z4,z368,z6]),(0,[z1,z2,z3,z34,z5,z6,z184])],[(1,[z1,z2,z3,z63,z5,z6]),(0,[z89,z1,z2,z3,z126,z5,z6]),(0,[z557,z1,z2,z3,z4,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z33])],[(0,[z493,z1,z2,z185,z3,z5,z6])],[(0,[z1,z2,z110,z3,z4,z5,z6]),(0,[z1,z636,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z27,z5,z6,z188]),(0,[z2,z3,z28,z4,z27,z5,z6]),(0,[z1,z2,z3,z34,z28,z5,z6]),(0,[z1,z2,z3,z4,z5,z30,z305]),(0,[z1,z2,z3,z34,z204,z5,z6]),(1,[z1,z2,z185,z4,z5,z186]),(0,[z1,z2,z3,z233,z34,z5,z6])],[(0,[z221,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z6,z206,z33])],[(0,[z89,z1,z2,z3,z28,z5,z6]),(0,[z1,z2,z3,z4,z5,z29,z192]),(0,[z1,z2,z185,z3,z4,z5,z30]),(0,[z1,z197,z2,z3,z4,z182,z6])]],
   [[(0,[z1,z2,z3,z198,z27,z5,z6]),(1,[z1,z2,z238,z4,z5,z6])],[(0,[z1,z2,z696,z3,z4,z5,z6])],[(0,[z39,z1,z2,z3,z27,z5,z6]),(0,[z520,z1,z2,z3,z4,z5,z6]),(0,[z183,z1,z2,z3,z4,z5,z184]),(0,[z617,z1,z2,z3,z4,z5,z6])],[(0,[z2,z26,z3,z4,z5,z6,z29]),(0,[z1,z323,z2,z3,z4,z5,z6]),(0,[z1,z2,z517,z185,z3,z5,z6]),(0,[z1,z2,z664,z3,z34,z5,z6])],[(1,[z170,z1,z36,z4,z5,z6]),(0,[z1,z2,z3,z4,z174,z6,z196]),(0,[z183,z1,z2,z3,z4,z577,z6]),(0,[z1,z2,z3,z4,z5,z6,z620])],[(0,[z1,z2,z26,z3,z34,z5,z6]),(0,[z1,z598,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z229,z28,z5,z6]),(0,[z1,z2,z3,z4,z225,z5,z6]),(0,[z1,z2,z106,z3,z4,z5,z30]),(0,[z1,z2,z3,z36,z5,z6,z33])],[(0,[z572,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z186,z6,z33])],[(0,[z152,z1,z2,z3,z4,z5,z220]),(0,[z1,z2,z3,z47,z28,z5,z6])],[(1,[z1,z2,z3,z425,z5,z6])],[(0,[z151,z31,z1,z2,z3,z5,z6]),(0,[z1,z2,z32,z3,z195,z5,z6])],[],[(0,[z1,z306,z2,z3,z4,z5,z30]),(0,[z181,z1,z2,z3,z4,z38,z6])],[(0,[z1,z2,z3,z204,z4,z5,z29]),(1,[z1,z306,z2,z3,z4,z6]),(1,[z31,z1,z2,z3,z5,z6])],[(0,[z181,z1,z2,z3,z28,z5,z6]),(0,[z1,z177,z2,z3,z4,z5,z178]),(0,[z1,z702,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z202,z5,z6,z33]),(0,[z700,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z195,z5,z196])],[(0,[z68,z1,z2,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z38,z6]),(0,[z151,z1,z2,z3,z28,z5,z6]),(0,[z1,z171,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z28,z28,z5,z6]),(0,[z165,z1,z2,z110,z3,z4,z6]),(0,[z31,z1,z2,z3,z36,z5,z6]),(0,[z1,z2,z110,z3,z4,z109,z6])],[(0,[z8,z1,z2,z3,z4,z5,z30]),(0,[z224,z1,z2,z3,z28,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z252]),(0,[z31,z1,z2,z32,z3,z5,z6]),(0,[z537,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z92,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z675,z5,z6]),(0,[z1,z678,z2,z3,z4,z5,z6])],[(0,[z24,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z104,z6]),(0,[z2,z92,z3,z105,z4,z5,z6])],[(0,[z8,z1,z2,z3,z61,z5,z6]),(0,[z1,z2,z3,z108,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z222]),(0,[z35,z1,z2,z3,z4,z5,z30])],[(0,[z8,z2,z3,z4,z5,z6,z29]),(0,[z165,z1,z2,z3,z4,z5,z242]),(0,[z35,z169,z2,z3,z4,z5,z6])],[(0,[z1,z37,z2,z3,z27,z5,z6]),(1,[z1,z2,z3,z4,z5,z262]),(0,[z1,z177,z2,z3,z34,z5,z6]),(0,[z1,z2,z3,z205,z5,z6,z33]),(0,[z692,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z34,z5,z6,z176]),(0,[z1,z2,z3,z4,z5,z6,z477])],[(0,[z1,z9,z2,z3,z4,z5,z29]),(0,[z1,z2,z3,z4,z168,z5,z29]),(0,[z1,z2,z106,z4,z5,z6,z184]),(0,[z1,z199,z2,z3,z5,z6,z33])],[(0,[z1,z2,z3,z4,z5,z563,z6])],[(0,[z1,z2,z3,z4,z200,z5,z29]),(0,[z1,z2,z3,z4,z5,z457,z6]),(0,[z1,z2,z32,z3,z5,z109,z6])],[(0,[z1,z2,z3,z198,z28,z5,z6]),(0,[z39,z1,z2,z3,z4,z38,z6]),(0,[z1,z2,z3,z523,z4,z5,z6]),(0,[z1,z574,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z663,z4,z5,z6])],[(0,[z1,z2,z3,z11,z4,z5,z6]),(0,[z1,z2,z3,z113,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z342,z6])],[(0,[z1,z2,z3,z4,z5,z116,z6]),(1,[z179,z1,z2,z3,z5,z6]),(0,[z39,z1,z2,z3,z28,z5,z6]),(0,[z167,z1,z2,z3,z4,z168,z6])],[]],
   [[(0,[z1,z197,z2,z3,z27,z5,z6]),(1,[z1,z2,z3,z280,z5,z6])],[(0,[z88,z1,z91,z3,z4,z5,z6]),(0,[z1,z2,z3,z142,z4,z5,z6])],[(0,[z165,z1,z2,z3,z4,z5,z244]),(1,[z1,z199,z3,z200,z5,z6]),(0,[z1,z2,z390,z3,z4,z5,z6]),(0,[z1,z173,z2,z3,z4,z174,z6]),(0,[z1,z373,z2,z3,z34,z5,z6])],[(0,[z1,z2,z3,z4,z83,z5,z6]),(0,[z170,z1,z2,z3,z27,z5,z6]),(0,[z1,z2,z3,z250,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z69]),(1,[z1,z90,z3,z4,z5,z6]),(0,[z1,z2,z3,z208,z27,z5,z6]),(0,[z152,z1,z2,z3,z34,z5,z6]),(0,[z263,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z517,z32,z3,z5,z6])],[(0,[z1,z2,z3,z189,z4,z5,z6]),(0,[z31,z1,z37,z2,z3,z5,z6]),(0,[z31,z1,z2,z3,z195,z5,z6]),(0,[z1,z2,z32,z3,z207,z5,z6])],[(0,[z1,z2,z302,z3,z4,z5,z6])],[(0,[z1,z2,z75,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z136]),(0,[z1,z2,z106,z3,z4,z5,z29]),(0,[z201,z1,z2,z3,z4,z5,z29]),(0,[z1,z2,z110,z3,z34,z5,z6]),(1,[z1,z2,z3,z4,z578,z6])],[(0,[z1,z2,z3,z4,z118,z5,z6]),(0,[z165,z1,z2,z3,z4,z166,z6]),(0,[z1,z2,z3,z4,z5,z6,z272])],[(0,[z1,z1,z2,z3,z4,z5,z29]),(0,[z1,z2,z3,z304,z4,z5,z30]),(0,[z1,z2,z3,z501,z4,z5,z6]),(0,[z181,z1,z2,z110,z4,z5,z6])],[(0,[z1,z2,z3,z194,z4,z5,z6])],[(0,[z175,z1,z2,z32,z3,z5,z6]),(0,[z1,z2,z3,z5,z6,z6,z33])],[(0,[z1,z2,z3,z28,z5,z6,z176]),(0,[z1,z543,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z34,z5,z6,z33])],[],[(0,[z89,z1,z2,z3,z5,z6,z33]),(0,[z1,z292,z2,z3,z4,z5,z6])],[(0,[z1,z9,z2,z3,z4,z5,z6]),(0,[z10,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z168,z5,z6]),(0,[z1,z2,z3,z4,z271,z5,z6]),(0,[z1,z2,z3,z233,z4,z5,z29]),(0,[z1,z2,z3,z182,z5,z6,z33]),(0,[z1,z2,z3,z695,z4,z5,z6])]],
   [[(1,[z331,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z354,z4,z5,z6]),(0,[z1,z367,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z524])],[(0,[z1,z2,z3,z4,z344,z5,z6]),(0,[z1,z2,z3,z505,z4,z5,z6]),(1,[z1,z2,z3,z5,z6,z652])],[(0,[z1,z2,z3,z4,z5,z29,z206]),(0,[z1,z173,z2,z3,z4,z5,z30]),(0,[z1,z2,z3,z4,z5,z328,z6]),(0,[z1,z37,z2,z3,z4,z344,z6]),(0,[z375,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z207,z202,z5,z6]),(0,[z489,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z207,z208,z4,z6])],[(0,[z1,z2,z3,z4,z619,z5,z6])],[(0,[z1,z2,z3,z4,z352,z5,z6]),(0,[z1,z2,z32,z3,z3,z5,z6])],[(0,[z1,z2,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z187,z4,z5,z6]),(1,[z1,z2,z226,z3,z5,z6]),(0,[z1,z327,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z34,z661,z5,z6]),(0,[z1,z197,z2,z3,z198,z4,z6])],[(0,[z88,z1,z2,z3,z34,z5,z6]),(0,[z1,z276,z2,z3,z4,z5,z6]),(0,[z1,z199,z2,z3,z4,z370,z6]),(0,[z31,z1,z2,z3,z5,z109,z6]),(0,[z484,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z26,z3,z4,z5,z29]),(0,[z167,z1,z2,z3,z260,z5,z6]),(0,[z1,z2,z32,z3,z202,z5,z6]),(0,[z1,z2,z204,z4,z203,z5,z6]),(0,[z1,z2,z3,z570,z4,z5,z6])],[(0,[z170,z31,z1,z2,z3,z5,z6])],[(0,[z1,z199,z2,z3,z208,z5,z6]),(0,[z1,z2,z3,z407,z4,z5,z6])],[(0,[z1,z2,z3,z546,z5,z109,z6])],[(0,[z1,z2,z3,z28,z223,z5,z6]),(0,[z1,z2,z3,z4,z435,z5,z6]),(0,[z651,z1,z2,z3,z5,z6,z33])],[(0,[z1,z26,z3,z4,z5,z38,z6]),(0,[z1,z197,z2,z3,z28,z5,z6]),(0,[z35,z2,z3,z4,z168,z5,z6]),(0,[z1,z2,z3,z453,z4,z5,z6]),(0,[z1,z2,z3,z4,z458,z5,z6]),(0,[z1,z2,z4,z5,z186,z6,z184])],[(0,[z1,z2,z106,z3,z4,z5,z6]),(0,[z201,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z92,z3,z34,z5,z6]),(0,[z167,z1,z2,z3,z4,z5,z29]),(0,[z1,z2,z3,z288,z4,z5,z29]),(0,[z309,z1,z2,z3,z4,z5,z6]),(1,[z1,z573,z3,z4,z5,z6])],[(0,[z1,z1,z2,z3,z4,z5,z6]),(0,[z170,z1,z2,z3,z28,z5,z6]),(0,[z169,z1,z2,z3,z4,z5,z30]),(0,[z1,z273,z2,z3,z4,z5,z29]),(0,[z1,z2,z3,z5,z30,z6,z303])]],
   [[(0,[z1,z2,z3,z105,z4,z5,z30]),(0,[z151,z1,z2,z3,z5,z6,z33]),(0,[z1,z2,z3,z208,z28,z5,z6]),(0,[z1,z2,z3,z28,z5,z6,z33]),(0,[z31,z1,z2,z3,z207,z5,z6]),(0,[z511,z1,z2,z32,z3,z5,z6]),(0,[z1,z653,z2,z3,z4,z5,z6])],[(1,[z1,z2,z3,z566,z5,z6])],[(0,[z0,z1,z2,z3,z4,z5,z30]),(0,[z1,z2,z3,z280,z4,z5,z6]),(0,[z1,z86,z2,z3,z4,z5,z29]),(0,[z1,z2,z3,z4,z5,z512,z6]),(0,[z1,z2,z3,z207,z4,z6,z206])],[(1,[z1,z2,z3,z4,z5,z104]),(0,[z169,z2,z3,z4,z5,z6,z29]),(0,[z1,z2,z3,z4,z401,z5,z6])],[(0,[z167,z2,z3,z4,z168,z5,z6]),(0,[z1,z2,z411,z3,z4,z5,z6]),(0,[z1,z2,z3,z549,z4,z5,z6]),(0,[z668,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z114,z28,z5,z6]),(0,[z1,z2,z3,z233,z4,z5,z6]),(0,[z1,z2,z3,z234,z4,z5,z6]),(0,[z311,z1,z2,z3,z4,z5,z6]),(0,[z31,z1,z2,z3,z490,z5,z6])],[(0,[z103,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z284]),(0,[z1,z2,z3,z198,z4,z6,z196])],[(0,[z1,z2,z3,z4,z5,z216,z6]),(0,[z165,z2,z3,z4,z5,z166,z6])],[(0,[z1,z2,z3,z287,z4,z5,z29]),(0,[z1,z2,z3,z642,z4,z5,z6])],[],[(0,[z1,z2,z3,z4,z5,z6,z299])],[(1,[z1,z2,z3,z338,z5,z6]),(0,[z1,z173,z3,z4,z5,z38,z6]),(0,[z1,z2,z3,z198,z5,z6,z33])],[(0,[z0,z1,z2,z3,z15,z5,z6]),(0,[z8,z1,z2,z3,z4,z5,z71]),(0,[z1,z2,z3,z4,z27,z5,z30]),(0,[z35,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z195,z5,z29]),(0,[z1,z2,z3,z550,z4,z5,z6]),(0,[z1,z2,z3,z34,z208,z5,z6])],[(0,[z1,z2,z26,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z30,z186]),(0,[z1,z2,z3,z4,z5,z6,z384]),(0,[z39,z1,z2,z3,z5,z6,z33]),(0,[z1,z2,z3,z472,z4,z5,z6]),(0,[z662,z1,z2,z3,z34,z5,z6])],[(0,[z1,z2,z3,z4,z182,z166,z6]),(0,[z175,z1,z3,z4,z5,z6,z176])],[(0,[z1,z2,z3,z4,z5,z286,z29]),(0,[z1,z2,z3,z290,z4,z5,z29]),(0,[z1,z2,z3,z386,z4,z5,z6]),(0,[z31,z1,z2,z3,z3,z5,z6])]],
   [[(0,[z1,z2,z3,z389,z4,z5,z6]),(0,[z1,z2,z3,z34,z666,z5,z6])],[(0,[z1,z2,z3,z4,z5,z29,z53]),(0,[z1,z2,z3,z202,z5,z6,z206]),(1,[z1,z2,z3,z456,z5,z6])],[(0,[z151,z1,z2,z3,z4,z5,z164]),(0,[z1,z2,z106,z185,z4,z5,z6]),(0,[z31,z1,z2,z3,z202,z5,z6]),(0,[z139,z31,z1,z2,z3,z5,z6]),(0,[z31,z1,z2,z3,z5,z488,z6])],[(0,[z1,z173,z2,z3,z4,z5,z29])],[(0,[z167,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z235,z3,z4,z5,z6]),(0,[z1,z2,z3,z288,z4,z5,z6]),(0,[z1,z2,z628,z3,z4,z5,z6])],[(1,[z1,z2,z3,z27,z5,z29]),(0,[z1,z273,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z703,z4,z5,z6])],[(0,[z1,z2,z92,z36,z4,z5,z6]),(0,[z1,z2,z478,z3,z4,z5,z6]),(1,[z183,z1,z2,z4,z5,z184])],[(0,[z1,z2,z3,z4,z146,z5,z6]),(0,[z1,z199,z2,z3,z205,z5,z6])],[(0,[z1,z86,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z36,z4,z5,z30])],[(0,[z1,z2,z3,z27,z168,z5,z6]),(0,[z1,z2,z3,z182,z5,z6,z565]),(0,[z1,z2,z3,z205,z5,z6,z206])],[(0,[z35,z2,z26,z3,z4,z5,z6]),(0,[z1,z9,z2,z3,z34,z5,z6]),(0,[z1,z2,z3,z4,z5,z473,z6])],[(0,[z1,z2,z3,z4,z174,z5,z30]),(1,[z1,z2,z3,z5,z30,z33]),(0,[z31,z31,z1,z2,z3,z5,z6])],[(0,[z151,z152,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z109,z29]),(0,[z31,z1,z2,z4,z203,z5,z6]),(0,[z1,z2,z3,z5,z6,z33,z384]),(0,[z1,z2,z3,z658,z4,z5,z6])],[(0,[z1,z2,z3,z4,z77,z5,z6]),(0,[z1,z2,z3,z287,z4,z5,z6]),(0,[z1,z2,z3,z612,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z688])],[(0,[z1,z2,z3,z4,z575,z5,z6])]],
   [[],[(0,[z1,z2,z3,z105,z4,z5,z29]),(1,[z89,z2,z3,z4,z5,z29]),(1,[z175,z1,z3,z4,z5,z176]),(0,[z1,z2,z3,z674,z4,z5,z6])],[(0,[z1,z2,z3,z4,z298,z5,z6]),(0,[z1,z2,z32,z3,z5,z6,z176]),(0,[z1,z2,z3,z4,z195,z5,z6])],[(0,[z350,z1,z2,z3,z4,z5,z6]),(0,[z1,z387,z2,z3,z4,z5,z6]),(0,[z1,z2,z32,z204,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z262]),(0,[z1,z323,z2,z3,z36,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z332]),(0,[z1,z2,z3,z464,z4,z5,z6])],[(0,[z1,z2,z3,z28,z5,z6,z232]),(0,[z1,z2,z3,z257,z4,z5,z6]),(0,[z1,z2,z3,z290,z4,z5,z6]),(0,[z493,z31,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z109,z6,z33]),(0,[z1,z2,z3,z34,z182,z5,z6])],[],[],[(0,[z88,z1,z2,z3,z4,z5,z29]),(1,[z1,z2,z3,z5,z6,z232]),(0,[z351,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z106,z3,z34,z5,z6]),(0,[z201,z1,z2,z3,z34,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z656])],[(0,[z169,z1,z2,z3,z279,z5,z6]),(0,[z1,z2,z3,z205,z4,z5,z30]),(0,[z1,z173,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z284,z29]),(0,[z1,z373,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z480,z4,z5,z6]),(0,[z1,z2,z3,z34,z205,z5,z6]),(0,[z1,z2,z3,z34,z4,z5,z33])],[(1,[z1,z2,z3,z27,z5,z6]),(0,[z1,z2,z226,z3,z28,z5,z6]),(0,[z1,z199,z2,z3,z4,z5,z30]),(0,[z183,z175,z1,z2,z3,z4,z5]),(0,[z1,z197,z2,z3,z5,z6,z33]),(0,[z641,z1,z2,z3,z5,z6,z33])],[(0,[z1,z2,z3,z4,z5,z122,z30]),(0,[z1,z2,z3,z545,z5,z109,z6])],[(0,[z1,z337,z2,z3,z4,z5,z6])],[(0,[z170,z1,z2,z3,z5,z6,z33]),(0,[z1,z2,z3,z34,z5,z6,z206]),(0,[z1,z2,z3,z698,z4,z5,z6])],[(0,[z89,z1,z2,z105,z4,z5,z6]),(0,[z1,z2,z3,z382,z4,z5,z6]),(0,[z1,z2,z3,z208,z5,z6,z33])]],
   [[(0,[z1,z2,z59,z3,z4,z5,z6]),(0,[z1,z2,z92,z3,z4,z5,z29]),(0,[z1,z2,z3,z4,z5,z6,z681])],[(1,[z1,z2,z3,z28,z5,z29])],[(0,[z1,z554,z2,z3,z4,z5,z6])],[(0,[z78,z1,z2,z3,z27,z5,z6]),(0,[z449,z1,z2,z3,z4,z5,z6]),(0,[z183,z1,z177,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z109,z6]),(0,[z1,z2,z608,z3,z4,z5,z6])],[(1,[z1,z2,z3,z4,z5,z134]),(0,[z175,z31,z1,z2,z3,z5,z6]),(0,[z175,z1,z2,z185,z3,z4,z5]),(0,[z487,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z540,z6])],[(0,[z95,z1,z2,z3,z4,z5,z6]),(0,[z165,z1,z2,z3,z239,z5,z6]),(1,[z1,z2,z3,z304,z5,z30])],[(0,[z115,z1,z2,z3,z4,z5,z6]),(0,[z694,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z105,z4,z5,z6]),(0,[z1,z2,z141,z3,z4,z5,z6]),(0,[z1,z2,z3,z28,z174,z5,z6]),(0,[z165,z181,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z6,z269]),(0,[z35,z1,z2,z3,z34,z5,z6]),(0,[z1,z2,z3,z4,z567,z5,z6])],[(0,[z1,z2,z3,z4,z324,z5,z6])],[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z115,z1,z2,z3,z105,z4,z6]),(0,[z1,z2,z185,z36,z4,z5,z6]),(0,[z1,z2,z3,z4,z182,z6,z196])],[(0,[z181,z1,z2,z4,z5,z109,z6])],[],[(0,[z1,z2,z3,z4,z5,z130,z6]),(0,[z1,z2,z3,z4,z5,z6,z445]),(0,[z1,z2,z648,z3,z4,z5,z6]),(0,[z676,z1,z2,z3,z4,z5,z6])],[(0,[z31,z1,z2,z3,z5,z6,z176]),(0,[z1,z2,z3,z4,z5,z6,z618]),(0,[z1,z2,z3,z34,z5,z6,z665])],[(0,[z1,z76,z2,z3,z4,z5,z6]),(0,[z88,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z34,z4,z5,z30])],[(0,[z167,z1,z2,z3,z34,z5,z6]),(0,[z1,z3,z36,z4,z5,z6,z176]),(0,[z1,z2,z3,z661,z4,z5,z6]),(1,[z1,z197,z2,z3,z198,z4])]],
   [[(0,[z89,z1,z2,z3,z4,z5,z30]),(0,[z1,z2,z3,z28,z5,z6,z184]),(0,[z165,z167,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z244])],[(0,[z1,z2,z3,z191,z27,z5,z6]),(0,[z1,z2,z3,z5,z166,z6,z33]),(0,[z201,z1,z2,z3,z200,z5,z6]),(0,[z1,z431,z2,z3,z4,z5,z6])],[(1,[z1,z2,z3,z126,z5,z6]),(0,[z1,z2,z3,z28,z5,z6,z206]),(0,[z1,z2,z3,z4,z5,z297,z6]),(0,[z1,z2,z3,z4,z490,z5,z6]),(1,[z1,z2,z3,z583,z5,z6])],[(0,[z31,z152,z1,z2,z3,z5,z6]),(1,[z1,z2,z3,z5,z6,z492])],[(0,[z89,z2,z3,z4,z5,z6,z29]),(0,[z1,z2,z3,z209,z27,z5,z6]),(0,[z1,z2,z3,z210,z4,z5,z29]),(0,[z147,z1,z2,z3,z4,z5,z30]),(0,[z1,z2,z3,z433,z4,z5,z6]),(0,[z596,z1,z2,z3,z4,z5,z6])],[(0,[z31,z1,z2,z3,z105,z5,z6]),(0,[z1,z2,z3,z526,z4,z5,z6])],[(0,[z1,z2,z3,z325,z4,z5,z6])],[(0,[z0,z2,z26,z3,z4,z5,z6]),(1,[z1,z2,z3,z28,z5,z6]),(0,[z167,z1,z197,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z555,z5,z6]),(0,[z1,z2,z3,z566,z4,z5,z6])],[(0,[z1,z2,z3,z333,z36,z4,z5]),(0,[z1,z2,z3,z4,z370,z5,z6]),(0,[z421,z1,z2,z3,z4,z5,z6]),(0,[z1,z483,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z643,z4,z5,z6])],[(1,[z1,z2,z3,z340,z5,z6]),(0,[z1,z451,z2,z3,z4,z5,z6])],[(1,[z1,z2,z3,z4,z5,z102])],[(0,[z143,z1,z2,z3,z4,z5,z6]),(0,[z1,z253,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z27,z195,z5,z6])],[],[],[(0,[z31,z167,z1,z2,z3,z5,z6]),(0,[z181,z1,z2,z3,z4,z5,z30]),(0,[z369,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z186,z6,z599])]],
   [[(0,[z1,z2,z3,z583,z4,z5,z6]),(0,[z1,z685,z2,z3,z4,z5,z6])],[(0,[z0,z1,z26,z3,z4,z5,z6]),(0,[z31,z39,z1,z2,z3,z5,z6]),(0,[z1,z3,z4,z5,z178,z6,z176])],[(0,[z1,z2,z3,z230,z28,z5,z6]),(0,[z1,z2,z3,z4,z246,z5,z6])],[(0,[z1,z2,z185,z3,z4,z5,z29]),(0,[z1,z173,z2,z3,z416,z5,z6])],[(0,[z1,z173,z2,z3,z34,z5,z6])],[(0,[z1,z2,z3,z277,z4,z5,z6]),(0,[z662,z1,z2,z3,z4,z5,z6])],[(1,[z1,z2,z3,z4,z368,z6]),(0,[z417,z1,z2,z3,z4,z5,z6])],[(0,[z84,z1,z2,z3,z4,z5,z30]),(0,[z1,z670,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z607,z4,z5,z6]),(0,[z655,z1,z2,z3,z5,z6,z33])],[(0,[z1,z2,z3,z207,z27,z5,z6])],[(0,[z1,z2,z3,z210,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z597]),(1,[z1,z2,z3,z209,z5,z33])],[(0,[z9,z2,z26,z3,z4,z5,z6]),(0,[z437,z1,z2,z3,z4,z5,z6])],[(1,[z1,z2,z11,z4,z5,z6]),(0,[z20,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z27,z5,z109,z6])],[(0,[z1,z2,z32,z3,z27,z5,z6]),(0,[z1,z2,z3,z4,z282,z5,z6]),(0,[z1,z2,z3,z425,z4,z5,z6]),(0,[z1,z2,z3,z4,z471,z5,z6]),(0,[z1,z2,z3,z4,z5,z560,z6]),(0,[z1,z2,z573,z3,z4,z5,z6])],[(0,[z39,z1,z2,z3,z4,z5,z30]),(0,[z201,z1,z2,z32,z3,z5,z6])]],
   [[(0,[z1,z2,z3,z209,z28,z5,z6])],[],[(0,[z1,z2,z3,z105,z34,z5,z6]),(0,[z1,z2,z3,z5,z38,z6,z33])],[(0,[z442,z1,z2,z3,z4,z5,z6]),(0,[z31,z1,z177,z2,z3,z5,z6]),(0,[z1,z2,z517,z3,z5,z6,z33])],[(0,[z0,z1,z2,z3,z34,z5,z6]),(1,[z1,z2,z3,z240,z5,z6]),(0,[z1,z2,z3,z322,z4,z5,z6]),(0,[z1,z2,z3,z5,z178,z6,z479]),(0,[z1,z571,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z544,z6])],[(0,[z8,z1,z2,z3,z4,z5,z29]),(0,[z129,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z358,z5,z6])],[(0,[z311,z1,z2,z32,z3,z5,z6]),(0,[z1,z2,z3,z34,z663,z5,z6])],[(1,[z572,z2,z3,z4,z5,z6])],[(0,[z35,z1,z2,z3,z4,z5,z29]),(0,[z1,z2,z185,z3,z4,z5,z6])],[(0,[z1,z124,z2,z3,z4,z5,z6]),(0,[z165,z1,z2,z3,z4,z5,z30]),(0,[z1,z37,z2,z3,z4,z342,z6])],[(0,[z1,z2,z54,z3,z4,z5,z6]),(0,[z1,z256,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z456,z4,z5,z6]),(0,[z1,z2,z3,z507,z4,z5,z6])],[(0,[z8,z9,z2,z3,z4,z5,z6]),(0,[z152,z1,z2,z3,z4,z5,z222]),(1,[z1,z2,z3,z304,z5,z6]),(0,[z1,z2,z3,z34,z5,z178,z6]),(1,[z1,z2,z3,z34,z5,z33])],[(0,[z1,z2,z145,z3,z4,z5,z6]),(0,[z1,z2,z3,z304,z5,z30,z6]),(0,[z1,z197,z2,z3,z4,z38,z6]),(0,[z1,z2,z32,z3,z174,z5,z6]),(0,[z1,z2,z3,z4,z5,z679,z6])],[(0,[z119,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z222,z6]),(0,[z165,z2,z3,z4,z5,z6,z29]),(0,[z283,z1,z2,z3,z4,z5,z29]),(0,[z1,z2,z3,z426,z5,z38,z6]),(0,[z1,z534,z2,z3,z4,z5,z6]),(0,[z1,z2,z704,z3,z4,z5,z6])],[(0,[z1,z2,z26,z32,z3,z5,z6]),(0,[z60,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z112,z5,z6]),(0,[z1,z2,z291,z3,z4,z5,z6]),(0,[z1,z2,z3,z701,z4,z5,z6])]],
   [[],[(0,[z133,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z208,z4,z38,z6]),(1,[z1,z483,z2,z3,z5,z6]),(0,[z1,z2,z3,z503,z4,z5,z6]),(0,[z1,z2,z3,z208,z5,z6,z206]),(0,[z1,z2,z3,z633,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z19,z6]),(0,[z0,z1,z2,z3,z4,z5,z25])],[(0,[z35,z1,z2,z3,z296,z5,z6])],[(0,[z1,z37,z2,z3,z4,z5,z30]),(0,[z1,z2,z3,z4,z5,z55,z30]),(0,[z343,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z207,z28,z5,z6]),(0,[z31,z1,z197,z2,z3,z5,z6]),(0,[z1,z2,z3,z592,z4,z5,z6])],[(0,[z88,z2,z3,z105,z4,z5,z6]),(0,[z1,z306,z2,z3,z4,z5,z6]),(0,[z1,z2,z32,z3,z5,z6,z184]),(1,[z1,z2,z3,z5,z6,z33])],[(0,[z1,z2,z110,z4,z182,z5,z6])],[(0,[z175,z1,z2,z3,z456,z5,z6])],[(0,[z35,z8,z2,z3,z4,z5,z6]),(0,[z88,z1,z2,z3,z96,z5,z6]),(0,[z31,z1,z2,z3,z27,z5,z6]),(0,[z1,z2,z3,z204,z27,z5,z6]),(0,[z241,z1,z2,z3,z4,z5,z6]),(0,[z1,z177,z3,z36,z4,z5,z6]),(0,[z1,z2,z3,z499,z4,z5,z6])],[(0,[z1,z2,z32,z3,z28,z5,z6]),(0,[z31,z169,z1,z2,z3,z5,z6]),(0,[z1,z419,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z176]),(0,[z1,z2,z32,z3,z204,z5,z6]),(0,[z644,z1,z2,z3,z4,z5,z6])],[(0,[z147,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z289,z5,z29]),(0,[z495,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z638,z3,z4,z5,z6])],[(0,[z8,z1,z2,z3,z4,z5,z6]),(1,[z165,z2,z3,z4,z166,z6]),(0,[z183,z1,z2,z3,z4,z5,z30]),(1,[z1,z2,z453,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z652])],[(0,[z1,z197,z2,z3,z4,z5,z30]),(0,[z1,z3,z4,z174,z5,z38,z6]),(0,[z1,z2,z3,z525,z4,z5,z6])],[(1,[z1,z2,z3,z4,z458,z6])],[(1,[z1,z2,z3,z279,z5,z6]),(0,[z7,z1,z2,z3,z4,z5,z30])]],
   [[(1,[z139,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z28,z5,z178,z6]),(0,[z1,z2,z3,z349,z4,z5,z6]),(0,[z359,z1,z2,z3,z4,z5,z6])],[(0,[z1,z48,z2,z3,z4,z5,z6]),(0,[z52,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z134]),(0,[z1,z2,z3,z227,z4,z5,z6]),(0,[z1,z2,z3,z4,z427,z5,z6]),(0,[z461,z1,z2,z3,z4,z5,z6]),(0,[z1,z177,z2,z32,z3,z5,z6]),(0,[z1,z569,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z34,z5,z186,z6])],[(0,[z1,z2,z3,z406,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z640])],[(1,[z1,z2,z3,z4,z577,z6])],[(0,[z283,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z446,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z548]),(0,[z1,z2,z3,z584,z5,z6,z184])],[(1,[z1,z2,z3,z5,z6,z192])],[(1,[z1,z2,z3,z4,z6,z305]),(0,[z1,z2,z3,z527,z4,z5,z6]),(0,[z1,z2,z3,z627,z4,z5,z6]),(0,[z397,z1,z2,z3,z5,z6,z33])],[(0,[z1,z2,z3,z4,z5,z244,z6]),(0,[z1,z2,z3,z254,z4,z5,z30])],[(0,[z157,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z164]),(0,[z321,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z425,z5,z38,z6]),(0,[z31,z1,z2,z3,z174,z5,z6])],[(0,[z1,z2,z3,z4,z223,z5,z6]),(1,[z1,z2,z664,z3,z5,z6])],[(0,[z1,z2,z3,z34,z203,z5,z6])],[(0,[z1,z2,z3,z4,z496,z5,z6])],[(0,[z139,z1,z2,z3,z28,z5,z6])],[(0,[z0,z1,z2,z3,z4,z19,z6]),(0,[z1,z199,z2,z3,z34,z5,z6])],[(0,[z152,z1,z2,z32,z3,z5,z6])],[(1,[z1,z2,z3,z4,z5,z71]),(0,[z1,z2,z3,z4,z174,z168,z6]),(0,[z1,z2,z3,z4,z5,z267,z6]),(0,[z1,z2,z3,z4,z5,z29,z120]),(0,[z1,z2,z3,z4,z5,z29,z196]),(0,[z1,z2,z3,z466,z4,z5,z6]),(0,[z31,z1,z2,z3,z205,z5,z6]),(0,[z183,z1,z2,z4,z5,z6,z184]),(0,[z1,z2,z3,z209,z5,z6,z33])]],
   [[(0,[z1,z2,z3,z4,z182,z5,z30])],[(0,[z1,z2,z3,z4,z5,z5,z6]),(0,[z1,z2,z3,z4,z289,z5,z6]),(0,[z31,z1,z2,z3,z5,z6,z492]),(0,[z31,z1,z2,z3,z5,z6,z184]),(0,[z1,z2,z3,z587,z4,z5,z6])],[(0,[z175,z1,z2,z3,z27,z5,z6]),(0,[z1,z2,z3,z4,z5,z30,z176])],[(1,[z1,z2,z3,z239,z5,z6]),(0,[z169,z1,z2,z3,z4,z5,z29]),(0,[z1,z2,z3,z304,z4,z5,z6]),(1,[z1,z2,z3,z4,z370,z6])],[(0,[z8,z1,z26,z3,z4,z5,z6]),(0,[z1,z2,z3,z34,z5,z6,z29]),(0,[z1,z2,z3,z202,z4,z5,z30]),(0,[z175,z1,z2,z3,z4,z5,z176]),(0,[z1,z2,z185,z3,z34,z5,z6])],[(0,[z1,z2,z3,z28,z5,z186,z6]),(0,[z31,z1,z2,z3,z28,z5,z6]),(0,[z1,z2,z3,z204,z28,z5,z6]),(0,[z313,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z353,z3,z4,z5,z6]),(0,[z31,z1,z2,z3,z204,z5,z6])],[(0,[z0,z1,z2,z3,z4,z5,z29]),(0,[z1,z2,z3,z4,z338,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z428]),(0,[z1,z2,z3,z4,z498,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z102]),(1,[z1,z2,z3,z259,z5,z6]),(0,[z31,z1,z2,z485,z3,z5,z6]),(0,[z95,z1,z2,z32,z3,z5,z6]),(0,[z1,z2,z3,z689,z4,z5,z6])],[],[(0,[z1,z2,z3,z27,z112,z5,z6])],[(0,[z1,z2,z3,z4,z330,z5,z6])],[(1,[z1,z2,z3,z4,z98,z6]),(0,[z1,z2,z3,z4,z394,z5,z6]),(0,[z181,z1,z2,z3,z4,z109,z6])],[(0,[z167,z1,z2,z3,z4,z5,z264]),(0,[z377,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z32,z3,z105,z5,z6]),(0,[z183,z1,z2,z3,z4,z5,z29]),(1,[z1,z2,z3,z584,z5,z6])],[(0,[z1,z2,z3,z28,z203,z5,z6]),(1,[z1,z2,z3,z4,z30,z305]),(0,[z1,z2,z3,z4,z5,z6,z380]),(1,[z1,z2,z517,z3,z5,z6]),(0,[z1,z2,z3,z5,z6,z33,z33])],[(0,[z201,z1,z2,z3,z202,z5,z6]),(0,[z1,z2,z3,z34,z5,z38,z6])]],
   [[(0,[z58,z1,z2,z3,z4,z5,z6]),(0,[z88,z1,z2,z32,z3,z5,z6]),(0,[z1,z2,z3,z4,z27,z5,z29]),(0,[z1,z2,z3,z34,z5,z166,z6]),(1,[z1,z2,z3,z5,z6,z565]),(0,[z604,z1,z2,z3,z4,z5,z6])],[(0,[z165,z1,z2,z3,z4,z5,z6]),(0,[z1,z106,z3,z36,z4,z5,z6])],[(0,[z1,z2,z3,z193,z4,z5,z6]),(0,[z1,z2,z3,z667,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z500])],[(0,[z1,z2,z3,z27,z5,z6,z176]),(0,[z1,z2,z3,z207,z5,z6,z33])],[(0,[z0,z1,z2,z3,z4,z21,z6]),(0,[z1,z2,z3,z4,z5,z6,z582])],[(0,[z0,z8,z2,z3,z4,z5,z6]),(0,[z1,z2,z42,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z30,z33]),(0,[z1,z2,z3,z4,z578,z5,z6])],[(0,[z1,z2,z3,z4,z5,z49,z6]),(0,[z8,z1,z2,z3,z34,z5,z6]),(1,[z1,z2,z3,z4,z5,z242]),(0,[z1,z2,z3,z296,z4,z5,z6]),(0,[z1,z2,z3,z325,z36,z5,z6]),(0,[z1,z37,z177,z3,z4,z5,z6])],[(0,[z170,z1,z37,z3,z4,z5,z6])],[(0,[z169,z1,z2,z3,z4,z5,z6]),(0,[z309,z31,z1,z2,z3,z5,z6]),(0,[z1,z2,z32,z3,z5,z6,z33]),(0,[z1,z2,z3,z622,z4,z5,z6])],[(0,[z1,z2,z3,z650,z4,z5,z6]),(0,[z1,z2,z3,z34,z5,z6,z6])],[(1,[z1,z2,z3,z295,z5,z6])],[(0,[z1,z2,z3,z28,z182,z5,z6]),(0,[z165,z35,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z36,z4,z5,z29]),(0,[z1,z2,z3,z4,z5,z356,z6]),(0,[z1,z2,z3,z174,z5,z6,z33]),(0,[z1,z2,z3,z682,z4,z5,z6])],[(0,[z127,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z467,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z6,z33,z192])],[(0,[z161,z1,z2,z3,z4,z5,z6]),(0,[z175,z1,z2,z3,z28,z5,z6]),(1,[z1,z2,z3,z480,z5,z6])],[(0,[z165,z1,z236,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z174,z5,z29])]],
   [[(0,[z2,z3,z4,z168,z5,z6,z29]),(0,[z1,z2,z3,z4,z697,z5,z6])],[(0,[z181,z1,z2,z3,z34,z5,z6])],[(0,[z1,z2,z3,z113,z105,z5,z6]),(0,[z181,z1,z2,z3,z4,z174,z6])],[(0,[z1,z2,z3,z4,z5,z6,z232]),(1,[z169,z2,z3,z4,z5,z29]),(0,[z183,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z6,z652,z33])],[(0,[z1,z2,z3,z28,z5,z166,z6])],[(0,[z1,z177,z2,z3,z27,z5,z6]),(0,[z1,z2,z3,z28,z5,z6,z228]),(0,[z1,z2,z3,z231,z28,z5,z6]),(0,[z1,z2,z3,z202,z4,z5,z29]),(0,[z1,z2,z3,z4,z30,z6,z305]),(1,[z655,z1,z2,z3,z5,z6])],[(0,[z7,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z27,z5,z6]),(0,[z152,z2,z3,z28,z4,z5,z6]),(1,[z1,z2,z3,z5,z6,z303])],[(0,[z1,z2,z90,z3,z4,z5,z6]),(0,[z35,z2,z3,z105,z4,z5,z6]),(0,[z1,z2,z3,z233,z28,z5,z6]),(0,[z1,z2,z3,z426,z4,z5,z6])],[(0,[z1,z2,z32,z3,z5,z518,z6])],[(1,[z1,z2,z3,z4,z344,z6]),(0,[z1,z2,z3,z381,z4,z5,z6]),(0,[z400,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z591,z5,z6])],[],[(0,[z1,z9,z3,z36,z4,z5,z6]),(0,[z2,z3,z4,z168,z5,z166,z6])],[(0,[z1,z2,z3,z205,z4,z5,z29]),(0,[z515,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z659,z4,z5,z6])],[(0,[z89,z2,z92,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z150,z6])],[(0,[z93,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z264,z6]),(0,[z1,z199,z2,z3,z4,z5,z29]),(0,[z31,z1,z483,z2,z3,z5,z6])]],
   [[],[(0,[z39,z1,z2,z3,z34,z5,z6])],[(0,[z1,z2,z3,z190,z27,z5,z6]),(0,[z152,z1,z2,z3,z27,z5,z6]),(0,[z1,z2,z3,z34,z5,z30,z6]),(0,[z1,z2,z3,z36,z4,z5,z6]),(0,[z39,z1,z2,z3,z4,z174,z6]),(0,[z1,z2,z3,z4,z5,z488,z6]),(0,[z562,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z198,z4,z195,z5])],[(0,[z1,z9,z2,z32,z3,z5,z6]),(0,[z31,z1,z2,z3,z5,z6,z33]),(0,[z1,z2,z3,z204,z5,z6,z33]),(0,[z1,z2,z3,z207,z208,z5,z6])],[(0,[z64,z1,z2,z3,z4,z5,z6]),(0,[z151,z1,z2,z3,z4,z5,z30]),(0,[z1,z2,z110,z3,z27,z5,z6]),(0,[z1,z2,z3,z28,z4,z5,z30]),(0,[z1,z2,z3,z4,z174,z5,z6])],[(0,[z0,z1,z2,z3,z17,z5,z6]),(0,[z308,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z27,z5,z6,z192])],[(1,[z1,z2,z3,z4,z5,z30]),(0,[z183,z1,z2,z185,z4,z5,z6])],[(0,[z167,z1,z2,z3,z4,z5,z262]),(0,[z1,z2,z3,z416,z4,z5,z6]),(0,[z1,z2,z32,z3,z208,z5,z6]),(0,[z1,z197,z2,z3,z4,z109,z6])],[(0,[z1,z177,z2,z185,z3,z4,z5])],[(1,[z1,z2,z3,z61,z5,z6]),(0,[z1,z2,z3,z200,z27,z5,z6]),(0,[z1,z2,z3,z4,z5,z29,z29]),(0,[z1,z2,z3,z202,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z420,z6]),(0,[z432,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z32,z3,z5,z186,z6]),(0,[z1,z2,z3,z34,z5,z6,z196])],[(0,[z179,z1,z2,z3,z4,z5,z6]),(0,[z165,z1,z2,z3,z34,z5,z6]),(0,[z1,z2,z3,z5,z6,z184,z33]),(1,[z700,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z126,z5,z6]),(0,[z1,z2,z32,z106,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z610]),(0,[z1,z2,z3,z209,z4,z5,z33])],[(1,[z1,z2,z3,z5,z30,z303]),(0,[z1,z2,z3,z4,z5,z6,z460]),(0,[z1,z2,z3,z4,z5,z6,z492]),(0,[z1,z2,z3,z4,z547,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z184])],[]],
   [[(0,[z1,z2,z3,z198,z4,z5,z30])],[(0,[z1,z2,z32,z92,z3,z5,z6]),(0,[z1,z177,z2,z3,z28,z5,z6]),(0,[z1,z199,z3,z4,z200,z5,z6]),(0,[z683,z1,z2,z3,z4,z5,z6])],[(1,[z1,z2,z3,z15,z5,z6]),(1,[z1,z2,z141,z3,z5,z6]),(0,[z1,z2,z3,z34,z4,z5,z29])],[(0,[z201,z1,z3,z202,z4,z5,z6]),(0,[z351,z31,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z205,z4,z5,z6])],[(0,[z89,z1,z2,z3,z4,z5,z29]),(0,[z169,z1,z2,z3,z34,z5,z6]),(0,[z1,z2,z3,z293,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z542,z6])],[(0,[z1,z199,z2,z3,z4,z5,z6]),(0,[z1,z197,z2,z3,z4,z5,z196])],[(0,[z1,z2,z3,z4,z5,z122,z6]),(1,[z1,z2,z3,z193,z5,z6]),(0,[z1,z2,z3,z28,z5,z30,z6]),(0,[z1,z37,z2,z3,z34,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z558])],[(0,[z700,z2,z3,z198,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z164,z6])],[(0,[z1,z2,z3,z274,z4,z5,z6]),(0,[z1,z2,z3,z551,z4,z5,z6])],[(0,[z1,z171,z2,z3,z27,z5,z6]),(0,[z1,z2,z3,z556,z4,z5,z6])],[],[(0,[z1,z2,z92,z3,z27,z5,z6])],[(0,[z175,z1,z2,z3,z5,z6,z33]),(0,[z1,z531,z2,z3,z4,z5,z6]),(1,[z181,z1,z2,z4,z109,z6])],[(0,[z152,z1,z2,z3,z28,z5,z6]),(0,[z165,z1,z2,z3,z4,z168,z6]),(0,[z183,z1,z2,z3,z34,z5,z6]),(0,[z1,z2,z3,z210,z209,z4,z5])],[(0,[z1,z2,z3,z28,z5,z6,z196]),(0,[z487,z31,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z561,z6])]],
   [[(0,[z66,z1,z2,z3,z4,z5,z6]),(0,[z88,z89,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z100,z6]),(0,[z1,z2,z3,z27,z27,z5,z6]),(0,[z1,z197,z2,z3,z4,z174,z6])],[(0,[z1,z2,z110,z3,z28,z5,z6]),(0,[z35,z1,z2,z32,z3,z5,z6]),(0,[z1,z2,z3,z209,z4,z5,z30]),(1,[z1,z2,z3,z507,z5,z6]),(0,[z7,z1,z2,z3,z34,z5,z6])],[(0,[z1,z2,z32,z3,z182,z5,z6]),(0,[z1,z2,z3,z207,z205,z5,z6])],[(0,[z139,z1,z2,z92,z3,z5,z6]),(0,[z181,z1,z2,z3,z4,z5,z29]),(1,[z1,z323,z2,z3,z5,z6]),(0,[z175,z1,z2,z453,z4,z5,z6]),(0,[z1,z2,z3,z34,z210,z5,z6])],[(1,[z2,z3,z4,z5,z30,z29]),(0,[z1,z2,z3,z208,z4,z174,z6]),(0,[z476,z1,z2,z3,z4,z5,z6]),(0,[z31,z1,z2,z3,z208,z5,z6])],[(0,[z266,z1,z2,z3,z4,z5,z6]),(0,[z175,z1,z2,z3,z4,z458,z6])],[(0,[z261,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z30,z184]),(0,[z31,z1,z2,z3,z5,z186,z6]),(0,[z1,z2,z3,z605,z4,z5,z6])],[(1,[z1,z2,z3,z4,z5,z23]),(0,[z31,z1,z2,z26,z3,z5,z6]),(0,[z1,z2,z429,z3,z4,z5,z6]),(0,[z1,z2,z32,z3,z205,z5,z6])],[(0,[z1,z2,z3,z4,z5,z30,z206]),(0,[z31,z1,z2,z106,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z438]),(0,[z564,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z34,z4,z5,z6])],[(0,[z88,z31,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z121,z4,z5,z6]),(0,[z167,z1,z2,z32,z3,z5,z6])],[(0,[z89,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z211,z3,z4,z5,z6]),(0,[z1,z2,z32,z3,z5,z6,z206])],[(0,[z31,z1,z2,z92,z3,z5,z6]),(0,[z201,z1,z199,z3,z4,z5,z6])],[(0,[z1,z2,z3,z36,z34,z5,z6]),(0,[z1,z2,z680,z3,z4,z5,z6])],[(0,[z101,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z105,z4,z5,z109,z6]),(0,[z1,z2,z3,z189,z27,z5,z6]),(0,[z1,z37,z2,z36,z4,z5,z6]),(0,[z1,z347,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z649,z6])],[(0,[z1,z2,z3,z27,z174,z5,z6]),(1,[z1,z2,z454,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z632,z6])]],
   [[(0,[z88,z1,z2,z3,z28,z5,z6]),(0,[z1,z76,z2,z3,z28,z5,z6])],[(0,[z8,z1,z2,z3,z4,z5,z69]),(0,[z1,z2,z3,z229,z4,z5,z6]),(0,[z1,z2,z3,z198,z4,z5,z29])],[(1,[z0,z26,z3,z4,z5,z6]),(0,[z1,z2,z3,z3,z4,z5,z6])],[(0,[z1,z2,z3,z47,z4,z5,z6]),(0,[z1,z2,z3,z194,z27,z5,z6]),(0,[z39,z1,z2,z3,z4,z5,z29]),(0,[z170,z1,z2,z3,z4,z5,z30]),(1,[z1,z2,z3,z34,z5,z30]),(0,[z1,z2,z3,z4,z5,z392,z6]),(0,[z508,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z242]),(0,[z1,z2,z3,z208,z4,z5,z30])],[(0,[z111,z1,z2,z3,z105,z5,z6]),(0,[z1,z2,z3,z4,z203,z5,z30]),(1,[z1,z2,z3,z415,z5,z6])],[(0,[z1,z2,z3,z207,z4,z5,z30]),(0,[z1,z2,z3,z4,z5,z6,z360])],[(0,[z319,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z353,z32,z3,z5,z6])],[(0,[z1,z9,z2,z3,z27,z5,z6]),(0,[z1,z2,z92,z3,z28,z5,z6]),(0,[z1,z2,z3,z27,z5,z6,z184]),(0,[z1,z2,z3,z576,z4,z5,z6])],[(0,[z1,z212,z2,z3,z4,z5,z6]),(0,[z1,z2,z357,z3,z4,z5,z6]),(0,[z181,z1,z2,z3,z4,z5,z6])],[(0,[z170,z1,z2,z36,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z374,z6])],[(0,[z1,z2,z32,z3,z4,z5,z30])],[(0,[z151,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z28,z4,z5,z6]),(1,[z1,z2,z3,z705,z5,z6])],[(0,[z1,z2,z3,z4,z218,z5,z6]),(0,[z224,z1,z2,z3,z4,z5,z6]),(0,[z31,z1,z2,z3,z182,z5,z6])],[(0,[z165,z1,z2,z3,z4,z5,z29]),(0,[z1,z173,z2,z32,z3,z5,z6]),(1,[z1,z2,z3,z5,z6,z599])],[]],
   [[(0,[z1,z2,z3,z4,z21,z5,z6]),(0,[z88,z1,z90,z3,z4,z5,z6]),(0,[z1,z2,z3,z172,z4,z5,z6]),(0,[z1,z177,z2,z3,z5,z6,z33])],[(0,[z84,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z251,z5,z6]),(0,[z1,z2,z149,z3,z4,z5,z29]),(0,[z1,z2,z3,z4,z5,z6,z504]),(0,[z1,z2,z3,z506,z4,z5,z6]),(0,[z183,z1,z2,z3,z576,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z654]),(0,[z1,z2,z3,z4,z5,z6,z33])],[(0,[z1,z2,z3,z647,z4,z5,z6]),(0,[z1,z2,z3,z34,z209,z5,z6])],[],[(0,[z1,z2,z3,z237,z4,z5,z6]),(0,[z1,z2,z3,z4,z182,z168,z6]),(0,[z1,z2,z3,z198,z705,z5,z6])],[(0,[z18,z1,z2,z3,z4,z5,z6]),(0,[z56,z1,z2,z3,z4,z5,z6]),(0,[z31,z1,z2,z3,z5,z166,z6]),(0,[z1,z2,z3,z450,z4,z5,z6]),(1,[z1,z2,z3,z455,z5,z6]),(0,[z1,z2,z3,z509,z4,z5,z6]),(0,[z1,z2,z3,z4,z535,z5,z6])],[(0,[z1,z2,z3,z4,z5,z87,z6]),(0,[z1,z2,z106,z3,z27,z5,z6]),(0,[z201,z1,z2,z3,z27,z5,z6]),(0,[z181,z167,z1,z2,z3,z4,z6]),(0,[z31,z1,z2,z3,z5,z6,z206]),(0,[z1,z2,z3,z536,z4,z5,z6]),(0,[z1,z2,z3,z4,z109,z6,z196]),(0,[z183,z1,z574,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z286]),(0,[z1,z2,z3,z198,z4,z5,z6])],[(0,[z1,z2,z13,z3,z4,z5,z6]),(0,[z1,z1,z2,z3,z27,z5,z6]),(0,[z1,z37,z2,z3,z4,z5,z29])],[(0,[z39,z1,z2,z3,z4,z5,z6])],[(0,[z8,z1,z9,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z144,z6]),(0,[z1,z2,z3,z4,z279,z5,z6]),(0,[z1,z2,z3,z4,z5,z38,z30])],[(0,[z1,z2,z3,z4,z5,z166,z30])],[(0,[z1,z2,z110,z92,z4,z5,z6]),(0,[z1,z2,z141,z32,z3,z5,z6]),(0,[z1,z2,z3,z625,z4,z5,z6]),(1,[z2,z3,z699,z4,z5,z6])],[(0,[z152,z1,z2,z3,z5,z6,z33]),(0,[z1,z2,z366,z3,z4,z5,z6]),(0,[z1,z2,z185,z4,z5,z186,z6])],[(0,[z0,z1,z2,z32,z3,z5,z6]),(0,[z1,z2,z3,z326,z4,z5,z6]),(0,[z371,z1,z2,z3,z4,z5,z6]),(0,[z1,z615,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z137,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z6,z192]),(0,[z489,z31,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z518,z6]),(0,[z1,z2,z110,z3,z5,z6,z33])],[(0,[z1,z197,z2,z3,z4,z5,z29]),(0,[z1,z2,z3,z5,z6,z33,z504])],[(0,[z221,z1,z2,z3,z5,z6,z33])],[(0,[z7,z1,z2,z3,z4,z5,z29]),(0,[z1,z2,z3,z600,z5,z186,z6]),(0,[z1,z2,z3,z34,z34,z5,z6])],[(0,[z1,z9,z2,z3,z28,z5,z6]),(0,[z170,z1,z2,z3,z4,z5,z29]),(0,[z1,z2,z32,z3,z507,z5,z6])],[(0,[z89,z1,z2,z3,z34,z5,z6]),(0,[z35,z1,z2,z3,z27,z5,z6]),(0,[z1,z341,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z346]),(0,[z1,z2,z32,z3,z5,z6,z196])],[(0,[z1,z2,z26,z3,z27,z5,z6]),(0,[z31,z1,z2,z3,z4,z5,z30]),(0,[z1,z2,z3,z200,z5,z6,z33])],[(1,[z115,z1,z2,z3,z4,z6]),(0,[z1,z2,z149,z3,z4,z5,z6]),(0,[z1,z2,z402,z3,z4,z5,z6]),(0,[z1,z2,z110,z3,z4,z182,z6])],[(0,[z1,z2,z3,z168,z5,z6,z33]),(0,[z1,z2,z3,z4,z5,z334,z6]),(0,[z183,z571,z2,z3,z4,z5,z6])],[(0,[z1,z2,z268,z3,z4,z5,z6]),(0,[z1,z199,z2,z3,z200,z5,z6]),(0,[z1,z2,z3,z4,z38,z6,z206])],[(0,[z355,z1,z2,z3,z4,z5,z6])],[(0,[z88,z1,z2,z92,z4,z5,z6]),(0,[z1,z2,z3,z28,z5,z6,z29]),(0,[z423,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z41,z4,z5,z6]),(0,[z1,z2,z3,z4,z132,z5,z6])],[(0,[z31,z8,z1,z2,z3,z5,z6]),(0,[z167,z1,z2,z3,z27,z5,z6])],[(0,[z1,z44,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z55,z6]),(0,[z1,z2,z3,z4,z239,z5,z6]),(0,[z1,z307,z2,z3,z4,z5,z6]),(0,[z1,z37,z2,z3,z4,z5,z6])],[(0,[z88,z1,z2,z3,z4,z5,z104]),(0,[z88,z1,z2,z3,z5,z6,z33]),(0,[z491,z1,z2,z3,z4,z5,z6]),(0,[z515,z1,z2,z32,z3,z5,z6]),(0,[z1,z2,z672,z3,z4,z5,z6])]],
   [[],[(0,[z39,z1,z26,z3,z4,z5,z6]),(0,[z35,z89,z2,z3,z4,z5,z6]),(0,[z167,z1,z2,z110,z3,z4,z6]),(0,[z339,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z106,z3,z28,z5,z6]),(0,[z201,z1,z2,z3,z28,z5,z6]),(0,[z1,z2,z3,z4,z259,z5,z6]),(0,[z588,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z593,z6])],[(0,[z175,z1,z2,z3,z4,z457,z6])],[(0,[z219,z1,z2,z3,z4,z5,z6]),(0,[z1,z1,z2,z3,z28,z5,z6]),(0,[z1,z2,z3,z4,z5,z248,z6]),(0,[z1,z2,z3,z4,z182,z5,z29])],[(0,[z1,z2,z3,z385,z4,z5,z6]),(0,[z1,z2,z3,z4,z594,z5,z6]),(0,[z1,z2,z3,z4,z666,z5,z6])],[(0,[z1,z138,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z28,z5,z38,z6]),(0,[z165,z1,z2,z237,z4,z5,z6]),(0,[z1,z37,z106,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z45,z5,z6]),(0,[z1,z2,z92,z3,z5,z6,z33]),(0,[z151,z1,z2,z3,z34,z5,z6]),(0,[z31,z1,z2,z3,z5,z30,z6]),(0,[z641,z1,z2,z3,z4,z5,z6]),(0,[z1,z197,z2,z3,z4,z5,z6])],[(1,[z2,z3,z28,z27,z5,z6]),(0,[z1,z2,z3,z4,z521,z5,z6])],[(1,[z1,z2,z3,z416,z5,z6]),(0,[z1,z2,z32,z3,z5,z178,z6])],[(0,[z1,z2,z3,z234,z28,z5,z6]),(0,[z1,z2,z3,z34,z168,z5,z6]),(0,[z35,z31,z1,z2,z3,z5,z6]),(0,[z170,z1,z2,z3,z4,z5,z6]),(0,[z1,z177,z2,z3,z4,z5,z176]),(1,[z1,z2,z3,z34,z5,z6])],[(0,[z1,z2,z3,z27,z5,z6,z33]),(0,[z1,z2,z3,z463,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z565]),(0,[z1,z2,z3,z208,z4,z5,z6])],[(0,[z1,z2,z3,z34,z200,z5,z6])],[(0,[z1,z2,z3,z4,z5,z30,z30])],[(0,[z1,z2,z513,z3,z4,z5,z6])],[(0,[z135,z1,z2,z3,z4,z5,z6]),(0,[z175,z1,z2,z3,z4,z5,z30]),(0,[z1,z3,z202,z4,z200,z5,z6]),(1,[z1,z173,z3,z4,z38,z6]),(1,[z1,z2,z3,z4,z457,z6]),(0,[z163,z1,z2,z3,z34,z5,z6])]],
   [[(0,[z1,z2,z3,z114,z4,z5,z6]),(0,[z1,z2,z258,z3,z4,z5,z6]),(0,[z331,z1,z2,z3,z4,z5,z6]),(0,[z31,z1,z2,z3,z5,z6,z196]),(1,[z1,z2,z3,z546,z5,z6])],[(0,[z35,z1,z2,z3,z28,z5,z6]),(0,[z1,z2,z3,z254,z4,z5,z6]),(1,[z1,z2,z3,z4,z342,z6]),(0,[z1,z2,z32,z3,z514,z5,z6]),(0,[z1,z197,z2,z3,z198,z4,z5])],[(0,[z1,z2,z26,z3,z28,z5,z6]),(0,[z1,z173,z2,z3,z27,z5,z6]),(0,[z1,z2,z3,z198,z34,z5,z6])],[(0,[z165,z1,z235,z3,z4,z5,z6]),(0,[z345,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z23]),(0,[z2,z3,z4,z5,z30,z6,z29]),(1,[z1,z2,z3,z5,z6,z516]),(0,[z1,z2,z32,z110,z3,z5,z6])],[],[(0,[z1,z37,z26,z3,z4,z5,z6]),(0,[z62,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z295,z5,z6]),(0,[z1,z2,z3,z231,z4,z5,z30]),(0,[z1,z2,z3,z198,z706,z5,z6])],[(0,[z1,z199,z2,z32,z3,z5,z6]),(0,[z1,z590,z2,z3,z4,z5,z6])],[(0,[z167,z1,z2,z3,z4,z166,z6]),(0,[z1,z2,z3,z4,z5,z424,z6]),(0,[z1,z177,z3,z4,z5,z178,z6])],[(0,[z167,z1,z2,z3,z28,z5,z6]),(0,[z1,z2,z3,z603,z4,z5,z6])],[(0,[z0,z1,z9,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z182,z5,z6])],[(0,[z1,z154,z2,z3,z4,z5,z6])],[(0,[z0,z1,z2,z13,z4,z5,z6])],[],[(0,[z1,z2,z3,z4,z5,z6,z396]),(0,[z1,z2,z3,z657,z5,z6,z33])],[(1,[z1,z2,z3,z117,z4,z6])]],
   [[(0,[z1,z2,z3,z105,z27,z5,z6]),(0,[z1,z2,z141,z3,z27,z5,z6]),(0,[z1,z2,z3,z28,z200,z5,z6]),(0,[z1,z2,z3,z203,z5,z6,z33]),(0,[z1,z2,z3,z645,z4,z5,z6])],[(0,[z1,z2,z3,z4,z100,z5,z6]),(0,[z1,z2,z156,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z303]),(0,[z1,z2,z3,z4,z5,z348,z6])],[(0,[z0,z1,z2,z3,z27,z5,z6]),(0,[z215,z1,z2,z3,z4,z5,z6])],[(0,[z1,z9,z2,z3,z5,z6,z33]),(0,[z1,z2,z3,z4,z376,z5,z6]),(0,[z1,z2,z3,z4,z38,z6,z196]),(0,[z1,z2,z3,z4,z5,z6,z206]),(0,[z1,z2,z3,z621,z4,z5,z6])],[(0,[z88,z1,z2,z3,z4,z98,z6]),(0,[z1,z2,z3,z4,z5,z29,z252]),(0,[z31,z1,z2,z3,z5,z178,z6])],[(0,[z1,z2,z454,z3,z4,z5,z6]),(0,[z1,z2,z32,z3,z198,z5,z6])],[],[(0,[z1,z2,z3,z17,z4,z5,z6]),(0,[z88,z1,z2,z3,z27,z5,z6]),(0,[z165,z1,z197,z2,z3,z4,z6]),(0,[z1,z2,z32,z3,z203,z5,z6])],[(0,[z1,z2,z3,z409,z4,z5,z6])],[(0,[z1,z482,z2,z3,z4,z5,z6]),(0,[z1,z2,z533,z3,z4,z5,z6])],[(0,[z151,z1,z2,z3,z4,z5,z162])],[(0,[z315,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z340,z4,z5,z6])],[(0,[z1,z2,z3,z57,z4,z5,z6]),(0,[z89,z1,z2,z32,z3,z5,z6]),(1,[z2,z3,z4,z168,z5,z29]),(0,[z1,z2,z3,z4,z5,z6,z580])],[(0,[z1,z2,z106,z92,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z162]),(0,[z1,z2,z3,z27,z5,z186,z6])],[(0,[z1,z173,z2,z3,z28,z5,z6]),(0,[z1,z2,z3,z260,z4,z5,z6])],[(0,[z364,z1,z2,z3,z4,z5,z6]),(0,[z31,z1,z2,z110,z3,z5,z6]),(1,[z1,z2,z3,z600,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z614])]],
   [[],[(0,[z8,z1,z2,z32,z3,z5,z6]),(0,[z1,z2,z3,z27,z45,z5,z6]),(0,[z243,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z32,z3,z5,z6,z29]),(0,[z1,z300,z2,z3,z4,z5,z30]),(0,[z1,z2,z106,z3,z5,z6,z33]),(0,[z201,z1,z2,z3,z5,z6,z33])],[(0,[z1,z2,z335,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z368,z6]),(0,[z1,z2,z3,z4,z5,z6,z408]),(0,[z1,z2,z110,z3,z4,z38,z6]),(0,[z1,z197,z2,z3,z34,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z665])],[(0,[z1,z2,z3,z4,z5,z6,z481]),(0,[z1,z510,z2,z3,z4,z5,z6])],[(0,[z468,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z609,z4,z5,z6]),(0,[z1,z653,z2,z3,z5,z6,z33]),(0,[z655,z1,z2,z3,z4,z5,z6])],[(1,[z1,z2,z3,z260,z5,z6]),(0,[z170,z1,z2,z3,z34,z5,z6]),(0,[z508,z1,z2,z32,z3,z5,z6])],[(0,[z1,z2,z3,z4,z61,z5,z6]),(1,[z8,z2,z3,z4,z5,z29]),(0,[z1,z2,z226,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z362,z6]),(0,[z175,z1,z2,z454,z4,z5,z6]),(0,[z1,z2,z3,z669,z4,z5,z6])],[(0,[z0,z31,z1,z2,z3,z5,z6]),(1,[z1,z2,z3,z426,z5,z6]),(0,[z493,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z310,z5,z6]),(0,[z1,z2,z3,z200,z5,z6,z206]),(0,[z1,z2,z3,z207,z34,z5,z6])],[(0,[z151,z1,z2,z3,z4,z5,z29]),(0,[z1,z2,z3,z28,z4,z5,z29]),(0,[z1,z2,z3,z4,z5,z30,z303])],[(0,[z1,z26,z3,z36,z4,z5,z6]),(0,[z1,z2,z3,z4,z474,z5,z6]),(0,[z1,z2,z3,z589,z4,z5,z6])],[(1,[z1,z2,z3,z94,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z404]),(0,[z181,z1,z2,z32,z3,z5,z6])],[(0,[z1,z2,z3,z4,z5,z71,z6]),(0,[z1,z2,z3,z105,z28,z5,z6]),(1,[z1,z2,z3,z4,z5,z29]),(0,[z317,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z32,z3,z5,z38,z6])],[(0,[z1,z2,z3,z4,z15,z5,z6]),(0,[z1,z2,z3,z4,z67,z5,z6]),(0,[z1,z2,z32,z3,z5,z166,z6]),(0,[z1,z2,z3,z5,z6,z29,z33]),(0,[z1,z2,z32,z3,z34,z5,z6]),(0,[z1,z2,z3,z34,z195,z5,z6])],[(0,[z0,z1,z2,z3,z28,z5,z6]),(0,[z1,z2,z3,z34,z659,z5,z6]),(0,[z1,z2,z691,z3,z4,z5,z6]),(0,[z1,z2,z693,z3,z4,z5,z6])],[(0,[z2,z3,z105,z4,z5,z6,z29]),(0,[z152,z1,z2,z3,z4,z5,z30]),(0,[z1,z2,z3,z530,z4,z5,z6])]],
   [[(1,[z111,z1,z2,z3,z5,z6]),(0,[z35,z1,z2,z3,z5,z6,z33]),(0,[z31,z1,z2,z3,z198,z5,z6]),(0,[z1,z2,z32,z3,z509,z5,z6]),(0,[z1,z626,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z6,z656,z33])],[(0,[z1,z2,z26,z3,z5,z6,z33]),(0,[z1,z2,z3,z4,z5,z65,z6]),(0,[z70,z1,z2,z3,z4,z5,z6]),(0,[z89,z1,z2,z3,z128,z5,z6]),(0,[z1,z2,z3,z195,z5,z6,z681])],[(0,[z1,z2,z3,z4,z5,z6,z53]),(0,[z82,z1,z2,z3,z4,z5,z6]),(0,[z175,z1,z177,z3,z4,z5,z6]),(0,[z31,z1,z2,z3,z203,z5,z6]),(0,[z1,z2,z185,z3,z4,z5,z186]),(0,[z1,z2,z3,z5,z6,z654,z33])],[(0,[z1,z2,z3,z210,z27,z5,z6]),(0,[z167,z1,z2,z3,z4,z6,z196])],[(0,[z1,z2,z3,z73,z4,z5,z6]),(0,[z97,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z92,z4,z5,z109,z6]),(0,[z1,z2,z3,z27,z182,z5,z6]),(0,[z1,z2,z3,z553,z4,z5,z6])],[(0,[z1,z2,z3,z117,z4,z5,z6]),(0,[z1,z2,z3,z4,z316,z5,z6]),(1,[z31,z1,z2,z32,z5,z6])],[(0,[z88,z1,z2,z3,z4,z5,z102]),(0,[z125,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z205,z6,z206])],[(0,[z1,z2,z153,z3,z4,z5,z6]),(0,[z169,z1,z2,z3,z280,z5,z6]),(0,[z31,z1,z2,z3,z209,z5,z6]),(0,[z1,z2,z32,z3,z5,z6,z516])],[(0,[z31,z1,z9,z2,z3,z5,z6]),(0,[z167,z1,z2,z3,z5,z6,z33]),(0,[z31,z1,z486,z2,z3,z5,z6]),(0,[z624,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z631,z4,z5,z6])],[(1,[z2,z26,z3,z4,z5,z29]),(0,[z1,z2,z36,z4,z5,z6,z184]),(0,[z93,z31,z1,z2,z3,z5,z6]),(0,[z651,z1,z2,z3,z4,z5,z6])],[(1,[z1,z2,z3,z4,z21,z6]),(0,[z1,z2,z3,z4,z5,z178,z29]),(0,[z39,z1,z2,z32,z3,z5,z6]),(0,[z1,z2,z3,z4,z657,z5,z6])],[(0,[z1,z2,z3,z27,z5,z166,z6]),(0,[z31,z1,z2,z3,z5,z6,z29]),(0,[z1,z2,z3,z5,z6,z29,z192]),(0,[z175,z1,z2,z3,z455,z5,z6])],[(0,[z1,z2,z3,z128,z4,z5,z6]),(0,[z1,z2,z3,z27,z5,z6,z206]),(0,[z1,z2,z3,z4,z5,z6,z196])],[(0,[z1,z2,z3,z4,z5,z6,z372]),(0,[z1,z2,z3,z34,z5,z109,z6]),(1,[z1,z2,z3,z682,z5,z6])],[]],
   [[(0,[z1,z2,z275,z3,z4,z5,z6]),(0,[z1,z2,z3,z413,z4,z5,z6]),(1,[z1,z2,z3,z5,z6,z479]),(0,[z2,z3,z198,z699,z4,z5,z6])],[(0,[z1,z2,z3,z187,z27,z5,z6]),(0,[z1,z2,z3,z207,z200,z5,z6]),(0,[z201,z1,z2,z3,z208,z5,z6]),(0,[z1,z2,z3,z658,z5,z6,z33]),(0,[z1,z2,z3,z4,z195,z6,z196])],[(1,[z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z136,z6]),(0,[z1,z2,z185,z3,z27,z5,z6])],[(0,[z12,z1,z2,z3,z4,z5,z6]),(1,[z1,z306,z2,z3,z4,z30]),(1,[z452,z2,z3,z4,z5,z6]),(0,[z606,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z409,z34,z5,z6])],[(0,[z107,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z278,z3,z4,z5,z6]),(0,[z1,z2,z3,z209,z4,z5,z29]),(1,[z1,z2,z3,z5,z29,z33]),(0,[z1,z2,z3,z4,z5,z6,z568]),(1,[z1,z2,z3,z659,z5,z6])],[(0,[z165,z1,z2,z32,z3,z5,z6]),(0,[z1,z2,z32,z3,z200,z5,z6])],[(0,[z163,z1,z2,z3,z4,z5,z6]),(0,[z1,z199,z2,z3,z202,z5,z6]),(0,[z31,z1,z2,z3,z5,z38,z6]),(0,[z1,z2,z3,z4,z174,z6,z206]),(0,[z452,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z85]),(0,[z1,z2,z3,z430,z4,z5,z6]),(0,[z31,z1,z2,z3,z34,z5,z6])],[(0,[z40,z1,z2,z3,z4,z5,z6])],[(0,[z78,z1,z2,z3,z4,z5,z6])],[(1,[z1,z2,z3,z233,z5,z29]),(0,[z1,z2,z444,z3,z4,z5,z6]),(0,[z511,z1,z2,z3,z4,z5,z6])],[(0,[z388,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z673])],[(0,[z1,z2,z105,z36,z4,z5,z6]),(0,[z217,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z230,z4,z5,z6]),(0,[z1,z2,z3,z312,z4,z5,z6]),(0,[z1,z173,z2,z3,z5,z6,z33]),(0,[z1,z2,z3,z671,z4,z5,z6])],[(0,[z169,z1,z2,z32,z3,z5,z6])],[(0,[z1,z2,z3,z210,z28,z5,z6]),(0,[z1,z2,z32,z3,z5,z30,z6])]],
   [[(1,[z1,z236,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z186,z29]),(0,[z1,z37,z2,z32,z3,z5,z6]),(0,[z1,z2,z3,z4,z415,z5,z6])],[(0,[z1,z2,z3,z79,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z220]),(0,[z395,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z178,z6])],[(0,[z1,z2,z3,z155,z4,z5,z6]),(0,[z1,z2,z3,z28,z5,z109,z6]),(0,[z1,z2,z3,z249,z4,z5,z6]),(0,[z397,z1,z2,z3,z4,z5,z6]),(0,[z493,z1,z2,z3,z34,z5,z6])],[(0,[z1,z2,z414,z3,z4,z5,z6]),(0,[z31,z1,z2,z32,z4,z5,z6])],[(1,[z1,z2,z3,z5,z29,z192]),(0,[z1,z2,z3,z329,z4,z5,z6]),(0,[z1,z37,z2,z106,z4,z5,z6]),(0,[z1,z2,z363,z3,z4,z5,z6]),(0,[z1,z197,z2,z3,z4,z195,z6])],[(0,[z8,z1,z2,z3,z27,z5,z6]),(0,[z1,z2,z3,z4,z5,z265,z6]),(0,[z1,z2,z3,z4,z168,z38,z6]),(0,[z1,z2,z3,z4,z5,z30,z196]),(0,[z1,z2,z3,z502,z4,z5,z6]),(0,[z1,z2,z3,z205,z4,z6,z206])],[(0,[z1,z2,z3,z4,z5,z30,z178])],[(0,[z8,z1,z2,z3,z63,z5,z6]),(1,[z1,z2,z3,z34,z5,z29]),(0,[z1,z2,z3,z4,z705,z5,z6])],[(1,[z1,z91,z3,z4,z5,z6]),(0,[z1,z2,z3,z191,z4,z5,z6]),(0,[z1,z2,z3,z28,z225,z5,z6]),(0,[z1,z2,z3,z208,z4,z5,z29]),(0,[z175,z1,z2,z3,z4,z5,z178]),(0,[z183,z1,z2,z32,z3,z5,z6]),(0,[z613,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z203,z5,z29]),(0,[z1,z2,z3,z204,z4,z5,z30]),(0,[z1,z197,z2,z32,z3,z5,z6]),(0,[z1,z2,z3,z4,z514,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z599])],[(0,[z1,z2,z3,z207,z4,z5,z29]),(0,[z1,z2,z3,z34,z202,z5,z6]),(0,[z1,z2,z3,z5,z6,z176,z33]),(0,[z1,z2,z3,z4,z5,z6,z686])],[(0,[z1,z2,z43,z3,z4,z5,z6]),(0,[z1,z2,z3,z105,z5,z6,z33]),(0,[z1,z2,z3,z4,z38,z166,z6]),(0,[z7,z1,z2,z32,z3,z5,z6]),(0,[z1,z2,z3,z209,z4,z5,z6])],[(1,[z1,z2,z3,z17,z5,z6]),(0,[z1,z2,z302,z3,z4,z5,z30])],[(0,[z0,z1,z2,z3,z5,z6,z33])],[(0,[z22,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z27,z5,z30,z6]),(0,[z1,z2,z185,z3,z28,z5,z6])],[(0,[z1,z2,z32,z3,z4,z5,z29]),(0,[z201,z1,z2,z3,z205,z5,z6]),(0,[z183,z1,z573,z3,z4,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bk5 : List (List (List (ℕ × List W))) :=
  [[[(0,[z1,z2,z3,z762,z5,z6]),(0,[z1,z2,z3,z4,z764,z6]),(0,[z1,z90,z3,z28,z5,z6]),(0,[z2,z3,z105,z28,z5,z29]),(0,[z2,z3,z699,z4,z5,z6]),(0,[z1219,z2,z3,z4,z5,z6])],[],[(0,[z1,z2,z32,z214,z5,z6]),(0,[z1,z2,z3,z1125,z5,z6])],[(0,[z1,z2,z3,z28,z578,z6]),(0,[z1,z2,z3,z4,z1236,z6])],[(0,[z1,z968,z2,z3,z4,z6])],[(0,[z1,z2,z3,z4,z735,z6]),(0,[z1,z2,z3,z1113,z5,z6]),(0,[z165,z2,z3,z166,z6,z33]),(0,[z181,z1,z2,z32,z109,z6])],[(0,[z8,z2,z3,z27,z5,z29]),(0,[z1,z2,z3,z989,z5,z6]),(0,[z1,z2,z3,z5,z6,z995]),(0,[z476,z2,z3,z4,z5,z30]),(0,[z1,z2,z3,z1239,z5,z6])],[(0,[z1,z36,z4,z5,z6,z318]),(0,[z1,z2,z454,z5,z6,z33])],[(0,[z1,z2,z822,z4,z5,z6])],[(0,[z1,z2,z724,z4,z5,z6]),(0,[z1,z2,z3,z304,z5,z164]),(0,[z1,z2,z3,z1017,z5,z6]),(0,[z1,z2,z3,z5,z220,z33]),(0,[z31,z1,z2,z3,z5,z242]),(0,[z1,z2,z3,z4,z5,z1317])],[(0,[z1,z2,z1120,z3,z5,z6])],[(0,[z68,z2,z3,z4,z5,z29]),(0,[z1,z2,z858,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z893]),(0,[z1,z2,z3,z896,z5,z6]),(0,[z170,z1,z36,z4,z5,z6]),(0,[z1,z2,z3,z426,z5,z6])],[(0,[z1,z2,z3,z96,z5,z102]),(0,[z1,z2,z3,z27,z5,z29]),(0,[z1,z2,z3,z205,z29,z206]),(0,[z1,z2,z517,z3,z5,z29])],[(0,[z1,z2,z3,z708,z5,z6]),(0,[z1,z235,z3,z4,z5,z242]),(0,[z1,z2,z3,z1130,z5,z6])],[(0,[z1,z2,z3,z5,z30,z937]),(0,[z1,z2,z3,z34,z457,z6])],[(0,[z1,z2,z3,z843,z5,z6])]],
   [[(0,[z1,z2,z3,z5,z6,z1070])],[(0,[z1,z306,z2,z3,z4,z6]),(0,[z1,z2,z3,z260,z5,z264]),(0,[z2,z3,z349,z4,z5,z29]),(0,[z459,z2,z3,z4,z5,z29]),(0,[z1,z2,z517,z5,z6,z656]),(0,[z1,z2,z3,z1674,z4,z196]),(0,[z1684,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z198,z1674,z4])],[(0,[z8,z2,z3,z28,z5,z29]),(0,[z1,z2,z3,z578,z6,z33]),(0,[z1,z2,z3,z682,z5,z6])],[(0,[z1,z2,z3,z4,z763,z6]),(0,[z1,z2,z3,z193,z5,z30]),(0,[z1,z2,z3,z260,z5,z29]),(0,[z1,z1683,z2,z3,z5,z6])],[(0,[z1,z90,z3,z4,z98,z6]),(0,[z1092,z1,z2,z237,z5,z6]),(0,[z387,z2,z3,z4,z5,z29]),(0,[z1,z2,z3,z1296,z5,z6]),(0,[z1650,z2,z3,z4,z5,z6])],[(0,[z31,z1,z2,z3,z5,z104]),(0,[z31,z1,z2,z3,z577,z6])],[(0,[z1,z2,z3,z34,z5,z136]),(0,[z1,z2,z3,z425,z5,z30]),(0,[z687,z1,z2,z4,z109,z6])],[(0,[z1,z2,z3,z766,z5,z25]),(0,[z1,z2,z3,z4,z977,z6]),(0,[z1,z2,z3,z5,z6,z1030]),(0,[z1334,z2,z3,z4,z5,z6])],[(0,[z2,z3,z603,z28,z5,z6])],[(0,[z0,z26,z13,z4,z5,z6]),(0,[z26,z3,z4,z5,z284,z29]),(0,[z1,z1584,z3,z4,z5,z6])],[(0,[z31,z89,z2,z92,z5,z6])],[(0,[z1,z2,z3,z4,z1305,z6]),(0,[z1,z2,z3,z1646,z5,z6])],[(0,[z1,z2,z3,z4,z899,z6]),(0,[z1,z2,z3,z117,z28,z6]),(0,[z1,z2,z3,z34,z5,z162]),(0,[z1,z3,z1240,z4,z5,z6])],[(0,[z1,z839,z2,z3,z4,z71]),(0,[z1,z2,z3,z4,z1178,z6]),(0,[z1,z2,z3,z545,z5,z30])],[(0,[z31,z1,z2,z453,z5,z6]),(0,[z1,z2,z3,z1456,z5,z6]),(0,[z1,z2,z3,z1598,z5,z6])],[(0,[z1,z2,z3,z4,z5,z752]),(0,[z1,z2,z453,z456,z5,z6])]],
   [[(0,[z115,z1,z2,z3,z6,z33]),(0,[z1,z2,z237,z4,z5,z242]),(0,[z1,z2,z3,z1435,z5,z6]),(0,[z572,z2,z3,z1611,z5,z6]),(0,[z1,z2,z3,z1620,z5,z6])],[],[(0,[z183,z1,z2,z4,z5,z301]),(0,[z1,z574,z3,z4,z5,z30]),(0,[z1,z2,z3,z5,z6,z1567])],[(0,[z1,z2,z3,z126,z5,z29]),(0,[z1,z2,z3,z1187,z5,z29]),(0,[z1,z2,z185,z4,z5,z286]),(0,[z1,z2,z3,z5,z6,z1322])],[(0,[z1,z2,z3,z1112,z5,z6])],[(0,[z1,z2,z3,z855,z5,z6])],[(0,[z1,z2,z3,z881,z5,z6]),(0,[z1,z2,z3,z1466,z5,z6])],[(0,[z139,z1,z2,z3,z5,z6])],[(0,[z1,z2,z3,z5,z29,z192]),(0,[z1,z2,z3,z480,z5,z30])],[(0,[z1,z2,z3,z1131,z5,z6]),(0,[z1,z2,z3,z1155,z5,z6])],[(0,[z1,z2,z3,z4,z5,z727]),(0,[z1,z2,z3,z1069,z5,z6])],[(0,[z0,z26,z32,z3,z5,z6]),(0,[z1,z90,z3,z4,z5,z6]),(0,[z2,z3,z105,z4,z5,z29]),(0,[z1491,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z1080,z5,z6]),(0,[z468,z2,z3,z4,z5,z29])],[(0,[z1,z2,z3,z4,z1319,z6]),(0,[z1,z2,z3,z34,z458,z6]),(0,[z1,z2,z3,z1646,z6,z206])],[(0,[z1,z2,z11,z17,z5,z6]),(0,[z1,z2,z3,z5,z262,z33]),(0,[z1,z483,z2,z3,z5,z30]),(0,[z1,z2,z454,z34,z5,z6]),(0,[z1,z2,z3,z4,z578,z6])],[(0,[z1,z2,z13,z4,z5,z30]),(0,[z1,z2,z3,z27,z5,z71]),(0,[z1,z2,z3,z1139,z5,z6]),(0,[z2,z3,z507,z4,z5,z29])]],
   [[(0,[z1,z2,z714,z3,z5,z6]),(0,[z1,z2,z3,z1231,z5,z6]),(0,[z1,z2,z3,z682,z195,z196])],[(0,[z1,z2,z238,z4,z5,z29])],[(0,[z1,z2,z3,z5,z6,z1151])],[(0,[z35,z235,z3,z4,z5,z6]),(0,[z169,z2,z3,z5,z29,z33]),(0,[z1,z2,z3,z5,z6,z1170]),(0,[z331,z1,z2,z32,z3,z5]),(0,[z1,z177,z3,z589,z4,z5])],[(0,[z1,z2,z3,z1007,z5,z6]),(0,[z1207,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z1675,z5,z6])],[(0,[z8,z2,z3,z63,z5,z29]),(0,[z1378,z2,z3,z4,z5,z6])],[(0,[z31,z1,z2,z3,z5,z134])],[(0,[z1,z2,z3,z5,z6,z1594])],[(0,[z1,z2,z3,z4,z709,z6]),(0,[z1,z90,z92,z4,z5,z6]),(0,[z1,z2,z3,z34,z344,z6]),(0,[z181,z1,z2,z4,z443,z6]),(0,[z31,z1,z2,z110,z182,z6])],[(0,[z1,z2,z811,z3,z5,z6]),(0,[z1,z2,z3,z1159,z5,z6])],[(0,[z1,z2,z3,z4,z799,z6]),(0,[z1,z2,z3,z4,z5,z1229]),(0,[z183,z1,z574,z4,z5,z184])],[(0,[z1,z2,z3,z5,z6,z730]),(0,[z1,z2,z3,z63,z5,z29]),(0,[z1,z2,z3,z28,z5,z71])],[(0,[z1,z2,z3,z907,z5,z104]),(0,[z1,z2,z3,z5,z29,z303]),(0,[z331,z1,z2,z3,z5,z33])],[(0,[z8,z2,z3,z4,z5,z29]),(0,[z1,z2,z3,z117,z4,z29]),(0,[z183,z1,z2,z583,z5,z184]),(0,[z1,z2,z1694,z3,z5,z6])],[(0,[z1,z2,z3,z781,z4,z5]),(0,[z1,z2,z3,z27,z342,z6])],[(0,[z183,z1,z2,z575,z5,z184])]],
   [[(0,[z1,z2,z3,z749,z5,z6]),(0,[z1,z1554,z3,z4,z5,z6])],[(0,[z1,z2,z32,z3,z5,z30]),(0,[z1,z2,z3,z4,z5,z1217])],[(0,[z1,z2,z3,z790,z5,z6]),(0,[z1,z197,z2,z3,z198,z27]),(0,[z1,z2,z3,z368,z6,z33]),(0,[z1,z2,z517,z3,z5,z516])],[(0,[z1,z2,z3,z4,z5,z29]),(0,[z115,z1,z2,z4,z109,z6]),(0,[z1,z2,z3,z5,z1399,z6])],[(0,[z115,z1,z2,z3,z28,z6]),(0,[z1,z306,z2,z3,z34,z6]),(0,[z1,z2,z3,z503,z5,z33])],[(0,[z1,z2,z3,z865,z5,z6]),(0,[z152,z2,z3,z28,z5,z29]),(0,[z1,z2,z3,z34,z5,z630])],[(0,[z1,z2,z3,z4,z5,z878]),(0,[z35,z2,z237,z4,z5,z6]),(0,[z931,z1,z3,z4,z5,z29]),(0,[z1,z2,z3,z5,z29,z479]),(0,[z1,z2,z3,z455,z457,z6])],[(0,[z1,z2,z3,z5,z6,z1034])],[(0,[z1,z2,z3,z27,z98,z6]),(0,[z88,z483,z2,z3,z5,z6]),(0,[z1,z2,z149,z4,z5,z286]),(0,[z1,z2,z3,z4,z1659,z6])],[(0,[z1,z2,z3,z4,z725,z6]),(0,[z1,z2,z3,z5,z6,z739]),(0,[z1,z2,z3,z4,z5,z746]),(0,[z1,z1547,z3,z4,z5,z6])],[(0,[z1,z2,z3,z15,z19,z6]),(0,[z1,z306,z2,z3,z27,z30]),(0,[z1,z2,z3,z28,z342,z6]),(0,[z1119,z1,z2,z3,z5,z6])],[(0,[z1,z2,z859,z4,z5,z6]),(0,[z1,z2,z3,z1024,z5,z6]),(0,[z2,z3,z507,z27,z5,z6]),(0,[z1,z2,z3,z1559,z5,z6])],[(0,[z31,z1,z2,z3,z5,z102]),(0,[z1,z2,z3,z233,z5,z232]),(0,[z1,z2,z3,z4,z5,z1652])],[(0,[z1,z2,z3,z4,z457,z29]),(0,[z175,z571,z2,z3,z4,z5])],[(0,[z1,z2,z3,z5,z23,z730]),(0,[z1,z2,z3,z187,z6,z206]),(0,[z1,z2,z3,z566,z5,z30])],[(0,[z0,z26,z3,z4,z21,z6]),(0,[z165,z2,z3,z4,z29,z252]),(0,[z1,z2,z3,z1123,z5,z6]),(0,[z1,z2,z1203,z3,z5,z6]),(0,[z175,z1,z453,z4,z5,z176])]],
   [[(0,[z2,z141,z3,z507,z5,z6]),(0,[z169,z2,z3,z4,z5,z1167]),(0,[z1,z173,z3,z4,z38,z29])],[],[],[],[(0,[z1,z2,z3,z28,z98,z6]),(0,[z452,z2,z3,z4,z5,z29]),(0,[z1,z2,z3,z1210,z5,z30]),(0,[z1,z2,z3,z576,z5,z6])],[(0,[z2,z3,z4,z51,z5,z29]),(0,[z1,z2,z3,z861,z5,z6]),(0,[z31,z1,z2,z3,z368,z6]),(0,[z1,z3,z1522,z4,z5,z6]),(0,[z571,z2,z3,z1079,z5,z6])],[(0,[z2,z26,z3,z5,z29,z192]),(0,[z1,z2,z3,z1326,z5,z6]),(0,[z1,z197,z2,z3,z198,z4])],[(0,[z1,z2,z3,z933,z5,z6]),(0,[z1,z2,z3,z1074,z5,z6]),(0,[z1,z2,z3,z340,z5,z29])],[(0,[z1,z2,z3,z1687,z5,z6])],[(0,[z1,z2,z3,z1383,z5,z6]),(0,[z1,z2,z3,z1475,z5,z6]),(0,[z31,z1,z2,z32,z5,z6]),(0,[z1,z2,z3,z5,z6,z1506])],[(0,[z1,z2,z3,z4,z5,z711]),(0,[z1,z235,z237,z4,z5,z6])],[(0,[z1,z2,z3,z5,z6,z927]),(0,[z493,z1,z2,z3,z5,z494])],[(0,[z1,z2,z3,z989,z5,z30]),(0,[z1,z323,z2,z3,z333,z5]),(0,[z1,z2,z1431,z4,z5,z6])],[(0,[z1,z2,z3,z926,z5,z6]),(0,[z1,z2,z3,z1195,z5,z6]),(0,[z1,z3,z4,z5,z6,z1458]),(0,[z1,z574,z3,z5,z6,z33])],[(0,[z1,z2,z3,z63,z5,z71]),(0,[z1,z273,z2,z3,z290,z4])],[(0,[z1,z2,z3,z27,z5,z6]),(0,[z1,z2,z141,z3,z5,z30]),(0,[z1,z2,z3,z27,z1021,z6]),(0,[z1,z2,z3,z1191,z5,z29]),(0,[z1,z2,z1535,z3,z5,z6])]],
   [[(0,[z846,z1,z2,z3,z4,z5]),(0,[z31,z2,z3,z105,z5,z29]),(0,[z1,z2,z3,z34,z5,z492]),(0,[z1,z2,z3,z1680,z5,z6])],[(0,[z170,z1,z36,z4,z5,z30]),(0,[z1,z2,z3,z426,z5,z30]),(0,[z1,z2,z858,z4,z5,z30])],[(0,[z165,z235,z3,z4,z166,z6]),(0,[z1428,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z1124,z5,z6]),(0,[z700,z197,z2,z3,z4,z6])],[(0,[z2,z3,z105,z5,z29,z33]),(0,[z1,z323,z2,z3,z5,z29]),(0,[z1545,z2,z3,z4,z5,z6])],[(0,[z115,z1,z2,z3,z4,z29]),(0,[z1,z2,z1366,z3,z5,z6]),(0,[z1370,z1,z2,z3,z5,z6])],[(0,[z1,z2,z3,z4,z5,z71]),(0,[z1,z2,z733,z4,z5,z6]),(0,[z8,z2,z3,z61,z5,z29]),(0,[z1,z2,z3,z415,z5,z29]),(0,[z1,z2,z454,z455,z5,z6])],[(0,[z31,z1,z2,z3,z5,z164]),(0,[z1,z2,z3,z5,z6,z492])],[(0,[z1,z2,z3,z94,z98,z6]),(0,[z2,z3,z233,z168,z5,z29]),(0,[z1,z2,z3,z4,z5,z1363])],[(0,[z804,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z5,z69,z33]),(0,[z1,z2,z3,z1361,z5,z6]),(0,[z31,z1,z2,z3,z5,z871]),(0,[z181,z1,z2,z109,z6,z33])],[(0,[z1,z199,z3,z200,z368,z6])],[(0,[z1,z2,z3,z28,z5,z6]),(0,[z780,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z1333]),(0,[z1,z2,z3,z1343,z5,z6])],[],[(0,[z1,z1240,z36,z4,z5,z6])],[(0,[z721,z1,z2,z3,z5,z6]),(0,[z421,z26,z3,z4,z5,z6])],[(0,[z2,z3,z376,z27,z5,z6]),(0,[z1301,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z34,z5,z494])]],
   [[(0,[z2,z3,z4,z5,z71,z29]),(0,[z170,z1,z325,z36,z5,z6]),(0,[z1,z2,z3,z1688,z5,z6])],[(0,[z1,z2,z3,z4,z5,z745]),(0,[z1,z2,z747,z4,z5,z6]),(0,[z2,z3,z633,z27,z5,z6]),(0,[z1,z2,z3,z1657,z209,z5])],[(0,[z1092,z1,z2,z3,z5,z6])],[(0,[z1,z2,z3,z17,z5,z6]),(0,[z1,z2,z3,z27,z19,z6]),(0,[z1,z2,z3,z117,z27,z6]),(0,[z1,z2,z3,z1134,z5,z6]),(0,[z1,z2,z3,z934,z5,z29]),(0,[z1,z2,z3,z1256,z5,z6]),(0,[z1,z2,z3,z34,z410,z5])],[],[(0,[z165,z2,z237,z4,z166,z6]),(0,[z2,z3,z587,z4,z5,z29]),(0,[z1,z2,z3,z4,z342,z6])],[(0,[z0,z26,z3,z15,z5,z6]),(0,[z8,z2,z3,z5,z29,z33]),(0,[z165,z531,z2,z3,z4,z6]),(0,[z2,z3,z4,z168,z38,z29]),(0,[z1,z875,z32,z3,z5,z6])],[(0,[z452,z2,z3,z4,z5,z71]),(0,[z1,z2,z3,z1078,z5,z6]),(0,[z1,z2,z3,z4,z344,z29]),(0,[z1,z2,z3,z4,z289,z252]),(0,[z31,z1,z867,z3,z5,z6])],[(0,[z1,z2,z738,z3,z5,z6]),(0,[z1,z2,z3,z1672,z5,z6])],[(0,[z1,z2,z3,z803,z5,z6]),(0,[z31,z1,z2,z3,z5,z262])],[(0,[z1,z2,z3,z1433,z5,z6])],[(0,[z1,z2,z3,z4,z136,z967]),(0,[z1,z2,z3,z5,z1565,z6])],[(0,[z1,z2,z3,z21,z6,z33]),(0,[z452,z2,z3,z28,z5,z6]),(0,[z1,z2,z237,z4,z5,z244]),(0,[z1,z2,z3,z5,z29,z33]),(0,[z1,z2,z32,z3,z370,z6])],[(0,[z1,z2,z3,z715,z5,z6]),(0,[z31,z1,z2,z3,z21,z6]),(0,[z432,z9,z3,z4,z5,z6]),(0,[z139,z1,z2,z3,z5,z30]),(0,[z1,z2,z3,z27,z195,z196]),(0,[z1,z2,z3,z1156,z5,z6])],[],[(0,[z1,z2,z3,z28,z19,z6]),(0,[z1,z2,z3,z94,z5,z6]),(0,[z1,z2,z3,z4,z98,z6]),(0,[z1,z2,z3,z4,z5,z1216]),(0,[z331,z1,z573,z3,z4,z5]),(0,[z181,z1,z2,z545,z109,z6])]],
   [[],[(0,[z1,z90,z3,z4,z5,z30]),(0,[z1,z2,z32,z3,z5,z164]),(0,[z1,z2,z3,z5,z6,z1028]),(0,[z2,z3,z168,z5,z29,z33])],[(0,[z179,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z877,z6]),(0,[z1,z2,z3,z925,z5,z6]),(0,[z31,z2,z3,z5,z30,z29]),(0,[z1,z2,z3,z4,z1188,z6]),(0,[z1,z3,z4,z1387,z38,z6])],[(0,[z1,z2,z922,z3,z5,z6]),(0,[z2,z363,z3,z28,z5,z6])],[(0,[z1,z80,z3,z4,z38,z6]),(0,[z1,z999,z3,z4,z5,z6]),(0,[z1,z171,z3,z200,z5,z6]),(0,[z1,z2,z3,z1089,z5,z6]),(0,[z1,z1108,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z578,z30]),(0,[z1,z574,z3,z34,z5,z6])],[(0,[z1,z91,z3,z4,z5,z30]),(0,[z179,z1,z2,z112,z5,z6]),(0,[z700,z2,z32,z3,z5,z6])],[(0,[z1,z2,z1248,z3,z5,z6])],[(0,[z89,z2,z32,z3,z5,z29]),(0,[z2,z3,z4,z5,z1167,z29]),(0,[z331,z1,z2,z3,z4,z5])],[(0,[z1,z2,z3,z1045,z4,z30]),(0,[z1,z2,z3,z1272,z5,z6])],[(0,[z1,z2,z3,z28,z195,z196]),(0,[z1,z2,z238,z240,z5,z6]),(0,[z1,z2,z3,z457,z6,z33]),(0,[z1692,z1,z2,z3,z5,z6])],[(0,[z1,z2,z3,z34,z5,z25]),(0,[z1207,z1,z2,z3,z5,z30])],[(0,[z1,z2,z823,z4,z5,z6]),(0,[z1,z2,z3,z1321,z5,z6])],[(0,[z1,z2,z3,z1022,z5,z6])],[],[(0,[z26,z3,z36,z4,z5,z29])],[(0,[z1,z767,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z55,z29]),(0,[z1,z2,z3,z61,z5,z71]),(0,[z2,z3,z5,z6,z29,z652]),(0,[z1,z2,z3,z304,z30,z305])]],
   [[(0,[z2,z3,z233,z5,z30,z29]),(0,[z35,z2,z3,z5,z6,z652]),(0,[z331,z1,z2,z3,z325,z5])],[(0,[z1,z2,z3,z1062,z5,z6]),(0,[z700,z2,z3,z4,z5,z244]),(0,[z1,z2,z3,z1144,z5,z6])],[(0,[z604,z2,z3,z28,z5,z6]),(0,[z1135,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z455,z5,z30])],[(0,[z1,z2,z3,z233,z5,z162]),(0,[z1,z2,z3,z4,z5,z1518])],[(0,[z0,z31,z26,z3,z5,z6]),(0,[z1,z2,z3,z4,z905,z6]),(0,[z1,z2,z3,z1033,z5,z6]),(0,[z241,z2,z3,z4,z5,z29]),(0,[z1,z2,z1213,z3,z5,z6]),(0,[z1269,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z6,z1294]),(0,[z1,z2,z3,z5,z6,z1530])],[(0,[z1,z2,z3,z5,z6,z792]),(0,[z2,z3,z4,z5,z29,z580]),(0,[z1,z2,z32,z3,z5,z1519])],[(0,[z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z1021,z6]),(0,[z1,z554,z3,z4,z38,z6])],[(0,[z1426,z1,z2,z3,z5,z6])],[(0,[z1,z2,z3,z936,z4,z29]),(0,[z1,z2,z3,z1369,z5,z6]),(0,[z31,z1,z2,z628,z5,z6]),(0,[z1525,z2,z32,z3,z5,z6])],[(0,[z1,z2,z3,z4,z991,z6]),(0,[z1,z2,z3,z4,z5,z1167]),(0,[z700,z31,z2,z3,z5,z6]),(0,[z1,z2,z3,z205,z6,z665])],[(0,[z1,z2,z3,z5,z264,z33]),(0,[z1,z306,z2,z3,z34,z30])],[(0,[z1,z2,z3,z4,z5,z737]),(0,[z115,z1,z2,z3,z27,z6]),(0,[z31,z1,z2,z664,z5,z6]),(0,[z1,z2,z3,z1634,z5,z6])],[(0,[z1,z2,z3,z768,z5,z6]),(0,[z31,z8,z2,z3,z5,z29]),(0,[z1,z235,z3,z4,z166,z6]),(0,[z1,z2,z3,z600,z5,z30]),(0,[z1,z2,z3,z5,z6,z1238]),(0,[z1,z2,z3,z1412,z5,z6])],[],[(0,[z1,z840,z2,z3,z5,z6]),(0,[z1,z197,z2,z237,z4,z6]),(0,[z1,z306,z2,z3,z198,z4])],[(0,[z0,z26,z3,z27,z5,z6]),(0,[z111,z1,z2,z3,z117,z6]),(0,[z1,z2,z3,z209,z5,z492])]],
   [[(0,[z1,z2,z3,z5,z6,z913]),(0,[z89,z2,z3,z34,z5,z29]),(0,[z31,z1,z173,z3,z38,z6])],[(0,[z1,z2,z3,z1306,z5,z6])],[(0,[z1,z2,z3,z128,z5,z134]),(0,[z2,z3,z4,z5,z29,z652]),(0,[z1,z2,z3,z1227,z5,z6])],[(0,[z1,z2,z3,z5,z6,z820]),(0,[z1,z2,z3,z27,z5,z104]),(0,[z2,z3,z4,z5,z136,z29]),(0,[z1,z2,z3,z1150,z5,z6]),(0,[z2,z3,z4,z271,z5,z29])],[(0,[z1,z2,z3,z909,z5,z6]),(0,[z1,z2,z3,z1421,z5,z6]),(0,[z1,z573,z3,z575,z5,z6])],[(0,[z179,z1,z2,z203,z5,z6]),(0,[z1,z2,z3,z231,z5,z232])],[(0,[z1,z2,z3,z785,z27,z6]),(0,[z1,z2,z3,z279,z5,z6]),(0,[z31,z1,z2,z237,z5,z6]),(0,[z1,z2,z1095,z3,z5,z6])],[(0,[z1,z2,z3,z1067,z5,z6]),(0,[z1,z2,z3,z1436,z5,z6]),(0,[z1,z573,z185,z4,z5,z6])],[(0,[z1,z2,z3,z1037,z5,z6]),(0,[z1,z2,z1104,z4,z5,z6]),(0,[z331,z1,z323,z2,z3,z5]),(0,[z1452,z1,z2,z454,z5,z6]),(0,[z1,z2,z3,z1631,z5,z6])],[(0,[z1094,z1,z2,z238,z5,z6])],[(0,[z1,z2,z3,z4,z19,z6]),(0,[z1,z778,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z978,z6]),(0,[z1,z2,z3,z576,z5,z30]),(0,[z31,z1,z2,z454,z5,z6])],[(0,[z0,z26,z3,z28,z5,z6]),(0,[z1,z2,z3,z4,z6,z967]),(0,[z1,z2,z3,z861,z5,z30])],[(0,[z2,z3,z233,z659,z5,z29])],[(0,[z1,z2,z3,z96,z98,z6]),(0,[z451,z2,z3,z4,z457,z6])],[(0,[z660,z2,z3,z28,z5,z6]),(0,[z1,z2,z3,z208,z368,z6]),(0,[z31,z1,z2,z402,z5,z6])],[(0,[z1,z2,z237,z4,z166,z6]),(0,[z1,z2,z3,z1158,z5,z6]),(0,[z31,z1,z2,z32,z5,z30]),(0,[z1,z2,z3,z5,z30,z492]),(0,[z1,z2,z3,z4,z5,z1332]),(0,[z31,z1,z2,z366,z5,z6])]],
   [[(0,[z676,z2,z3,z4,z5,z30]),(0,[z1,z2,z3,z1485,z5,z6])],[(0,[z175,z452,z3,z4,z5,z176])],[(0,[z1,z2,z3,z5,z244,z33]),(0,[z169,z2,z3,z34,z5,z29])],[(0,[z0,z26,z3,z17,z5,z6])],[(0,[z1,z2,z3,z833,z5,z6]),(0,[z1,z2,z3,z5,z6,z1097]),(0,[z1,z2,z3,z4,z195,z196])],[(0,[z1,z2,z3,z1077,z5,z6]),(0,[z1,z2,z3,z4,z5,z1246]),(0,[z1,z2,z3,z1538,z5,z6])],[(0,[z2,z335,z3,z4,z5,z29])],[(0,[z1,z2,z1166,z3,z5,z6])],[(0,[z152,z2,z3,z507,z5,z6]),(0,[z1,z2,z1099,z3,z5,z6])],[(0,[z1,z2,z32,z3,z100,z6]),(0,[z364,z2,z3,z4,z5,z29])],[(0,[z1,z2,z3,z5,z102,z33])],[(0,[z179,z1,z2,z105,z5,z6]),(0,[z2,z3,z4,z168,z5,z262]),(0,[z2,z3,z4,z30,z29,z305])],[(0,[z1,z2,z3,z1071,z5,z6]),(0,[z1,z2,z238,z4,z5,z242]),(0,[z181,z1,z2,z34,z109,z6])],[(0,[z810,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z1341,z6]),(0,[z31,z452,z2,z3,z5,z6])],[(0,[z1,z2,z3,z545,z5,z29]),(0,[z1259,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z61,z5,z6]),(0,[z1,z2,z32,z3,z6,z305])]],
   [[(0,[z1,z91,z3,z5,z6,z33])],[(0,[z165,z2,z3,z34,z5,z29])],[],[(0,[z1,z2,z722,z13,z5,z6]),(0,[z1,z2,z3,z785,z4,z6]),(0,[z1,z2,z3,z854,z5,z6]),(0,[z1,z574,z3,z4,z5,z29]),(0,[z1,z2,z3,z4,z5,z1257])],[(0,[z1,z2,z3,z96,z5,z6]),(0,[z31,z1,z2,z3,z5,z222]),(0,[z1,z2,z3,z403,z6,z206]),(0,[z1,z2,z3,z210,z5,z516]),(0,[z1,z2,z3,z34,z5,z528]),(0,[z1,z2,z3,z1599,z5,z6])],[(0,[z31,z1,z2,z608,z5,z6]),(0,[z1,z1644,z3,z34,z5,z6])],[(0,[z1,z2,z185,z28,z5,z186])],[(0,[z179,z1,z2,z92,z5,z6]),(0,[z1,z2,z4,z5,z1615,z184])],[(0,[z89,z2,z3,z4,z5,z912]),(0,[z2,z3,z4,z5,z542,z29]),(0,[z183,z1,z2,z34,z5,z184])],[(0,[z1,z2,z3,z17,z5,z30]),(0,[z1,z2,z3,z966,z5,z6]),(0,[z1,z2,z226,z114,z5,z6]),(0,[z183,z571,z2,z4,z5,z184])],[(0,[z1,z2,z32,z3,z5,z220])],[],[(0,[z1,z2,z3,z4,z5,z960]),(0,[z2,z3,z4,z5,z29,z301])],[(0,[z1,z2,z3,z731,z5,z6]),(0,[z1,z2,z3,z4,z1287,z6]),(0,[z451,z2,z454,z4,z5,z6]),(0,[z2,z3,z699,z705,z5,z6])],[(0,[z1,z2,z3,z993,z5,z6]),(0,[z1,z2,z3,z1081,z5,z6]),(0,[z31,z1,z2,z225,z5,z6]),(0,[z692,z2,z3,z4,z5,z29]),(0,[z1,z2,z3,z5,z6,z1402]),(0,[z1,z2,z3,z208,z425,z6])],[(0,[z1,z2,z3,z5,z6,z774]),(0,[z1,z2,z3,z5,z6,z979]),(0,[z1445,z2,z3,z4,z5,z6])]],
   [[(0,[z2,z3,z290,z4,z168,z29]),(0,[z1,z2,z3,z325,z5,z29])],[(0,[z1,z235,z3,z27,z5,z6]),(0,[z532,z2,z3,z4,z5,z29]),(0,[z1,z32,z3,z1522,z5,z6])],[(0,[z1,z2,z454,z4,z458,z6]),(0,[z1,z2,z3,z456,z457,z6]),(0,[z1,z2,z3,z1659,z6,z33])],[(0,[z1,z2,z3,z1420,z5,z6]),(0,[z31,z1496,z2,z3,z5,z6]),(0,[z221,z2,z3,z5,z6,z652])],[(0,[z1,z2,z3,z4,z370,z29]),(0,[z1,z2,z3,z4,z1329,z6]),(0,[z491,z1,z2,z3,z5,z492]),(0,[z1,z2,z3,z5,z6,z1587])],[(0,[z48,z2,z3,z4,z5,z29]),(0,[z1,z2,z3,z890,z5,z6]),(0,[z1,z2,z3,z950,z5,z134])],[(0,[z0,z26,z3,z4,z5,z6]),(0,[z39,z26,z3,z4,z5,z29])],[(0,[z1,z2,z3,z4,z5,z770])],[(0,[z1,z2,z3,z34,z6,z305]),(0,[z1,z2,z3,z4,z5,z1515])],[],[(0,[z1,z2,z3,z27,z5,z102]),(0,[z165,z2,z3,z4,z29,z196])],[(0,[z1,z2,z732,z4,z5,z6]),(0,[z1,z2,z3,z126,z5,z134]),(0,[z1,z2,z3,z975,z5,z6])],[(0,[z2,z123,z3,z4,z5,z29])],[(0,[z1,z2,z3,z4,z798,z6]),(0,[z1,z235,z3,z28,z5,z6]),(0,[z1,z2,z3,z4,z264,z305]),(0,[z2,z3,z551,z4,z5,z29]),(0,[z2,z3,z1607,z4,z5,z6])],[(0,[z1,z2,z32,z3,z5,z222]),(0,[z1367,z1,z2,z3,z5,z6])],[(0,[z1,z2,z3,z1181,z5,z6]),(0,[z1,z2,z3,z1662,z5,z6])]],
   [[(0,[z1,z2,z3,z1014,z5,z6]),(0,[z1,z534,z3,z4,z174,z6])],[(0,[z508,z2,z3,z27,z5,z6]),(0,[z1042,z1,z2,z3,z5,z29])],[(0,[z1,z2,z3,z15,z21,z6]),(0,[z1,z1388,z2,z3,z5,z6])],[(0,[z1,z90,z3,z34,z5,z6]),(0,[z2,z3,z105,z34,z5,z29]),(0,[z1,z2,z3,z27,z368,z6]),(0,[z1,z2,z3,z1132,z5,z30]),(0,[z31,z1,z2,z3,z342,z6])],[(0,[z1,z987,z3,z4,z5,z6]),(0,[z1,z2,z237,z27,z5,z6]),(0,[z2,z3,z643,z28,z5,z6]),(0,[z1,z2,z3,z1382,z5,z6]),(0,[z1,z2,z3,z1437,z5,z6])],[(0,[z1,z2,z3,z986,z5,z6]),(0,[z1,z2,z3,z5,z6,z1040]),(0,[z1,z2,z3,z4,z5,z1396])],[(0,[z1,z2,z3,z28,z5,z102]),(0,[z1,z2,z3,z1568,z5,z6]),(0,[z1,z2,z3,z34,z578,z6])],[(0,[z1,z2,z3,z793,z5,z6]),(0,[z1,z91,z3,z34,z5,z6]),(0,[z1,z2,z3,z1032,z5,z6]),(0,[z1,z235,z3,z4,z6,z196]),(0,[z1,z2,z3,z1315,z5,z6]),(0,[z1,z2,z32,z5,z6,z656])],[(0,[z1,z2,z3,z5,z220,z192])],[(0,[z1,z2,z453,z27,z5,z6])],[(0,[z0,z26,z3,z4,z19,z6]),(0,[z165,z2,z3,z239,z5,z29]),(0,[z1,z2,z1213,z3,z5,z30])],[(0,[z1,z2,z3,z4,z5,z1059]),(0,[z165,z253,z2,z3,z4,z6])],[(0,[z1172,z1,z2,z3,z4,z5])],[(0,[z31,z1,z2,z3,z98,z6]),(0,[z532,z2,z3,z27,z5,z6]),(0,[z247,z1,z2,z4,z109,z6]),(0,[z1161,z1,z2,z3,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1537])],[(0,[z1,z2,z3,z28,z368,z6]),(0,[z1,z2,z3,z5,z264,z1147]),(0,[z1,z2,z3,z342,z6,z33])]],
   [[(0,[z1,z2,z32,z3,z5,z69]),(0,[z1,z2,z237,z28,z5,z6]),(0,[z1,z306,z2,z32,z3,z6]),(0,[z1,z2,z3,z1277,z4,z5]),(0,[z700,z197,z2,z3,z198,z4])],[(0,[z111,z1,z2,z3,z5,z29]),(0,[z1,z2,z3,z240,z5,z30]),(0,[z1,z2,z3,z4,z1243,z6])],[(0,[z1,z2,z3,z28,z853,z6]),(0,[z541,z2,z3,z4,z5,z29]),(0,[z1,z2,z454,z456,z5,z6]),(0,[z1,z1527,z32,z3,z5,z6]),(0,[z183,z1,z2,z4,z578,z184]),(0,[z700,z2,z3,z1687,z5,z6])],[(0,[z1,z2,z3,z4,z5,z826]),(0,[z1,z2,z226,z3,z5,z29])],[(0,[z115,z2,z3,z4,z5,z29]),(0,[z1,z2,z3,z1215,z5,z6])],[(0,[z1,z2,z3,z27,z5,z164]),(0,[z1,z2,z453,z28,z5,z6]),(0,[z1,z2,z3,z1101,z5,z242]),(0,[z1,z2,z3,z4,z5,z1344])],[(0,[z31,z1,z2,z3,z5,z23]),(0,[z1,z235,z238,z4,z5,z6]),(0,[z31,z2,z3,z699,z5,z6]),(0,[z1,z2,z3,z34,z1340,z6])],[(0,[z1,z2,z3,z4,z734,z6]),(0,[z1,z2,z3,z1638,z5,z6])],[(0,[z175,z1,z3,z4,z5,z176])],[(0,[z1,z90,z3,z4,z100,z6]),(0,[z2,z3,z105,z4,z5,z102]),(0,[z1,z2,z3,z5,z6,z937]),(0,[z700,z2,z3,z27,z5,z6]),(0,[z1,z2,z3,z34,z5,z264])],[(0,[z1,z2,z3,z4,z98,z102]),(0,[z1,z2,z237,z4,z6,z196]),(0,[z1,z2,z3,z30,z305,z33]),(0,[z1,z2,z3,z5,z6,z1600]),(0,[z1,z2,z3,z657,z6,z620]),(0,[z1,z1685,z2,z3,z5,z6])],[(0,[z181,z1,z2,z4,z109,z29]),(0,[z1,z2,z3,z34,z5,z29])],[(0,[z1,z2,z3,z716,z5,z6]),(0,[z1,z2,z1002,z4,z5,z6]),(0,[z1,z2,z3,z279,z5,z30]),(0,[z31,z1,z573,z3,z5,z6]),(0,[z1,z2,z3,z1682,z5,z6])],[(0,[z1,z2,z11,z4,z21,z6]),(0,[z1,z91,z3,z4,z100,z6])],[(0,[z1,z2,z13,z4,z5,z23]),(0,[z1,z2,z3,z1148,z5,z264]),(0,[z1,z2,z3,z1261,z5,z6]),(0,[z1608,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1615])],[(0,[z2,z3,z233,z659,z5,z6]),(0,[z1,z3,z4,z1387,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z19,z30]),(0,[z72,z1,z36,z4,z5,z6]),(0,[z1,z2,z141,z3,z5,z29])],[(1,[z115,z2,z3,z4,z29]),(0,[z1,z2,z3,z28,z5,z164])],[(0,[z1,z2,z3,z5,z242,z1097]),(0,[z1,z2,z3,z4,z289,z196]),(0,[z1452,z1,z2,z3,z5,z6]),(0,[z175,z1,z3,z4,z457,z176]),(0,[z1,z2,z3,z5,z6,z1670])],[(0,[z1,z2,z664,z529,z5,z6])],[(0,[z31,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z1018,z5,z6]),(0,[z1,z2,z3,z784,z27,z6]),(0,[z1,z3,z1342,z4,z5,z6])],[(0,[z115,z1,z2,z3,z113,z6]),(0,[z1,z2,z3,z113,z117,z6]),(0,[z1,z2,z3,z1047,z5,z6]),(0,[z700,z2,z3,z28,z5,z6]),(0,[z1,z2,z3,z1176,z5,z6]),(0,[z1,z2,z3,z1158,z5,z30]),(0,[z1,z2,z3,z383,z5,z33])],[(0,[z802,z1,z2,z3,z5,z6]),(0,[z107,z1,z36,z4,z5,z6]),(0,[z1,z2,z3,z1230,z5,z6]),(0,[z1,z573,z3,z5,z6,z33])],[(0,[z1,z2,z3,z828,z5,z6]),(0,[z1,z2,z3,z27,z5,z262]),(0,[z1,z2,z3,z1035,z5,z6]),(0,[z1,z2,z32,z3,z30,z305])],[(0,[z1,z2,z3,z4,z717,z6]),(0,[z1,z235,z3,z4,z5,z6]),(0,[z1,z236,z3,z5,z6,z33]),(0,[z2,z411,z3,z4,z5,z29]),(0,[z1,z3,z1342,z200,z5,z6]),(0,[z1490,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z1667,z5,z6])],[(0,[z1,z2,z3,z756,z5,z6]),(0,[z1,z2,z3,z4,z1179,z29]),(0,[z1,z2,z302,z4,z5,z186]),(0,[z1,z2,z3,z4,z5,z1357]),(0,[z655,z1,z2,z3,z5,z6]),(0,[z571,z2,z3,z4,z5,z122])],[(0,[z1,z2,z3,z807,z5,z6]),(0,[z1,z2,z3,z902,z5,z6]),(0,[z151,z483,z2,z3,z5,z6]),(0,[z700,z2,z3,z1688,z5,z6])],[(0,[z1,z2,z3,z27,z21,z6]),(0,[z1,z306,z2,z3,z30,z33]),(0,[z377,z1,z2,z32,z5,z6]),(0,[z31,z1,z1492,z3,z5,z6]),(0,[z1,z2,z3,z5,z518,z33])],[(0,[z1,z2,z3,z5,z6,z945]),(0,[z1,z2,z3,z1258,z4,z5]),(0,[z1,z2,z3,z1423,z5,z6]),(0,[z617,z1,z2,z32,z5,z6])],[(0,[z1,z2,z3,z994,z5,z6]),(0,[z1,z2,z3,z296,z5,z6]),(0,[z1,z2,z3,z1376,z5,z6])],[(0,[z1,z2,z3,z963,z5,z6]),(0,[z1,z2,z3,z260,z5,z262]),(0,[z1,z1185,z3,z4,z5,z6]),(0,[z31,z1,z2,z3,z457,z6]),(0,[z1,z2,z1673,z3,z5,z6])],[(0,[z1,z2,z3,z5,z6,z232]),(0,[z1,z2,z141,z180,z5,z6]),(0,[z1,z2,z3,z1247,z5,z6]),(0,[z700,z2,z3,z4,z6,z196])]],
   [[(0,[z1,z2,z32,z3,z5,z23]),(0,[z1,z2,z3,z5,z6,z1122]),(0,[z1,z2,z3,z1288,z5,z6])],[(0,[z1,z2,z3,z4,z5,z102]),(0,[z1,z2,z3,z4,z100,z29]),(0,[z572,z2,z3,z4,z5,z136]),(0,[z1,z199,z3,z223,z5,z6]),(0,[z165,z2,z238,z4,z166,z6]),(0,[z1,z2,z3,z4,z5,z1285]),(0,[z1,z2,z3,z1372,z5,z6])],[(0,[z169,z2,z3,z5,z29,z192]),(0,[z1,z2,z3,z1440,z5,z6]),(0,[z1,z2,z3,z1516,z5,z6])],[(0,[z1,z2,z3,z333,z27,z5])],[(0,[z1,z951,z3,z4,z5,z6]),(0,[z2,z3,z28,z1007,z5,z6])],[(0,[z1,z48,z3,z4,z38,z6]),(0,[z1,z2,z3,z458,z6,z33])],[(0,[z31,z1,z2,z3,z5,z1494]),(0,[z1624,z1,z2,z3,z4,z6])],[(0,[z1,z2,z3,z28,z21,z6])],[],[(0,[z1,z199,z3,z200,z5,z6]),(0,[z1,z1542,z2,z3,z5,z6])],[(0,[z1,z2,z3,z96,z5,z30]),(0,[z1,z2,z3,z4,z368,z6]),(0,[z1,z2,z3,z1551,z5,z6]),(0,[z1,z2,z3,z1618,z5,z6])],[(0,[z1,z2,z3,z782,z5,z6]),(0,[z1,z2,z237,z4,z5,z6])],[(0,[z1,z2,z3,z4,z935,z6]),(1,[z483,z2,z3,z5,z29])],[(0,[z1,z2,z3,z4,z853,z6]),(0,[z1,z2,z3,z1015,z5,z6]),(0,[z1,z2,z1354,z4,z5,z6])],[(0,[z1,z2,z3,z34,z5,z71]),(0,[z1,z2,z3,z456,z5,z30]),(0,[z1,z2,z3,z200,z368,z6]),(0,[z1,z2,z1533,z3,z5,z6])],[(0,[z1,z2,z3,z5,z318,z33])]],
   [[(0,[z26,z3,z4,z5,z38,z29]),(0,[z1,z2,z453,z4,z5,z6])],[(0,[z179,z1,z2,z141,z5,z6]),(0,[z1,z2,z3,z1394,z5,z6])],[(0,[z1351,z2,z3,z4,z5,z6]),(0,[z1,z2,z32,z3,z876,z6])],[(0,[z1,z2,z3,z4,z1189,z29]),(0,[z1,z2,z3,z325,z5,z6])],[(0,[z1,z2,z11,z15,z5,z6]),(0,[z1,z2,z3,z1075,z5,z6]),(0,[z1,z2,z3,z239,z5,z29]),(0,[z571,z2,z3,z4,z5,z30])],[],[(0,[z1,z2,z3,z805,z4,z6]),(0,[z1,z91,z3,z4,z5,z29]),(0,[z1,z2,z3,z1432,z5,z6]),(0,[z1,z2,z32,z3,z1520,z6])],[(0,[z1,z2,z3,z5,z6,z1442]),(0,[z31,z1,z2,z3,z1500,z6]),(0,[z2,z3,z1571,z4,z5,z6])],[(0,[z1,z2,z3,z750,z5,z6]),(0,[z1,z2,z1353,z4,z5,z6]),(0,[z1,z1498,z3,z4,z5,z6])],[(0,[z2,z26,z3,z34,z5,z29]),(0,[z169,z2,z3,z233,z5,z29]),(0,[z1,z2,z3,z1177,z5,z29])],[(0,[z1,z2,z3,z1266,z5,z6]),(0,[z1,z2,z3,z5,z6,z1375]),(0,[z1,z2,z3,z5,z6,z1601])],[(0,[z1,z2,z3,z907,z5,z6]),(0,[z1,z2,z3,z1449,z5,z6])],[(0,[z0,z26,z3,z4,z5,z30]),(0,[z1,z2,z3,z4,z5,z164]),(0,[z1,z2,z3,z1107,z5,z6]),(0,[z655,z1,z2,z203,z5,z6]),(0,[z1,z197,z2,z3,z198,z33])],[(0,[z1,z2,z1093,z237,z5,z6]),(0,[z1,z573,z3,z34,z5,z6])],[(0,[z1,z2,z3,z1026,z5,z6]),(0,[z1,z2,z32,z238,z5,z6]),(0,[z1,z574,z3,z575,z5,z6])],[(0,[z1,z236,z3,z34,z5,z6]),(0,[z1,z2,z3,z5,z6,z1138]),(0,[z1200,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z1674,z4,z5])]],
   [[(0,[z1,z2,z32,z3,z5,z136]),(0,[z700,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z577,z30]),(0,[z1,z2,z185,z4,z5,z1615]),(0,[z2,z3,z1649,z4,z5,z6]),(0,[z1,z2,z3,z34,z5,z632])],[(0,[z1,z2,z3,z4,z851,z6]),(0,[z1,z2,z3,z961,z5,z6]),(0,[z1,z971,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z1345]),(0,[z452,z2,z453,z4,z5,z6]),(0,[z1,z1493,z3,z4,z5,z6]),(0,[z1582,z2,z3,z4,z5,z6])],[],[(0,[z1,z2,z3,z455,z5,z29]),(0,[z1,z2,z3,z1573,z5,z6])],[(0,[z1,z2,z3,z4,z21,z23]),(0,[z1,z2,z3,z4,z5,z1057]),(0,[z165,z236,z3,z4,z5,z29]),(0,[z1,z2,z1209,z3,z5,z30]),(0,[z1,z2,z3,z4,z271,z305]),(0,[z1,z2,z3,z370,z6,z33]),(0,[z451,z2,z3,z5,z6,z33])],[(0,[z1,z2,z3,z5,z6,z1183])],[(0,[z1,z2,z3,z4,z850,z6]),(0,[z1,z2,z32,z3,z5,z162]),(0,[z1,z2,z3,z622,z5,z33])],[(0,[z1,z2,z1564,z3,z5,z6])],[(0,[z165,z2,z3,z233,z5,z29]),(0,[z308,z2,z3,z4,z5,z29]),(0,[z1,z2,z3,z1283,z5,z6])],[(0,[z1,z2,z1368,z3,z5,z6])],[(0,[z31,z483,z2,z3,z5,z29]),(0,[z1,z987,z3,z4,z5,z30]),(0,[z1,z2,z3,z1454,z5,z6]),(0,[z493,z1,z2,z3,z5,z6]),(0,[z1,z2,z32,z3,z1529,z6])],[(0,[z1,z2,z3,z848,z5,z6]),(0,[z1,z2,z3,z1194,z5,z29]),(0,[z1,z653,z3,z200,z5,z6])],[(0,[z1,z2,z3,z4,z862,z6]),(0,[z1,z2,z3,z28,z852,z6]),(0,[z452,z2,z3,z1449,z5,z6]),(0,[z1478,z1,z2,z3,z5,z6]),(0,[z2,z3,z699,z4,z195,z5])],[(0,[z1,z2,z3,z1090,z5,z6]),(0,[z1,z2,z3,z600,z5,z29]),(0,[z1,z2,z3,z793,z5,z30])],[(0,[z151,z2,z3,z27,z5,z29]),(0,[z1,z2,z3,z27,z5,z220]),(0,[z1,z2,z3,z4,z5,z262]),(0,[z660,z2,z3,z34,z5,z29]),(0,[z1,z2,z3,z1403,z5,z6]),(0,[z1,z2,z3,z4,z5,z1439])],[(0,[z1,z2,z723,z4,z5,z6]),(0,[z2,z3,z28,z27,z5,z6]),(0,[z451,z2,z3,z4,z5,z55]),(0,[z1,z2,z3,z5,z6,z1679])]],
   [[(0,[z421,z2,z3,z4,z5,z29])],[],[(0,[z1,z2,z3,z4,z21,z6]),(0,[z1,z1499,z3,z4,z5,z6])],[(0,[z2,z3,z105,z5,z29,z192])],[(0,[z1,z2,z3,z27,z1020,z6]),(0,[z1,z874,z32,z3,z5,z6])],[(0,[z1,z2,z3,z5,z29,z1192])],[(0,[z1,z306,z2,z32,z3,z30])],[(0,[z1,z2,z3,z209,z5,z232]),(0,[z483,z2,z3,z5,z166,z6]),(0,[z1,z2,z32,z3,z458,z6])],[],[(0,[z1,z2,z3,z1619,z5,z6])],[(0,[z1,z2,z3,z28,z5,z220])],[(0,[z1,z173,z3,z426,z38,z6]),(0,[z571,z177,z2,z3,z4,z5])],[(0,[z1,z2,z3,z1115,z5,z244])],[(0,[z1,z2,z11,z27,z5,z6]),(0,[z1,z2,z3,z797,z5,z6]),(0,[z1,z2,z3,z4,z5,z800]),(0,[z613,z2,z3,z4,z5,z29])],[(0,[z181,z1,z2,z237,z4,z6]),(0,[z1,z2,z3,z5,z6,z1467]),(0,[z1,z2,z3,z4,z5,z1577]),(0,[z571,z574,z3,z4,z5,z6])],[(0,[z1,z866,z3,z4,z5,z6]),(0,[z1,z2,z3,z1625,z4,z6])]],
   [[(0,[z1,z2,z3,z825,z5,z6]),(0,[z1,z2,z3,z1079,z5,z6]),(0,[z1,z2,z3,z5,z244,z1114]),(0,[z285,z1,z2,z4,z5,z120]),(0,[z1,z2,z3,z4,z5,z1541]),(0,[z1,z373,z3,z661,z5,z6]),(0,[z1,z2,z3,z195,z196,z681])],[],[(0,[z1,z2,z3,z27,z5,z222]),(0,[z1,z2,z32,z3,z344,z6])],[(0,[z2,z3,z4,z5,z29,z299]),(0,[z1,z2,z3,z1575,z5,z6]),(0,[z183,z572,z2,z4,z5,z184])],[(0,[z1,z2,z3,z976,z5,z6])],[(0,[z8,z2,z3,z5,z29,z192]),(0,[z400,z2,z3,z28,z5,z6]),(0,[z572,z2,z3,z4,z5,z30])],[(0,[z1,z2,z3,z338,z344,z6])],[(0,[z1,z2,z3,z113,z5,z29]),(0,[z1,z2,z3,z5,z30,z232]),(0,[z1,z2,z3,z4,z1633,z6])],[(0,[z2,z3,z623,z28,z5,z6]),(0,[z1,z236,z3,z239,z5,z6]),(0,[z165,z2,z3,z240,z5,z29]),(0,[z1,z1628,z2,z3,z5,z6])],[(0,[z1,z2,z11,z28,z5,z6]),(0,[z1,z2,z3,z910,z5,z6]),(0,[z1,z2,z1010,z3,z5,z6]),(0,[z1,z2,z3,z5,z222,z33]),(0,[z1,z1280,z2,z3,z5,z6]),(0,[z487,z1,z2,z3,z488,z6])],[(0,[z2,z3,z105,z233,z5,z29]),(0,[z31,z1,z2,z3,z5,z30]),(0,[z331,z1,z177,z3,z4,z5]),(0,[z1,z2,z3,z5,z448,z33]),(0,[z1,z574,z3,z4,z577,z6])],[(0,[z1,z2,z3,z15,z5,z23]),(0,[z1196,z1,z2,z3,z5,z6]),(0,[z451,z2,z3,z34,z5,z6]),(0,[z1,z2,z4,z5,z6,z1615])],[(0,[z1,z2,z3,z4,z1179,z6]),(0,[z31,z1219,z2,z3,z5,z6])],[(0,[z331,z1,z2,z3,z28,z5]),(0,[z1,z2,z3,z5,z6,z1414]),(0,[z1,z2,z3,z4,z5,z1495])],[(0,[z1,z2,z3,z28,z5,z222]),(0,[z31,z1,z2,z226,z5,z6]),(0,[z1,z235,z3,z4,z5,z30]),(0,[z1,z2,z3,z5,z492,z196]),(0,[z1,z2,z3,z34,z5,z652]),(0,[z1,z2,z3,z195,z196,z33])],[(0,[z1,z2,z3,z1045,z27,z6]),(0,[z1,z2,z3,z4,z5,z1284]),(0,[z571,z2,z3,z5,z6,z33]),(0,[z1,z2,z3,z1637,z5,z6])]],
   [[(0,[z2,z3,z168,z5,z29,z192]),(0,[z331,z1,z2,z185,z4,z5]),(0,[z1,z2,z664,z3,z5,z6]),(0,[z1,z2,z3,z1508,z5,z6])],[(0,[z1,z2,z3,z769,z5,z6]),(0,[z1,z2,z3,z4,z5,z870]),(0,[z1,z2,z3,z546,z5,z29]),(0,[z2,z3,z4,z5,z30,z475]),(0,[z1,z2,z3,z5,z30,z681])],[],[(0,[z387,z2,z3,z27,z5,z6]),(0,[z1,z2,z3,z333,z34,z5]),(0,[z1,z2,z3,z705,z5,z6])],[],[(0,[z1,z2,z3,z860,z5,z6]),(0,[z1,z2,z3,z4,z5,z887]),(0,[z35,z115,z2,z3,z4,z6]),(0,[z1,z2,z3,z5,z6,z652]),(0,[z1,z2,z3,z5,z6,z1310])],[(0,[z1,z2,z773,z3,z5,z6]),(0,[z1,z2,z3,z659,z5,z29]),(0,[z1,z2,z3,z5,z6,z1390]),(0,[z1496,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z1605,z5,z6])],[(0,[z1,z2,z3,z4,z852,z6]),(0,[z1,z2,z105,z4,z98,z6]),(0,[z1450,z1,z2,z453,z5,z6])],[(0,[z95,z2,z3,z507,z5,z6])],[(0,[z1,z2,z3,z15,z5,z6])],[(0,[z58,z2,z3,z4,z5,z29]),(0,[z1,z895,z3,z4,z5,z6])],[],[(0,[z8,z2,z3,z233,z5,z29]),(0,[z1,z573,z3,z4,z5,z29])],[(0,[z1,z2,z3,z4,z1328,z6])],[(0,[z1,z236,z3,z4,z5,z29]),(0,[z1,z2,z3,z1152,z5,z6]),(0,[z1,z2,z3,z4,z5,z1647])],[(0,[z1,z2,z3,z191,z5,z33]),(0,[z1,z199,z3,z200,z5,z30]),(0,[z1,z2,z3,z4,z30,z794]),(0,[z1,z2,z3,z415,z38,z6]),(0,[z451,z2,z3,z4,z5,z178])]],
   [[(0,[z1,z2,z3,z128,z5,z6]),(0,[z165,z273,z2,z3,z4,z29]),(0,[z350,z2,z3,z4,z5,z29]),(0,[z1,z1184,z3,z4,z5,z29]),(0,[z1,z2,z3,z4,z368,z30])],[(0,[z1,z2,z3,z816,z5,z6]),(0,[z1,z2,z3,z4,z904,z6]),(0,[z1,z2,z237,z4,z5,z30])],[(0,[z1,z2,z3,z19,z6,z33]),(0,[z1,z2,z3,z233,z5,z29]),(0,[z1,z2,z3,z5,z6,z1180])],[(0,[z1,z2,z3,z884,z5,z6])],[(0,[z331,z1,z2,z3,z4,z1273]),(0,[z1,z2,z3,z4,z5,z1359])],[(0,[z1,z2,z3,z4,z5,z879]),(0,[z1,z2,z3,z4,z5,z220])],[(0,[z721,z1,z2,z13,z5,z6]),(0,[z1,z2,z3,z5,z6,z1127])],[(0,[z1,z2,z3,z4,z5,z827])],[(0,[z1,z2,z3,z338,z5,z30])],[(0,[z165,z2,z3,z4,z166,z30])],[(0,[z1,z2,z3,z304,z6,z305]),(0,[z31,z1,z2,z3,z5,z1222])],[(0,[z1,z2,z3,z4,z1020,z6]),(1,[z1269,z2,z3,z4,z5]),(0,[z1,z2,z3,z5,z396,z33])],[(0,[z1,z2,z3,z5,z6,z1082]),(0,[z624,z2,z3,z4,z5,z29])],[(0,[z1,z2,z3,z280,z5,z30])],[(0,[z1,z2,z3,z5,z1532,z6])],[(0,[z1,z2,z3,z706,z5,z29]),(0,[z572,z574,z3,z4,z5,z6])]],
   [[(0,[z1,z839,z2,z3,z4,z6]),(0,[z1,z2,z238,z27,z5,z6]),(0,[z1,z2,z3,z5,z30,z516]),(0,[z1,z2,z3,z1476,z5,z6])],[(0,[z1,z2,z3,z824,z5,z6]),(0,[z980,z1,z2,z3,z5,z29]),(0,[z451,z2,z3,z1069,z5,z6]),(0,[z1,z2,z3,z584,z5,z6]),(0,[z1,z2,z3,z4,z5,z1656])],[(0,[z1,z2,z3,z295,z5,z6]),(0,[z1,z2,z3,z507,z5,z29]),(0,[z1,z197,z2,z3,z4,z305])],[(0,[z1,z2,z3,z885,z5,z6]),(0,[z183,z1,z2,z4,z5,z1615])],[(0,[z1,z2,z11,z4,z5,z6]),(0,[z1,z2,z3,z27,z5,z23]),(0,[z1,z2,z3,z4,z5,z818]),(0,[z1,z2,z3,z5,z29,z599]),(0,[z1671,z1,z2,z3,z5,z6])],[(0,[z8,z2,z3,z4,z5,z771]),(0,[z1,z2,z3,z983,z5,z6])],[(0,[z1,z2,z3,z34,z5,z242]),(0,[z1224,z2,z3,z4,z5,z6]),(0,[z571,z2,z3,z34,z5,z6])],[(0,[z1,z2,z3,z28,z30,z305])],[(0,[z2,z3,z4,z182,z168,z29])],[(0,[z1,z2,z3,z4,z5,z222]),(0,[z2,z3,z277,z4,z5,z29]),(0,[z31,z169,z2,z3,z5,z29]),(0,[z432,z2,z3,z4,z5,z29]),(0,[z2,z3,z699,z4,z5,z30]),(0,[z1,z2,z3,z1327,z5,z6]),(0,[z1,z2,z4,z1552,z109,z6])],[],[(0,[z1,z2,z3,z4,z5,z771]),(0,[z1,z2,z908,z4,z5,z6]),(0,[z1,z2,z1093,z3,z5,z6]),(0,[z170,z31,z1,z36,z5,z6]),(0,[z1,z2,z3,z5,z492,z176]),(0,[z1,z2,z4,z1512,z5,z6]),(0,[z1,z2,z3,z5,z640,z33])],[(0,[z1,z2,z238,z28,z5,z6]),(0,[z1,z2,z3,z1276,z5,z6]),(0,[z1,z2,z3,z1342,z5,z6]),(0,[z1,z2,z3,z1513,z5,z6])],[(0,[z31,z2,z3,z168,z5,z29])],[(0,[z115,z31,z1,z2,z3,z6]),(0,[z1,z2,z3,z1331,z5,z6])],[(0,[z1,z2,z3,z5,z6,z880]),(0,[z1300,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z208,z392,z6])]],
   [[(0,[z1,z2,z3,z28,z5,z23]),(0,[z1,z2,z3,z4,z5,z1228]),(0,[z572,z2,z3,z5,z6,z33]),(0,[z1,z2,z3,z575,z578,z6]),(0,[z197,z2,z3,z198,z699,z4])],[(0,[z2,z467,z3,z4,z5,z29]),(0,[z1,z2,z3,z4,z5,z1514]),(0,[z1,z2,z32,z3,z1318,z6]),(0,[z655,z1,z2,z32,z5,z6]),(0,[z1,z2,z3,z4,z5,z1591]),(0,[z1,z2,z3,z5,z6,z1597])],[(0,[z1,z2,z13,z4,z5,z25]),(0,[z1,z2,z3,z96,z100,z6]),(0,[z1,z2,z3,z34,z5,z104]),(0,[z1,z2,z3,z4,z862,z30]),(0,[z1,z2,z1457,z3,z5,z6]),(0,[z1,z2,z517,z3,z5,z6]),(0,[z1,z2,z3,z34,z577,z6])],[(0,[z451,z2,z3,z455,z5,z6])],[(0,[z1,z2,z3,z857,z5,z6]),(0,[z152,z2,z3,z1007,z5,z6])],[(0,[z8,z26,z3,z4,z5,z29]),(0,[z2,z3,z28,z27,z5,z30]),(0,[z31,z1,z2,z3,z370,z6])],[],[(0,[z1,z197,z2,z3,z198,z705])],[(0,[z1,z2,z11,z4,z19,z6]),(0,[z1,z2,z3,z17,z5,z23]),(0,[z1,z2,z3,z4,z21,z30]),(0,[z1218,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z455,z458,z6])],[(0,[z1,z2,z3,z260,z5,z6]),(0,[z2,z3,z28,z519,z5,z6])],[(0,[z451,z2,z3,z4,z5,z29]),(0,[z1,z76,z3,z223,z5,z6]),(0,[z1,z306,z2,z3,z4,z30]),(0,[z1,z2,z3,z416,z5,z29])],[(0,[z1,z2,z3,z682,z5,z30])],[(0,[z1,z2,z3,z996,z5,z6]),(0,[z1,z2,z3,z27,z457,z6]),(0,[z1,z2,z1087,z3,z5,z29])],[(0,[z1,z2,z13,z5,z6,z33]),(0,[z1,z2,z3,z304,z5,z29]),(0,[z1,z1527,z3,z4,z5,z6]),(0,[z1,z2,z3,z209,z5,z652])],[(0,[z1,z2,z3,z1146,z5,z6]),(0,[z1198,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z1268,z4,z5]),(0,[z451,z2,z185,z3,z4,z5]),(0,[z1,z574,z32,z3,z5,z6]),(0,[z183,z1,z2,z4,z577,z184]),(0,[z1,z2,z185,z5,z186,z599])],[(0,[z1,z2,z3,z5,z104,z33]),(0,[z1,z173,z3,z27,z38,z6]),(0,[z1,z2,z3,z4,z458,z29])]],
   [[(0,[z2,z26,z3,z233,z5,z29]),(0,[z165,z2,z691,z3,z4,z6]),(0,[z1,z2,z454,z4,z5,z29]),(0,[z1,z2,z3,z5,z30,z1206]),(0,[z309,z1,z485,z3,z5,z6]),(0,[z1,z611,z2,z3,z6,z665])],[(0,[z1,z2,z3,z1066,z5,z6]),(0,[z1,z2,z3,z5,z6,z1088]),(0,[z1,z2,z1350,z4,z5,z6]),(0,[z1,z2,z3,z5,z398,z33])],[(0,[z1,z2,z3,z28,z1084,z6])],[(0,[z1,z2,z3,z950,z5,z6]),(0,[z452,z2,z3,z27,z5,z6]),(0,[z1,z2,z3,z583,z5,z29])],[(0,[z1,z2,z3,z4,z5,z720]),(0,[z1,z2,z32,z3,z5,z25]),(0,[z1,z2,z3,z786,z5,z6]),(0,[z1,z2,z3,z1298,z5,z6])],[(0,[z1,z2,z3,z5,z6,z1011]),(0,[z1,z2,z3,z919,z27,z6]),(0,[z1,z2,z3,z575,z5,z29])],[(0,[z1,z2,z3,z259,z5,z264]),(0,[z1,z2,z3,z1313,z5,z6])],[(0,[z1622,z1,z2,z3,z5,z6])],[(0,[z1,z2,z3,z5,z6,z815]),(0,[z1,z2,z3,z4,z100,z104]),(0,[z1,z2,z3,z28,z457,z6]),(0,[z2,z3,z4,z5,z244,z29]),(0,[z1,z2,z3,z259,z5,z29]),(0,[z1,z2,z3,z1617,z5,z6])],[(0,[z1,z2,z3,z126,z5,z6]),(0,[z1,z2,z3,z1187,z5,z6]),(0,[z1,z2,z3,z1307,z5,z6])],[(0,[z2,z3,z27,z168,z5,z29]),(0,[z1,z2,z3,z344,z6,z33]),(0,[z1,z199,z3,z200,z370,z6])],[(0,[z1,z173,z3,z28,z38,z6]),(0,[z1,z2,z3,z1193,z5,z29]),(0,[z1,z2,z3,z1282,z5,z6]),(0,[z2,z3,z1444,z4,z5,z6])],[(0,[z1,z2,z1140,z3,z5,z6]),(0,[z1,z2,z3,z6,z305,z33])],[(0,[z1,z2,z3,z5,z30,z652]),(0,[z1,z2,z1201,z3,z5,z6]),(0,[z1,z2,z3,z1588,z5,z6])],[(0,[z1,z2,z3,z775,z5,z6]),(0,[z1,z2,z3,z5,z29,z232]),(0,[z2,z3,z4,z5,z422,z29]),(0,[z2,z3,z659,z4,z5,z29]),(0,[z483,z2,z3,z5,z6,z29])],[(0,[z1,z2,z3,z239,z5,z242]),(0,[z1,z2,z3,z5,z6,z1100])]],
   [[(0,[z1,z883,z3,z4,z5,z6]),(0,[z175,z1,z3,z34,z5,z176])],[(0,[z2,z3,z5,z30,z29,z192]),(0,[z1645,z1,z3,z4,z5,z6])],[(0,[z2,z105,z4,z5,z109,z29]),(0,[z1,z2,z3,z1131,z5,z30]),(0,[z1,z2,z664,z5,z6,z184]),(0,[z1654,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z34,z5,z134]),(1,[z2,z3,z659,z5,z29]),(0,[z1,z2,z3,z1674,z4,z6])],[],[(0,[z1,z453,z4,z5,z6,z176]),(0,[z1,z1526,z32,z3,z5,z6])],[(0,[z31,z1,z306,z2,z3,z6]),(0,[z1,z306,z2,z3,z6,z303]),(0,[z1,z2,z664,z3,z5,z30]),(0,[z1,z2,z3,z577,z6,z33])],[(0,[z1,z2,z238,z4,z5,z6]),(0,[z88,z2,z105,z27,z5,z6]),(0,[z1,z2,z3,z5,z6,z1157]),(0,[z572,z2,z3,z34,z5,z6])],[(0,[z1,z2,z1175,z4,z5,z29])],[(0,[z165,z197,z2,z3,z4,z29]),(0,[z1,z2,z3,z705,z5,z30]),(0,[z1,z2,z3,z5,z178,z492]),(0,[z1,z2,z185,z3,z5,z492])],[(0,[z1,z2,z3,z1027,z5,z6]),(0,[z1,z2,z3,z920,z27,z6]),(0,[z634,z2,z3,z27,z5,z6]),(0,[z1,z1060,z2,z3,z5,z6]),(0,[z1,z2,z3,z1128,z5,z6]),(0,[z1,z2,z3,z5,z6,z1141]),(0,[z1324,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z23]),(0,[z1,z2,z3,z860,z5,z30]),(0,[z2,z3,z4,z5,z1260,z6]),(0,[z1,z2,z3,z1562,z5,z6])],[(0,[z1,z2,z454,z27,z5,z6]),(0,[z1,z2,z3,z340,z342,z6])],[(0,[z39,z1,z3,z4,z83,z6]),(0,[z1,z91,z3,z4,z5,z104]),(0,[z1,z882,z3,z4,z5,z6])],[(0,[z2,z3,z908,z4,z5,z6])],[(0,[z1,z2,z3,z15,z5,z30]),(0,[z1,z2,z3,z743,z5,z6]),(0,[z1,z2,z92,z4,z98,z6])]],
   [[(0,[z1,z2,z3,z1023,z5,z6]),(0,[z1,z235,z3,z34,z5,z6]),(0,[z1,z2,z3,z505,z5,z33])],[(0,[z1,z2,z3,z63,z5,z6]),(0,[z1,z2,z3,z1085,z4,z6]),(0,[z1,z2,z1336,z4,z5,z6])],[(0,[z1,z2,z742,z4,z5,z6])],[(0,[z1,z2,z3,z117,z4,z6]),(0,[z1,z2,z32,z3,z117,z6]),(0,[z165,z2,z3,z4,z168,z29]),(0,[z1,z2,z3,z4,z5,z1118])],[(0,[z0,z26,z11,z4,z5,z6]),(0,[z1,z2,z13,z34,z5,z6]),(0,[z2,z3,z699,z5,z6,z33])],[(0,[z571,z2,z3,z4,z5,z29]),(0,[z2,z3,z5,z30,z29,z303])],[(0,[z1,z2,z3,z128,z5,z30]),(0,[z1,z2,z3,z27,z344,z6]),(0,[z1,z236,z3,z240,z5,z6])],[(0,[z1,z2,z3,z4,z5,z944]),(0,[z1,z2,z3,z5,z6,z985]),(0,[z1,z2,z3,z1579,z5,z6])],[(0,[z1,z9,z3,z4,z19,z6]),(0,[z1,z2,z454,z28,z5,z6]),(0,[z1572,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z34,z5,z102]),(0,[z1,z2,z32,z3,z5,z244])],[(0,[z1,z306,z2,z3,z4,z305]),(0,[z1398,z1,z2,z3,z5,z6]),(0,[z31,z1,z2,z3,z1501,z6]),(0,[z1,z2,z3,z4,z5,z1648])],[(0,[z152,z2,z3,z28,z5,z6]),(0,[z1,z2,z1136,z3,z5,z6]),(0,[z1,z2,z1374,z3,z5,z6]),(0,[z31,z1,z2,z3,z5,z1495])],[(0,[z2,z3,z117,z105,z4,z29]),(0,[z931,z1,z3,z4,z5,z6]),(0,[z169,z2,z32,z3,z5,z29]),(0,[z1,z2,z3,z5,z30,z565]),(0,[z31,z1490,z2,z3,z5,z6])],[(0,[z1,z26,z3,z4,z342,z6]),(0,[z1,z900,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z1084,z6])],[],[(0,[z1,z2,z3,z4,z19,z23]),(0,[z1,z2,z3,z832,z5,z6]),(1,[z2,z3,z507,z5,z29]),(0,[z170,z1,z36,z5,z6,z33]),(0,[z31,z1,z2,z3,z5,z870])]],
   [[(0,[z1,z2,z3,z1143,z5,z6]),(0,[z31,z1,z2,z434,z5,z6]),(0,[z1524,z2,z32,z3,z5,z6]),(0,[z197,z2,z3,z699,z4,z5])],[(0,[z1,z2,z3,z4,z1520,z6]),(0,[z1,z2,z3,z1678,z5,z6])],[(0,[z31,z1,z2,z3,z100,z6]),(0,[z2,z3,z27,z5,z30,z29]),(0,[z1,z2,z3,z28,z344,z6]),(0,[z1,z2,z1164,z3,z5,z6]),(0,[z1,z2,z1199,z3,z5,z6]),(0,[z1,z2,z3,z1171,z5,z33]),(0,[z1,z1523,z32,z3,z5,z6])],[(0,[z1,z2,z3,z4,z726,z6]),(0,[z111,z2,z3,z105,z5,z29]),(0,[z1,z2,z3,z4,z457,z6])],[(0,[z1,z2,z859,z4,z5,z30])],[(0,[z1,z2,z3,z233,z5,z652])],[(0,[z1133,z1,z2,z3,z5,z6]),(0,[z1,z173,z3,z4,z38,z6])],[(0,[z1,z2,z3,z5,z25,z765]),(0,[z37,z26,z3,z4,z5,z29]),(0,[z552,z2,z3,z4,z5,z29])],[(0,[z1,z2,z3,z4,z758,z6]),(0,[z1,z2,z3,z295,z5,z30]),(0,[z31,z1,z2,z3,z6,z305]),(0,[z694,z1,z3,z4,z174,z6])],[],[(0,[z1,z2,z11,z4,z5,z30]),(0,[z452,z2,z3,z4,z5,z6]),(0,[z283,z26,z3,z4,z5,z29]),(0,[z1,z2,z3,z5,z6,z949]),(0,[z1,z197,z2,z3,z290,z4]),(0,[z31,z1,z1499,z3,z5,z6])],[(0,[z1,z2,z3,z4,z992,z6]),(0,[z165,z2,z3,z34,z166,z6]),(0,[z165,z2,z32,z3,z5,z29]),(0,[z1,z2,z3,z4,z5,z1494])],[(0,[z1,z2,z3,z970,z5,z6]),(0,[z1,z2,z3,z1346,z5,z6]),(0,[z1,z2,z3,z5,z6,z1461]),(0,[z1,z2,z3,z1569,z5,z6]),(0,[z1,z2,z3,z1596,z5,z6])],[(0,[z1,z2,z3,z740,z5,z23]),(0,[z1,z2,z3,z4,z5,z948]),(0,[z1,z2,z3,z340,z5,z6])],[(0,[z1,z2,z3,z1413,z5,z6]),(0,[z1,z2,z185,z453,z4,z5])],[(0,[z1,z2,z3,z4,z100,z102])]],
   [[(0,[z1,z2,z3,z4,z5,z751]),(0,[z165,z2,z3,z4,z297,z6])],[(0,[z1,z2,z760,z4,z5,z6]),(0,[z1,z574,z3,z4,z578,z6])],[(0,[z2,z767,z3,z4,z5,z6]),(0,[z31,z2,z26,z3,z5,z29]),(0,[z1,z2,z3,z34,z5,z244]),(0,[z431,z2,z3,z4,z5,z29]),(0,[z331,z1270,z2,z3,z4,z5]),(0,[z1,z2,z4,z5,z186,z1615])],[(0,[z1,z2,z3,z4,z863,z6]),(0,[z139,z483,z2,z3,z5,z6]),(0,[z31,z1,z2,z3,z5,z220]),(0,[z1,z245,z3,z4,z38,z6]),(0,[z484,z2,z3,z4,z5,z29]),(0,[z1,z2,z3,z1606,z5,z6])],[(0,[z452,z2,z3,z4,z457,z6]),(0,[z1,z2,z3,z643,z5,z33])],[(0,[z1,z2,z3,z1191,z5,z6]),(0,[z1,z2,z3,z4,z1529,z6])],[(0,[z31,z1,z2,z3,z869,z6])],[(0,[z1,z2,z3,z193,z5,z29]),(0,[z2,z3,z4,z5,z29,z460]),(0,[z1202,z1,z2,z3,z5,z6])],[(0,[z1,z2,z3,z27,z5,z30]),(0,[z1,z2,z3,z1422,z5,z6]),(0,[z175,z1,z3,z455,z5,z176])],[(0,[z2,z26,z3,z4,z5,z23]),(0,[z1,z235,z3,z239,z5,z6]),(0,[z1,z2,z1095,z238,z5,z6]),(0,[z1,z2,z3,z4,z5,z1558]),(0,[z1,z2,z3,z1580,z5,z6]),(0,[z1,z2,z3,z4,z5,z1655])],[(0,[z1,z2,z3,z425,z5,z29]),(0,[z1,z323,z2,z3,z5,z6]),(0,[z331,z1,z2,z3,z1271,z5]),(0,[z31,z1,z2,z3,z5,z1223])],[(0,[z1,z2,z3,z740,z5,z6]),(0,[z1,z2,z3,z903,z5,z6]),(0,[z115,z1,z2,z3,z4,z6]),(0,[z2,z3,z1418,z4,z5,z6]),(0,[z2,z3,z699,z34,z5,z6])],[(0,[z1,z2,z819,z3,z5,z6]),(0,[z683,z2,z3,z4,z5,z29]),(0,[z1,z2,z3,z415,z5,z6]),(0,[z1,z2,z3,z4,z1500,z6])],[(0,[z2,z3,z41,z4,z5,z29]),(0,[z1,z2,z185,z27,z5,z186]),(0,[z2,z3,z27,z5,z6,z652]),(0,[z1,z2,z3,z30,z305,z303])],[],[(0,[z1,z90,z3,z5,z6,z33]),(0,[z1,z2,z3,z227,z6,z228]),(0,[z165,z31,z2,z3,z5,z29]),(0,[z2,z3,z4,z289,z168,z29]),(0,[z1,z2,z3,z1610,z5,z6])]],
   [[(0,[z1,z2,z3,z231,z5,z33]),(0,[z1,z2,z3,z1101,z5,z6]),(0,[z1,z2,z1174,z4,z5,z29])],[(0,[z1,z197,z2,z3,z4,z264]),(0,[z1,z2,z3,z1360,z4,z5]),(0,[z1,z2,z3,z4,z427,z196]),(0,[z1,z197,z2,z3,z570,z4])],[(0,[z1,z2,z3,z924,z4,z6]),(0,[z1,z2,z3,z4,z1220,z6]),(0,[z1,z2,z3,z5,z540,z33])],[(0,[z1,z2,z982,z3,z5,z29]),(0,[z1,z2,z454,z4,z5,z6])],[(0,[z0,z767,z3,z4,z5,z6]),(0,[z1,z91,z3,z4,z5,z102]),(0,[z1,z2,z3,z28,z5,z30]),(0,[z1,z2,z3,z1145,z5,z6])],[(0,[z1,z2,z3,z1462,z5,z6]),(0,[z31,z1,z2,z3,z5,z1489]),(0,[z1,z1661,z2,z3,z5,z6])],[(0,[z713,z1,z2,z11,z5,z6]),(0,[z729,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z117,z34,z6]),(0,[z165,z2,z110,z3,z4,z29]),(0,[z1,z2,z3,z34,z5,z262]),(0,[z572,z2,z3,z4,z5,z29]),(0,[z1,z306,z2,z3,z6,z33]),(0,[z170,z1,z36,z34,z5,z6]),(0,[z1,z2,z3,z583,z5,z6])],[(0,[z1,z2,z3,z5,z71,z33]),(0,[z2,z3,z399,z28,z5,z6]),(0,[z1,z2,z3,z5,z6,z1129]),(0,[z331,z1,z2,z3,z4,z1274]),(0,[z183,z451,z2,z3,z4,z5]),(0,[z571,z573,z3,z4,z5,z6])],[(0,[z1,z1251,z2,z3,z333,z5])],[(0,[z1,z2,z3,z934,z5,z6]),(0,[z1,z236,z3,z4,z5,z242]),(0,[z31,z1,z2,z3,z5,z264]),(0,[z1,z173,z3,z415,z38,z6]),(0,[z1,z2,z3,z1585,z5,z6])],[(0,[z1,z2,z3,z34,z21,z6])],[(0,[z0,z26,z3,z4,z5,z23]),(0,[z572,z2,z3,z1612,z5,z6])],[(0,[z1,z2,z3,z480,z5,z29])],[(0,[z1,z90,z32,z3,z5,z6]),(0,[z1,z2,z3,z4,z344,z6]),(0,[z1,z2,z3,z1303,z5,z6]),(0,[z700,z2,z3,z705,z5,z6])],[(0,[z2,z3,z304,z5,z30,z29]),(0,[z1,z2,z3,z4,z342,z30]),(0,[z1,z306,z2,z3,z30,z303])],[(0,[z1,z2,z3,z126,z5,z30]),(0,[z31,z89,z2,z3,z5,z29]),(0,[z1,z2,z3,z34,z5,z192]),(0,[z1,z2,z3,z5,z30,z1157]),(0,[z1225,z2,z3,z4,z5,z6]),(0,[z451,z2,z3,z4,z458,z6]),(0,[z1,z2,z32,z3,z1319,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z809]),(0,[z1,z2,z3,z1012,z5,z6]),(0,[z1,z2,z3,z1171,z5,z6]),(0,[z1,z2,z32,z3,z578,z6])],[(0,[z1,z91,z32,z3,z5,z6]),(0,[z1233,z2,z3,z4,z5,z6])],[(0,[z1,z26,z3,z4,z19,z6]),(0,[z973,z1,z2,z3,z4,z5]),(0,[z2,z3,z28,z168,z5,z29]),(0,[z1,z483,z2,z3,z5,z29])],[(0,[z1,z2,z13,z4,z5,z29]),(0,[z1,z2,z3,z915,z5,z6]),(0,[z2,z3,z34,z5,z30,z29]),(0,[z1,z573,z3,z4,z577,z6])],[(0,[z165,z2,z3,z239,z166,z6]),(0,[z493,z1,z2,z664,z5,z6]),(0,[z1,z2,z3,z1681,z5,z6])],[(0,[z1,z1103,z3,z4,z5,z6]),(0,[z2,z3,z5,z30,z29,z33])],[(0,[z1,z2,z3,z5,z6,z906]),(0,[z31,z1,z2,z185,z5,z186])],[(0,[z1,z2,z3,z5,z538,z33]),(0,[z1,z574,z3,z576,z5,z6]),(0,[z1,z2,z3,z1641,z5,z6])],[(0,[z1,z2,z3,z94,z5,z30]),(0,[z1,z2,z3,z4,z98,z30]),(0,[z2,z235,z3,z4,z5,z29])],[(0,[z31,z1,z2,z3,z5,z69]),(0,[z1,z940,z2,z3,z4,z6]),(0,[z175,z1,z573,z3,z4,z5])],[(0,[z1,z2,z3,z5,z6,z872]),(0,[z1163,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z1504,z6])],[(0,[z1,z2,z3,z4,z5,z1008]),(0,[z179,z1,z2,z3,z5,z30]),(0,[z1,z2,z3,z239,z5,z244]),(0,[z1,z199,z3,z1342,z5,z6])],[(0,[z1,z2,z3,z930,z5,z6]),(0,[z89,z2,z3,z128,z5,z29]),(0,[z2,z92,z3,z507,z5,z6]),(0,[z997,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z193,z5,z33]),(0,[z541,z2,z3,z4,z166,z6]),(0,[z31,z1,z306,z2,z3,z30]),(0,[z1,z2,z3,z202,z368,z6]),(0,[z183,z1,z2,z3,z5,z492])],[(0,[z1,z2,z238,z4,z5,z30]),(0,[z2,z3,z4,z5,z1167,z6]),(0,[z1,z2,z32,z3,z333,z5])],[(0,[z1,z2,z3,z766,z5,z6])],[(0,[z8,z2,z32,z3,z5,z29]),(0,[z1,z2,z3,z1098,z5,z6]),(0,[z2,z3,z5,z29,z652,z33])]],
   [[],[(0,[z562,z2,z3,z4,z168,z6])],[(0,[z1,z2,z3,z1029,z5,z6]),(0,[z1,z574,z3,z27,z5,z6]),(0,[z1,z685,z3,z4,z38,z6])],[(0,[z1,z2,z3,z928,z5,z6]),(0,[z1,z2,z3,z1083,z5,z6]),(0,[z1,z2,z32,z3,z5,z264]),(0,[z1204,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z34,z5,z303])],[(0,[z1,z2,z1043,z3,z5,z6]),(0,[z364,z2,z3,z28,z5,z6]),(0,[z283,z1,z3,z4,z5,z53]),(0,[z1,z2,z3,z5,z6,z1190]),(0,[z1,z2,z1451,z453,z5,z6])],[(0,[z1,z2,z32,z3,z5,z29]),(0,[z1,z2,z3,z4,z5,z1642])],[(0,[z1,z2,z3,z821,z5,z69]),(0,[z2,z3,z108,z4,z5,z29]),(0,[z115,z111,z1,z2,z3,z6]),(0,[z1,z2,z3,z1253,z4,z5]),(0,[z1,z2,z3,z1275,z5,z6]),(0,[z31,z1,z2,z433,z5,z6])],[(0,[z1,z2,z3,z4,z5,z808]),(0,[z1,z2,z3,z63,z5,z30]),(0,[z35,z2,z3,z659,z5,z6]),(0,[z1,z2,z3,z1085,z4,z30]),(0,[z1,z2,z3,z1669,z5,z6])],[(0,[z1,z2,z3,z27,z5,z25]),(0,[z1,z2,z32,z3,z5,z878])],[(0,[z1,z2,z3,z338,z5,z29]),(0,[z1,z2,z3,z1186,z5,z29]),(0,[z1,z2,z3,z1211,z5,z6])],[(0,[z1,z2,z3,z5,z6,z917]),(0,[z1,z306,z2,z3,z28,z6]),(0,[z165,z2,z3,z4,z166,z29]),(0,[z1,z2,z3,z4,z5,z1348])],[(0,[z1,z844,z2,z3,z5,z6]),(0,[z1,z2,z3,z1068,z5,z6]),(0,[z1,z2,z3,z287,z5,z33])],[(0,[z1,z2,z3,z4,z5,z886]),(0,[z1,z2,z3,z5,z134,z33]),(0,[z1,z2,z1460,z3,z5,z6])],[(0,[z668,z2,z3,z27,z5,z6]),(0,[z1,z2,z3,z240,z5,z242]),(0,[z1487,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z1611,z5,z6])],[(0,[z115,z1,z2,z3,z34,z6]),(0,[z1,z2,z3,z936,z4,z6]),(0,[z1,z574,z3,z28,z5,z6]),(0,[z1,z197,z2,z3,z198,z28]),(0,[z285,z1,z2,z4,z5,z184]),(0,[z331,z1,z2,z453,z4,z5])],[(0,[z1,z2,z3,z4,z5,z30]),(0,[z2,z3,z34,z659,z5,z29]),(0,[z451,z2,z3,z456,z5,z6])]],
   [[(0,[z31,z1,z2,z3,z30,z305]),(0,[z31,z1497,z2,z3,z5,z6]),(0,[z1,z1603,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1651])],[(0,[z1,z867,z3,z4,z5,z6]),(0,[z2,z3,z507,z5,z6,z29]),(0,[z1,z2,z3,z1473,z5,z6])],[(0,[z1,z2,z3,z566,z5,z29]),(0,[z1,z2,z3,z4,z991,z30]),(0,[z170,z1,z32,z36,z5,z6])],[(0,[z1,z2,z3,z27,z370,z6]),(0,[z1,z2,z3,z4,z1084,z30]),(0,[z1,z2,z3,z5,z516,z33]),(0,[z1,z2,z3,z1665,z5,z6])],[(0,[z1,z2,z3,z28,z5,z25]),(0,[z1,z2,z32,z180,z5,z6]),(0,[z1,z2,z3,z456,z458,z6]),(0,[z1,z2,z185,z4,z5,z186]),(0,[z1,z2,z3,z1621,z5,z6])],[],[(0,[z1,z2,z32,z13,z5,z6]),(0,[z2,z3,z4,z5,z1116,z6])],[(0,[z1,z2,z3,z4,z5,z736])],[(0,[z8,z2,z3,z34,z5,z29]),(0,[z572,z573,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z457,z30]),(0,[z1,z2,z3,z1381,z5,z6])],[(0,[z2,z3,z28,z5,z30,z29]),(0,[z2,z3,z699,z4,z5,z29]),(0,[z1,z2,z3,z5,z30,z1208])],[(0,[z1,z2,z3,z954,z5,z6]),(0,[z1,z2,z1379,z4,z5,z6])],[(0,[z1,z2,z3,z17,z5,z25]),(0,[z1,z173,z3,z4,z38,z30]),(0,[z1,z2,z3,z642,z5,z33])],[(0,[z541,z2,z105,z4,z5,z6])],[(0,[z1,z2,z714,z11,z5,z6]),(0,[z89,z2,z3,z27,z5,z29])],[(0,[z1,z2,z3,z28,z370,z6])]],
   [[(0,[z1,z2,z3,z1039,z5,z6]),(0,[z571,z2,z3,z575,z5,z6])],[(0,[z2,z105,z36,z4,z5,z29]),(0,[z1,z2,z3,z4,z992,z30]),(0,[z461,z1,z36,z4,z5,z6]),(0,[z183,z1,z2,z453,z4,z5]),(0,[z1,z2,z3,z1574,z5,z6])],[(0,[z1,z2,z3,z205,z30,z206]),(0,[z331,z1269,z2,z3,z4,z5])],[(0,[z1,z2,z13,z17,z5,z6]),(0,[z1,z2,z3,z837,z5,z71]),(0,[z35,z2,z3,z507,z5,z6]),(0,[z1,z2,z3,z340,z5,z30]),(0,[z1,z2,z3,z4,z1339,z6]),(0,[z1,z2,z3,z1386,z5,z6]),(0,[z1,z2,z3,z1482,z5,z6]),(0,[z31,z1,z2,z3,z868,z6])],[(0,[z1,z2,z3,z1470,z5,z6])],[(0,[z170,z1,z36,z4,z5,z29]),(0,[z1,z2,z3,z426,z5,z29]),(0,[z1,z2,z3,z4,z1387,z6])],[(0,[z1,z2,z1054,z4,z5,z6]),(0,[z1,z2,z1486,z3,z5,z6])],[(0,[z1,z2,z3,z5,z6,z1289])],[(0,[z1,z2,z3,z779,z4,z6]),(0,[z1,z2,z32,z3,z5,z71])],[(0,[z483,z2,z3,z4,z5,z29]),(0,[z1,z2,z3,z5,z29,z492]),(0,[z1,z2,z3,z4,z863,z30]),(0,[z1,z2,z32,z672,z5,z6]),(0,[z1,z2,z664,z185,z5,z6])],[(0,[z1,z2,z3,z829,z5,z6]),(0,[z89,z2,z3,z28,z5,z29])],[(0,[z1429,z2,z3,z4,z5,z6])],[(0,[z1,z2,z1110,z4,z5,z6]),(0,[z1,z2,z3,z682,z5,z29]),(0,[z1,z2,z3,z575,z577,z6])],[],[(0,[z1,z2,z3,z938,z5,z6]),(0,[z1,z2,z3,z4,z30,z1044]),(0,[z1,z2,z1480,z3,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1222])]],
   [[(0,[z1,z323,z2,z3,z5,z30]),(0,[z1,z2,z3,z34,z5,z372]),(0,[z1,z2,z3,z4,z5,z1536]),(0,[z1,z2,z3,z4,z5,z1557])],[(0,[z1,z1407,z2,z3,z5,z6])],[(0,[z1,z2,z3,z415,z5,z30])],[(0,[z2,z26,z32,z3,z5,z29]),(0,[z1,z2,z3,z5,z6,z1076])],[(0,[z388,z2,z3,z4,z5,z29]),(0,[z1,z2,z3,z545,z5,z6])],[(0,[z89,z2,z3,z126,z5,z29])],[],[(0,[z31,z1,z2,z238,z5,z6]),(0,[z1,z2,z3,z4,z1178,z29]),(0,[z31,z572,z2,z3,z5,z6]),(0,[z1,z573,z32,z3,z5,z6]),(0,[z1,z1561,z2,z3,z5,z6])],[(0,[z1,z2,z3,z61,z5,z30]),(0,[z1,z2,z3,z5,z6,z1255])],[(0,[z1,z2,z3,z4,z5,z943]),(0,[z1,z2,z3,z4,z5,z959]),(0,[z31,z1,z2,z3,z5,z136]),(0,[z1,z236,z32,z3,z5,z6]),(0,[z2,z3,z4,z5,z265,z29]),(0,[z1,z574,z3,z4,z5,z6]),(0,[z1,z2,z3,z1264,z4,z5]),(0,[z2,z3,z699,z1091,z5,z6])],[(0,[z181,z1,z2,z27,z109,z6]),(0,[z1,z2,z3,z1051,z5,z6]),(0,[z1,z307,z36,z4,z5,z6])],[(0,[z183,z1,z2,z576,z5,z184])],[(0,[z1,z2,z3,z5,z222,z303]),(1,[z235,z3,z4,z5,z29]),(0,[z1,z2,z3,z5,z6,z681])],[(0,[z1,z1052,z3,z4,z5,z6]),(0,[z1,z1102,z3,z4,z5,z6]),(0,[z1,z2,z3,z1311,z5,z6]),(0,[z1450,z1,z2,z3,z5,z6])],[(0,[z1,z2,z3,z962,z5,z6]),(0,[z1,z2,z3,z191,z5,z192]),(0,[z165,z236,z3,z4,z166,z6]),(0,[z1,z2,z302,z4,z5,z122]),(0,[z1,z2,z3,z1468,z5,z6]),(0,[z1,z1546,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z25]),(0,[z31,z1,z2,z3,z5,z162]),(0,[z165,z2,z3,z27,z5,z29]),(0,[z307,z2,z3,z4,z5,z29])]],
   [[],[(0,[z1,z2,z3,z783,z5,z6]),(0,[z139,z1,z2,z3,z5,z29]),(0,[z1,z1000,z3,z4,z5,z6]),(1,[z2,z3,z5,z29,z652]),(0,[z1,z2,z3,z1570,z5,z6])],[],[(0,[z1,z2,z3,z1362,z5,z6]),(0,[z1,z2,z3,z4,z5,z1458]),(0,[z1,z2,z3,z34,z5,z33])],[(0,[z1,z2,z3,z784,z4,z6]),(0,[z1,z875,z3,z4,z5,z6]),(0,[z175,z1,z3,z4,z458,z176])],[(0,[z1,z90,z3,z4,z5,z29]),(0,[z1,z236,z3,z4,z5,z244]),(0,[z1,z2,z3,z4,z1308,z6]),(0,[z175,z451,z3,z4,z5,z176]),(0,[z175,z1,z454,z4,z5,z176])],[(0,[z1,z2,z3,z4,z5,z912]),(0,[z183,z1,z2,z27,z5,z184]),(0,[z181,z1,z2,z28,z109,z6]),(0,[z1,z2,z3,z1391,z5,z6])],[],[(0,[z1,z2,z3,z4,z578,z29])],[(0,[z1,z2,z1249,z3,z5,z6]),(0,[z1,z2,z3,z1556,z5,z6])],[(0,[z1,z2,z3,z5,z6,z33]),(0,[z1,z2,z3,z4,z6,z794]),(0,[z421,z2,z3,z4,z166,z6]),(0,[z1,z2,z3,z4,z370,z6])],[(0,[z1,z2,z3,z974,z4,z5]),(0,[z165,z2,z3,z28,z5,z29]),(0,[z1455,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z1602,z5,z6])],[(0,[z1,z2,z3,z205,z368,z6]),(0,[z1,z199,z485,z3,z5,z6]),(0,[z571,z2,z3,z4,z577,z6])],[(0,[z1,z2,z748,z4,z5,z6]),(0,[z1,z2,z453,z4,z457,z6]),(0,[z1,z2,z3,z5,z6,z1483]),(0,[z1,z2,z3,z1576,z5,z6])],[],[(0,[z1,z2,z3,z5,z6,z765]),(0,[z1,z2,z3,z4,z1632,z6])]],
   [[(0,[z1,z2,z3,z4,z757,z6]),(0,[z1,z2,z3,z27,z100,z6]),(0,[z2,z3,z4,z5,z267,z29]),(0,[z1,z2,z3,z34,z342,z6]),(0,[z31,z1,z2,z3,z458,z6]),(0,[z31,z1,z2,z3,z1220,z6])],[(0,[z531,z2,z3,z4,z5,z29]),(0,[z1,z1269,z2,z3,z4,z5]),(0,[z31,z451,z2,z3,z5,z6]),(0,[z31,z1,z574,z3,z5,z6]),(0,[z572,z2,z3,z575,z5,z6])],[(0,[z183,z1,z2,z28,z5,z184]),(0,[z319,z1,z36,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1347])],[(0,[z1,z2,z3,z4,z19,z25]),(0,[z1,z2,z3,z333,z4,z5]),(0,[z31,z1,z2,z3,z5,z1488]),(0,[z1,z2,z3,z5,z6,z1560])],[(0,[z1,z2,z3,z1281,z5,z6])],[(0,[z89,z2,z3,z4,z5,z29]),(0,[z1,z2,z3,z4,z264,z196]),(0,[z1,z2,z3,z1162,z5,z6])],[(0,[z1,z2,z3,z27,z6,z305])],[(0,[z115,z1,z2,z110,z4,z6]),(0,[z1042,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z1690,z5,z6])],[(0,[z1,z2,z3,z1160,z5,z6]),(0,[z1,z2,z3,z5,z6,z1385])],[(0,[z1,z2,z3,z4,z5,z1005]),(0,[z1,z2,z3,z4,z5,z1006]),(0,[z1,z2,z3,z576,z578,z6])],[(0,[z1,z2,z3,z34,z98,z6]),(0,[z1,z2,z3,z659,z5,z192])],[(0,[z31,z1,z2,z3,z344,z6]),(0,[z452,z2,z3,z5,z6,z33]),(0,[z1,z2,z3,z5,z6,z516]),(0,[z1,z2,z3,z5,z6,z1550])],[(0,[z1,z2,z3,z28,z100,z6]),(0,[z1,z1053,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z30,z479]),(0,[z181,z1,z2,z4,z1552,z6])],[(0,[z1,z2,z3,z5,z23,z33]),(0,[z64,z2,z3,z4,z5,z29]),(0,[z1,z2,z3,z5,z6,z1278]),(0,[z1,z2,z3,z4,z5,z1540]),(0,[z1,z1583,z3,z4,z5,z6])],[(0,[z1,z2,z3,z1226,z5,z6])],[(0,[z1,z2,z3,z845,z5,z6]),(0,[z1,z2,z238,z34,z5,z6]),(0,[z2,z3,z4,z1116,z166,z6]),(0,[z1,z2,z3,z1211,z5,z30]),(0,[z1,z2,z1240,z4,z5,z6]),(0,[z2,z3,z699,z706,z5,z6])]],
   [[(0,[z1,z306,z2,z3,z28,z30]),(0,[z1,z615,z3,z200,z5,z6])],[],[(0,[z1,z2,z3,z28,z6,z305]),(0,[z165,z2,z3,z240,z166,z6]),(0,[z1,z2,z3,z4,z5,z1245])],[(0,[z165,z181,z2,z3,z4,z29]),(0,[z2,z3,z4,z675,z5,z30]),(0,[z1,z2,z3,z1293,z5,z6]),(0,[z1,z2,z3,z1415,z5,z6]),(0,[z1,z2,z3,z4,z5,z1519])],[(0,[z1,z2,z3,z4,z5,z712]),(0,[z1,z2,z3,z4,z5,z1003]),(0,[z201,z1,z3,z635,z5,z6])],[(0,[z713,z1,z2,z3,z5,z6]),(0,[z1,z91,z3,z27,z5,z6]),(0,[z115,z2,z3,z4,z6,z29]),(0,[z451,z2,z32,z3,z5,z6])],[(0,[z1,z2,z3,z1064,z5,z6]),(0,[z1,z2,z3,z233,z5,z192]),(0,[z1525,z2,z3,z4,z5,z6]),(0,[z1581,z2,z3,z4,z5,z6])],[(0,[z111,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z1614,z5,z6])],[],[(0,[z1,z2,z226,z3,z5,z6]),(0,[z1,z2,z3,z240,z5,z244]),(0,[z1,z2,z3,z1271,z5,z6]),(0,[z181,z31,z1,z2,z109,z6])],[(0,[z115,z2,z3,z105,z4,z29]),(0,[z1,z2,z3,z1038,z5,z6]),(0,[z331,z1,z2,z4,z5,z184]),(0,[z1,z510,z3,z200,z5,z6])],[(0,[z1524,z2,z3,z4,z5,z6])],[(0,[z1,z2,z32,z3,z19,z6]),(0,[z1,z968,z2,z3,z4,z136]),(0,[z1335,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z1677,z5,z6])],[(0,[z531,z2,z3,z27,z5,z6]),(0,[z1,z2,z3,z4,z244,z196]),(0,[z1,z1523,z3,z4,z5,z6])],[(0,[z1,z2,z3,z5,z104,z906]),(0,[z1,z2,z3,z187,z6,z188]),(0,[z1,z2,z3,z576,z5,z29])],[(0,[z1,z2,z3,z1063,z5,z6])]],
   [[(0,[z1,z2,z3,z94,z100,z6]),(0,[z1,z2,z3,z4,z1291,z6])],[(0,[z1,z2,z3,z34,z5,z6]),(0,[z1,z91,z3,z28,z5,z6]),(0,[z1,z2,z3,z933,z5,z29]),(0,[z1,z2,z3,z4,z5,z1267]),(0,[z1,z2,z3,z1323,z5,z6]),(0,[z181,z1,z2,z4,z109,z6])],[(0,[z2,z3,z4,z1007,z5,z6]),(0,[z266,z1,z3,z4,z174,z6])],[(0,[z31,z1,z2,z32,z5,z29]),(0,[z1,z2,z3,z5,z6,z1616])],[(0,[z52,z2,z3,z4,z5,z29]),(0,[z1,z2,z1055,z4,z5,z6]),(0,[z571,z2,z3,z1036,z5,z6]),(0,[z1,z2,z3,z1657,z4,z5])],[(0,[z451,z2,z3,z1026,z5,z6]),(0,[z183,z31,z1,z2,z5,z184]),(0,[z183,z1,z573,z4,z5,z184])],[(0,[z1,z2,z141,z3,z5,z6]),(0,[z2,z106,z105,z4,z5,z29]),(0,[z165,z2,z3,z4,z5,z29]),(0,[z1,z2,z3,z1148,z5,z6]),(0,[z1,z1503,z2,z3,z5,z6]),(0,[z1,z2,z664,z204,z5,z6]),(0,[z1,z2,z3,z1590,z5,z6])],[(0,[z1,z2,z3,z27,z5,z264]),(0,[z308,z2,z3,z27,z5,z6]),(0,[z169,z2,z3,z279,z5,z29]),(0,[z1,z2,z3,z1195,z5,z29])],[(0,[z1096,z1,z2,z3,z5,z6]),(1,[z306,z2,z3,z4,z29])],[(0,[z1,z2,z3,z4,z5,z911]),(0,[z1,z2,z32,z3,z1528,z6])],[(0,[z2,z237,z4,z5,z6,z29]),(0,[z1,z2,z185,z3,z5,z516]),(0,[z1,z573,z3,z4,z578,z6]),(0,[z1,z1644,z3,z4,z5,z6])],[],[(0,[z1,z2,z1197,z3,z5,z6]),(0,[z1,z2,z3,z1290,z5,z6])],[(0,[z572,z2,z3,z4,z577,z6]),(0,[z183,z1,z2,z4,z5,z184])],[(0,[z40,z1,z36,z4,z5,z6]),(0,[z1,z306,z2,z3,z254,z4]),(0,[z1,z173,z3,z34,z38,z6]),(0,[z655,z1,z2,z5,z6,z184])],[(0,[z0,z26,z3,z4,z5,z25]),(0,[z1,z2,z3,z1279,z5,z6]),(0,[z1,z2,z3,z5,z6,z1371]),(0,[z1,z2,z3,z4,z1501,z6])]],
   [[],[(0,[z1,z90,z3,z94,z5,z6]),(0,[z31,z1,z2,z3,z1221,z6])],[(0,[z1,z2,z3,z761,z5,z6]),(0,[z655,z1,z2,z3,z5,z30]),(0,[z452,z2,z3,z34,z5,z6]),(0,[z1,z2,z3,z209,z5,z33])],[(0,[z1,z2,z3,z929,z5,z6]),(0,[z1,z2,z3,z28,z5,z264]),(0,[z1411,z1,z2,z3,z5,z6])],[(0,[z1,z2,z3,z938,z5,z30]),(0,[z1,z2,z3,z34,z5,z408])],[(0,[z1,z2,z3,z4,z718,z6]),(0,[z1,z2,z3,z34,z19,z6]),(0,[z1,z91,z3,z94,z5,z6]),(0,[z1,z91,z3,z4,z98,z6]),(0,[z1,z2,z3,z28,z5,z29]),(0,[z2,z3,z667,z27,z5,z6]),(0,[z1,z2,z3,z1256,z333,z5]),(0,[z1,z2,z3,z1314,z5,z6]),(0,[z1,z2,z1453,z454,z5,z6]),(0,[z1,z2,z3,z1609,z5,z6])],[(0,[z1,z2,z3,z296,z5,z30]),(0,[z1,z2,z3,z4,z5,z1425]),(0,[z1,z2,z3,z1629,z5,z6])],[(0,[z1,z2,z3,z27,z5,z69]),(0,[z1,z2,z3,z4,z100,z6]),(0,[z1,z2,z3,z1085,z28,z6]),(0,[z508,z2,z32,z3,z5,z29])],[(0,[z1,z2,z3,z847,z4,z5]),(0,[z1031,z1,z2,z3,z5,z6]),(0,[z1,z2,z238,z239,z5,z6]),(0,[z2,z3,z643,z4,z5,z30])],[],[(0,[z0,z26,z3,z5,z6,z33]),(0,[z1,z2,z3,z942,z5,z6]),(0,[z1,z2,z517,z3,z5,z518])],[],[],[(0,[z1,z2,z3,z17,z5,z29]),(0,[z1,z2,z3,z4,z6,z305]),(0,[z1,z2,z3,z1586,z5,z6])],[(0,[z89,z2,z3,z5,z29,z33]),(0,[z1544,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z342,z29]),(0,[z1,z2,z3,z6,z305,z303]),(0,[z1,z2,z1337,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z1056]),(0,[z1,z2,z32,z3,z5,z242]),(0,[z571,z2,z32,z3,z5,z6])],[],[(0,[z1,z9,z11,z4,z5,z6]),(0,[z1,z2,z3,z5,z30,z33]),(0,[z1,z2,z3,z1463,z5,z6]),(0,[z1,z2,z3,z5,z6,z1507])],[(0,[z1,z776,z2,z3,z5,z6]),(0,[z1,z2,z3,z28,z5,z69]),(0,[z1,z2,z3,z259,z5,z262]),(0,[z331,z1,z2,z3,z1272,z5]),(0,[z1,z2,z3,z5,z6,z1330]),(0,[z1,z2,z3,z4,z1552,z6])],[(0,[z1,z894,z3,z4,z5,z6]),(0,[z2,z105,z4,z5,z286,z29]),(0,[z167,z483,z2,z3,z5,z6])],[(0,[z165,z2,z3,z4,z166,z242]),(0,[z1,z2,z3,z4,z1338,z6])],[(0,[z1,z2,z3,z5,z6,z1636])],[(0,[z1,z2,z3,z787,z5,z6]),(0,[z412,z2,z3,z4,z5,z29]),(0,[z2,z3,z4,z5,z29,z684]),(0,[z331,z31,z1,z2,z3,z5])],[(0,[z1,z2,z3,z984,z5,z6]),(0,[z1,z988,z3,z4,z5,z6]),(0,[z520,z2,z3,z28,z5,z6]),(0,[z1,z2,z3,z5,z242,z33]),(0,[z1,z2,z3,z34,z1341,z6])],[(0,[z1,z2,z11,z4,z5,z23]),(0,[z1,z2,z3,z94,z5,z29]),(0,[z1,z2,z3,z4,z98,z29]),(0,[z2,z3,z4,z118,z5,z29]),(0,[z1,z1126,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z1189,z6]),(0,[z1,z2,z453,z4,z5,z30]),(0,[z1,z2,z3,z34,z5,z1170]),(0,[z1,z2,z3,z4,z5,z1424])],[(0,[z8,z9,z3,z27,z5,z6]),(0,[z1,z2,z3,z849,z5,z6]),(0,[z1,z2,z3,z239,z5,z6]),(0,[z152,z2,z3,z28,z5,z220]),(0,[z1,z2,z3,z4,z1273,z6]),(0,[z1,z197,z2,z3,z450,z4]),(0,[z1,z2,z3,z4,z5,z1578])],[(0,[z1,z2,z3,z4,z869,z6]),(0,[z1,z306,z2,z3,z304,z6])],[(0,[z1,z91,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z801]),(0,[z1,z2,z32,z3,z5,z104]),(0,[z179,z1,z2,z3,z5,z29]),(0,[z1,z2,z3,z4,z1188,z29]),(0,[z1,z2,z3,z325,z5,z30]),(0,[z655,z1,z2,z517,z5,z6]),(0,[z1,z2,z32,z3,z577,z6])],[],[(0,[z1,z2,z3,z990,z5,z6]),(0,[z1,z2,z3,z27,z30,z305]),(0,[z1,z1016,z2,z3,z5,z6]),(0,[z1137,z1,z2,z3,z5,z6])],[(0,[z119,z2,z3,z4,z5,z29]),(0,[z1,z2,z3,z1045,z4,z6]),(0,[z1,z2,z3,z5,z6,z1147]),(0,[z1,z2,z3,z1177,z5,z6]),(0,[z1,z2,z3,z4,z5,z1223])]],
   [[(0,[z1,z2,z3,z4,z370,z30]),(0,[z1,z573,z3,z576,z5,z6])],[(0,[z1,z2,z3,z4,z71,z838]),(0,[z1,z2,z3,z385,z5,z33])],[(0,[z1,z2,z226,z105,z5,z6]),(0,[z1400,z1,z2,z3,z5,z6]),(0,[z1,z2,z4,z5,z1552,z6])],[(0,[z2,z3,z4,z5,z912,z29]),(0,[z1,z2,z3,z5,z262,z1138]),(0,[z1,z2,z3,z5,z29,z1190]),(0,[z35,z483,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z1263,z5]),(0,[z1,z2,z3,z5,z6,z1477])],[(0,[z1,z888,z3,z4,z5,z6])],[(0,[z1,z2,z3,z707,z5,z6]),(0,[z1,z2,z3,z128,z5,z136]),(0,[z1,z2,z3,z1205,z4,z5]),(0,[z1,z2,z3,z304,z5,z303]),(0,[z1,z2,z32,z453,z5,z6]),(0,[z1,z197,z2,z3,z198,z706])],[(0,[z1,z2,z1105,z4,z5,z6])],[(0,[z2,z26,z3,z27,z5,z29]),(0,[z31,z1,z90,z3,z5,z6]),(0,[z1,z2,z3,z5,z6,z565]),(0,[z1,z2,z3,z1635,z5,z6])],[(0,[z1,z1109,z3,z4,z5,z6]),(0,[z1,z531,z2,z4,z109,z6]),(0,[z1,z2,z3,z1646,z205,z6])],[(0,[z1,z2,z3,z455,z5,z6])],[(0,[z1,z916,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z1489])],[(0,[z1,z2,z3,z5,z6,z981]),(0,[z1,z573,z3,z27,z5,z6]),(0,[z644,z2,z3,z28,z5,z6]),(0,[z1,z2,z3,z4,z1340,z6]),(0,[z1,z2,z3,z4,z1356,z6]),(0,[z1,z2,z3,z1448,z5,z6])],[(0,[z1,z2,z3,z1666,z5,z6])],[(0,[z31,z1,z2,z3,z5,z25]),(0,[z1,z236,z3,z27,z5,z6])],[(0,[z1,z2,z226,z92,z5,z6]),(0,[z152,z2,z3,z28,z5,z222]),(0,[z1,z2,z3,z4,z5,z264]),(0,[z1,z2,z3,z659,z5,z33])],[(0,[z165,z2,z3,z5,z29,z33]),(0,[z1,z173,z3,z4,z1387,z6])]],
   [[(0,[z115,z1,z2,z237,z4,z6]),(0,[z1,z199,z3,z605,z5,z6])],[(0,[z0,z26,z3,z34,z5,z6]),(0,[z1,z2,z3,z1194,z5,z6]),(0,[z1,z2,z3,z4,z30,z939]),(0,[z1,z2,z3,z425,z368,z6]),(0,[z1,z2,z3,z5,z6,z1640])],[(0,[z1,z235,z3,z4,z168,z6]),(0,[z1,z2,z3,z1262,z5,z6])],[(0,[z2,z26,z3,z28,z5,z29]),(0,[z493,z1,z2,z3,z5,z30]),(0,[z1,z2,z3,z600,z5,z6])],[(0,[z31,z1,z91,z3,z5,z6]),(0,[z918,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z1630,z5,z6])],[(0,[z1,z889,z3,z4,z5,z6]),(0,[z152,z2,z3,z5,z6,z652]),(0,[z1,z2,z3,z240,z5,z29]),(0,[z1,z2,z3,z1417,z5,z6]),(0,[z1,z2,z3,z5,z6,z1563]),(0,[z1,z2,z3,z1612,z5,z6])],[(0,[z1,z2,z3,z63,z5,z69]),(0,[z1,z9,z3,z4,z342,z6]),(0,[z1,z2,z3,z1627,z5,z6])],[(0,[z1,z2,z3,z1049,z5,z6]),(0,[z1,z573,z3,z28,z5,z6])],[(0,[z1,z2,z3,z924,z28,z6]),(0,[z1,z2,z3,z1404,z5,z6])],[(0,[z1,z236,z3,z28,z5,z6]),(0,[z493,z1,z2,z3,z5,z492])],[(0,[z115,z1,z2,z32,z3,z6]),(0,[z1,z2,z3,z233,z5,z33]),(0,[z452,z2,z3,z455,z5,z6])],[],[(0,[z1,z235,z3,z5,z6,z33]),(0,[z452,z2,z3,z1448,z5,z6])],[(0,[z111,z1,z2,z3,z5,z30]),(0,[z1,z2,z32,z3,z5,z134]),(0,[z1,z2,z3,z5,z162,z33]),(0,[z31,z484,z2,z3,z5,z29])],[(0,[z1,z2,z3,z4,z5,z69])],[(0,[z1,z2,z3,z856,z5,z6]),(0,[z1,z2,z226,z3,z5,z30]),(0,[z1497,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z1154,z5,z6]),(0,[z1,z2,z3,z279,z5,z29])],[(0,[z2,z3,z4,z67,z5,z29]),(0,[z572,z2,z32,z3,z5,z6]),(1,[z1,z2,z3,z1674,z4]),(0,[z1,z2,z3,z1674,z4,z195])],[(0,[z35,z2,z3,z4,z5,z244]),(0,[z1,z199,z3,z661,z5,z6]),(0,[z1,z2,z3,z1384,z5,z6])],[(0,[z1,z2,z3,z1693,z5,z6])],[(0,[z1,z2,z3,z4,z19,z29]),(0,[z1,z2,z3,z4,z5,z1009]),(0,[z1165,z1,z2,z3,z5,z6]),(0,[z31,z1,z1493,z3,z5,z6])],[(0,[z1,z2,z237,z4,z168,z6]),(0,[z1,z2,z3,z415,z174,z6]),(0,[z31,z1,z2,z607,z5,z6])],[(0,[z1,z2,z3,z835,z5,z6]),(0,[z1,z90,z3,z96,z5,z6]),(0,[z1,z2,z3,z5,z6,z1046]),(0,[z1086,z1,z2,z3,z5,z6])],[(0,[z1,z2,z3,z27,z5,z136]),(0,[z624,z2,z3,z28,z5,z6]),(0,[z1,z2,z3,z34,z5,z30]),(0,[z181,z1,z2,z4,z109,z30])],[(0,[z1,z2,z3,z4,z5,z956]),(0,[z2,z363,z3,z4,z5,z29]),(0,[z1,z2,z3,z1427,z5,z6]),(0,[z1,z2,z3,z1589,z5,z6])],[(0,[z1,z2,z3,z205,z488,z6])],[(0,[z1,z91,z3,z96,z5,z6]),(0,[z1,z235,z32,z3,z5,z6]),(0,[z1,z197,z2,z3,z4,z244]),(0,[z306,z2,z3,z4,z5,z29])],[],[(0,[z1,z26,z11,z4,z5,z6]),(0,[z1,z2,z741,z4,z5,z6]),(0,[z31,z1,z2,z3,z117,z6]),(0,[z1,z2,z3,z4,z195,z305])],[(0,[z1,z2,z3,z113,z5,z6]),(0,[z89,z2,z294,z4,z5,z6]),(0,[z1,z2,z3,z27,z5,z162]),(0,[z165,z2,z3,z4,z1116,z6]),(0,[z183,z1,z2,z3,z5,z516])],[(0,[z1,z2,z753,z4,z5,z6]),(0,[z451,z2,z3,z4,z5,z176]),(0,[z1,z2,z3,z619,z5,z33])],[(0,[z1,z2,z3,z1091,z5,z6]),(0,[z1,z2,z237,z5,z6,z33]),(0,[z1,z2,z32,z3,z1521,z6])]],
   [[(0,[z133,z2,z3,z4,z5,z29])],[],[(0,[z1,z236,z238,z4,z5,z6]),(0,[z31,z1,z2,z3,z5,z244]),(0,[z165,z2,z3,z4,z5,z1117]),(0,[z1,z177,z185,z36,z4,z5])],[(0,[z1,z2,z32,z3,z5,z102]),(0,[z1,z2,z3,z28,z5,z136]),(0,[z1,z2,z3,z231,z5,z303]),(0,[z1,z2,z3,z1241,z5,z6]),(0,[z571,z2,z3,z4,z578,z6])],[(0,[z170,z1,z1240,z4,z5,z6]),(0,[z1,z2,z453,z5,z6,z33])],[(0,[z1,z2,z3,z5,z71,z836]),(0,[z1,z2,z3,z4,z30,z305])],[(0,[z1,z235,z3,z4,z5,z244])],[(0,[z1,z2,z3,z5,z102,z872]),(0,[z331,z1,z2,z3,z27,z5]),(0,[z1,z2,z3,z546,z5,z6])],[(0,[z8,z2,z3,z4,z5,z23]),(0,[z1,z795,z2,z3,z4,z6]),(0,[z235,z3,z4,z5,z6,z29]),(0,[z2,z32,z3,z168,z5,z29])],[(0,[z1,z2,z3,z61,z5,z29]),(0,[z1,z2,z3,z28,z5,z162]),(0,[z451,z2,z3,z27,z5,z6]),(0,[z1212,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z1555,z5,z6])],[],[(0,[z1,z2,z3,z193,z5,z192]),(0,[z1,z2,z3,z5,z29,z681]),(0,[z1604,z1,z3,z4,z5,z6])],[(0,[z1,z2,z759,z4,z5,z6]),(0,[z1,z90,z3,z4,z5,z104]),(0,[z1,z2,z3,z659,z5,z6]),(0,[z35,z306,z2,z3,z4,z6]),(0,[z1,z2,z32,z3,z368,z6])],[(0,[z2,z3,z57,z4,z5,z29]),(0,[z1,z2,z3,z4,z100,z30]),(0,[z1,z2,z3,z450,z5,z33])],[(0,[z2,z26,z3,z4,z5,z29]),(0,[z1,z2,z3,z96,z5,z29]),(0,[z2,z32,z3,z105,z5,z29]),(0,[z1,z2,z3,z126,z5,z136]),(0,[z1,z2,z3,z27,z458,z6]),(0,[z2,z3,z5,z29,z652,z192]),(0,[z1,z2,z1405,z3,z5,z6])],[(0,[z1,z2,z3,z957,z5,z6]),(0,[z1,z2,z1453,z3,z5,z6]),(0,[z1,z2,z185,z469,z4,z5])]],
   [[(0,[z1,z2,z3,z5,z6,z842]),(0,[z1,z2,z32,z390,z5,z6]),(0,[z31,z571,z2,z3,z5,z6])],[(0,[z772,z1,z2,z3,z5,z6]),(0,[z1,z510,z353,z3,z5,z6])],[(0,[z1,z2,z3,z1019,z5,z6]),(0,[z1,z2,z3,z27,z6,z1044]),(0,[z1,z2,z3,z456,z5,z29]),(0,[z1,z573,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z710,z6])],[(0,[z1,z236,z3,z4,z5,z6]),(0,[z1,z2,z32,z389,z5,z6]),(0,[z1511,z1,z2,z3,z5,z6]),(0,[z700,z2,z3,z5,z6,z33])],[(0,[z1,z2,z3,z806,z5,z6]),(0,[z1,z2,z3,z873,z5,z6]),(0,[z1,z2,z3,z919,z4,z6]),(0,[z1,z2,z3,z1061,z5,z6]),(0,[z451,z2,z3,z28,z5,z6]),(0,[z1,z235,z110,z3,z4,z6]),(0,[z165,z2,z32,z3,z166,z6]),(0,[z1,z2,z3,z304,z5,z33])],[(0,[z1,z197,z235,z3,z4,z6]),(0,[z1,z1184,z3,z4,z5,z6]),(0,[z1,z2,z3,z1446,z5,z6])],[(0,[z1,z2,z3,z61,z5,z69]),(0,[z1,z2,z3,z1153,z5,z6]),(0,[z175,z1,z3,z4,z5,z1458])],[(0,[z1,z2,z3,z4,z868,z6]),(0,[z1,z2,z3,z4,z5,z947]),(0,[z1,z2,z3,z4,z5,z955]),(0,[z1,z2,z3,z233,z5,z6]),(0,[z165,z235,z3,z4,z5,z29]),(0,[z1,z2,z3,z5,z6,z1114]),(0,[z336,z2,z3,z4,z5,z29]),(0,[z1,z2,z3,z5,z30,z1170])],[(0,[z1,z2,z3,z789,z5,z6]),(0,[z1,z2,z3,z946,z5,z6]),(0,[z1,z2,z3,z5,z6,z1182]),(0,[z1,z2,z3,z4,z1292,z6])],[(0,[z1,z3,z4,z5,z6,z932]),(0,[z1,z2,z3,z28,z458,z6]),(0,[z1,z2,z3,z287,z5,z192]),(0,[z1,z2,z1451,z3,z5,z6]),(0,[z1509,z1,z2,z3,z5,z6]),(0,[z1,z653,z3,z5,z6,z384])],[(0,[z1,z2,z3,z4,z21,z25]),(0,[z1,z2,z3,z1548,z5,z6])],[(0,[z1,z2,z185,z4,z5,z362])],[],[(0,[z1,z2,z3,z841,z5,z6]),(0,[z139,z1,z2,z226,z5,z6]),(0,[z31,z1,z235,z3,z5,z6]),(0,[z1,z2,z3,z1142,z5,z262]),(0,[z1,z988,z3,z4,z5,z30])],[(0,[z1,z2,z3,z788,z5,z6])]],
   [[(0,[z0,z26,z3,z4,z5,z29]),(0,[z2,z3,z4,z5,z771,z29]),(0,[z1,z2,z3,z4,z876,z6]),(0,[z1,z2,z3,z953,z5,z6]),(0,[z1,z1050,z2,z3,z5,z6]),(0,[z1,z2,z3,z239,z5,z30])],[(0,[z165,z2,z3,z4,z166,z244]),(0,[z1,z306,z2,z3,z304,z30])],[(0,[z31,z1,z2,z11,z5,z6]),(0,[z1,z2,z13,z4,z21,z6])],[(0,[z660,z2,z3,z4,z5,z29])],[(0,[z1,z2,z3,z17,z19,z6]),(0,[z1,z2,z3,z4,z577,z29]),(0,[z1,z2,z3,z990,z5,z30])],[(0,[z1,z2,z3,z5,z25,z33]),(0,[z1,z2,z3,z34,z368,z6]),(0,[z31,z1,z866,z3,z5,z6]),(0,[z1,z2,z3,z706,z5,z6])],[(0,[z1,z2,z237,z34,z5,z6])],[(0,[z1,z941,z2,z3,z5,z6]),(0,[z980,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z1169,z5,z6]),(0,[z1,z2,z3,z5,z29,z1183]),(0,[z1,z2,z3,z514,z6,z206])],[(0,[z1,z2,z3,z507,z5,z6]),(0,[z169,z2,z3,z280,z5,z29]),(0,[z147,z1,z2,z4,z5,z301]),(0,[z1,z2,z3,z1472,z5,z6]),(0,[z508,z2,z141,z3,z5,z6])],[(0,[z767,z26,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1004]),(0,[z2,z3,z659,z28,z5,z6]),(0,[z165,z31,z2,z3,z166,z6]),(0,[z1,z2,z3,z1181,z5,z29]),(0,[z571,z2,z3,z576,z5,z6])],[(0,[z1,z2,z3,z920,z4,z6]),(0,[z1,z2,z3,z1132,z5,z6]),(0,[z1,z2,z3,z5,z29,z516]),(0,[z1,z2,z3,z584,z5,z30])],[(0,[z1,z901,z3,z4,z5,z6]),(0,[z165,z2,z237,z4,z5,z29]),(0,[z1,z2,z453,z34,z5,z6])],[(0,[z2,z3,z27,z496,z5,z6]),(0,[z2,z3,z699,z1048,z5,z6])],[(0,[z1,z952,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z136]),(0,[z2,z3,z34,z168,z5,z29]),(0,[z1,z2,z3,z1464,z5,z6])],[(0,[z143,z1,z2,z4,z109,z6]),(0,[z2,z691,z3,z4,z5,z29]),(0,[z1,z2,z3,z1299,z5,z6]),(0,[z1653,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z32,z3,z5,z262]),(0,[z2,z32,z3,z5,z30,z29])],[(0,[z88,z2,z32,z105,z5,z6]),(0,[z1,z2,z3,z1235,z5,z6])],[(0,[z1,z2,z3,z34,z370,z6])],[(0,[z515,z1,z2,z3,z5,z516]),(0,[z1,z2,z185,z5,z186,z33]),(0,[z1,z2,z3,z1676,z5,z6])],[(0,[z1,z2,z32,z3,z21,z6]),(0,[z1,z2,z3,z4,z6,z838]),(0,[z129,z2,z3,z4,z5,z29]),(0,[z1,z2,z3,z4,z5,z162]),(0,[z1,z2,z3,z27,z5,z242]),(0,[z571,z2,z3,z27,z5,z6]),(0,[z1,z2,z3,z1297,z5,z6]),(0,[z572,z2,z3,z4,z578,z6])],[(0,[z2,z3,z4,z168,z109,z29]),(0,[z1,z2,z3,z5,z6,z1208]),(0,[z1,z2,z3,z576,z577,z6]),(0,[z655,z1,z2,z185,z5,z6])],[(0,[z1094,z1,z2,z3,z5,z6])],[(0,[z1,z2,z3,z34,z5,z164]),(0,[z1,z2,z3,z4,z1116,z6])],[(0,[z1,z2,z3,z240,z5,z6]),(0,[z2,z3,z4,z5,z29,z614])],[(0,[z31,z1,z2,z3,z578,z6])],[(0,[z1,z2,z1121,z3,z4,z6]),(0,[z1,z2,z110,z257,z4,z6])],[(0,[z1,z2,z3,z4,z5,z1058]),(0,[z1,z2,z517,z3,z5,z30]),(0,[z700,z2,z3,z34,z5,z6])],[(0,[z1,z2,z32,z11,z5,z6]),(0,[z1,z2,z3,z1106,z5,z6]),(0,[z1,z2,z3,z4,z5,z1117])],[(0,[z1,z2,z3,z755,z5,z6]),(0,[z285,z2,z105,z4,z5,z29]),(0,[z1,z2,z3,z205,z6,z228]),(0,[z31,z1491,z2,z3,z5,z6]),(0,[z1,z2,z3,z205,z6,z206])],[(0,[z1,z2,z3,z881,z5,z102]),(0,[z1,z2,z3,z1115,z5,z6]),(0,[z331,z1,z3,z4,z5,z176]),(0,[z1,z2,z185,z600,z5,z186]),(0,[z1689,z1,z2,z3,z5,z6])],[(0,[z1,z2,z3,z897,z5,z6]),(0,[z1,z2,z3,z5,z6,z969]),(0,[z1269,z2,z3,z36,z4,z5]),(1,[z1,z2,z4,z5,z1615])]],
   [[(0,[z451,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z27,z577,z6]),(0,[z1,z2,z3,z28,z5,z242]),(0,[z571,z2,z3,z28,z5,z6]),(0,[z1,z2,z3,z416,z5,z6]),(0,[z1,z2,z3,z1512,z5,z6])],[],[(0,[z1,z2,z3,z15,z5,z25]),(0,[z1,z874,z3,z4,z5,z6]),(0,[z1,z2,z1087,z3,z5,z6]),(0,[z1,z306,z2,z3,z4,z244]),(0,[z1,z2,z3,z260,z5,z30]),(0,[z2,z3,z667,z4,z5,z30]),(0,[z1,z615,z3,z4,z38,z6])],[(0,[z1,z90,z3,z4,z5,z102]),(0,[z1,z2,z3,z304,z5,z6]),(0,[z1,z2,z3,z5,z6,z1192]),(0,[z1,z2,z3,z1214,z5,z6]),(0,[z1,z2,z32,z638,z5,z6])],[(0,[z1,z2,z3,z1041,z5,z6]),(0,[z1,z2,z3,z1408,z5,z6])],[(0,[z2,z110,z105,z4,z5,z29]),(0,[z1,z2,z3,z4,z458,z6]),(0,[z1,z2,z3,z5,z6,z1406])],[(0,[z31,z1,z2,z3,z333,z5]),(0,[z1,z1553,z3,z4,z5,z6])],[(0,[z2,z26,z3,z5,z29,z33])],[(0,[z1,z2,z3,z4,z5,z813]),(0,[z8,z292,z3,z4,z5,z6]),(0,[z306,z2,z3,z4,z6,z29]),(0,[z1,z2,z3,z4,z5,z1488])],[(0,[z1,z2,z13,z15,z5,z6]),(0,[z1,z2,z3,z4,z6,z1044]),(0,[z1,z2,z1517,z3,z5,z6])],[(0,[z1,z2,z3,z4,z5,z719]),(0,[z1,z171,z3,z45,z5,z6]),(0,[z1,z173,z3,z38,z6,z33])],[(0,[z1,z2,z1001,z4,z5,z6]),(0,[z1,z2,z3,z1474,z5,z6]),(0,[z1,z2,z3,z575,z5,z6])],[(0,[z1,z2,z3,z28,z5,z104]),(0,[z1,z2,z3,z28,z577,z6]),(0,[z2,z3,z4,z5,z1117,z29]),(0,[z1,z177,z453,z4,z5,z6])],[(0,[z1,z173,z3,z416,z38,z6])],[(0,[z483,z2,z92,z3,z5,z6]),(0,[z1,z2,z3,z259,z5,z6]),(0,[z31,z1,z2,z3,z5,z29]),(0,[z1,z2,z3,z1539,z5,z6])],[(0,[z1,z2,z998,z3,z5,z6]),(0,[z1,z2,z3,z28,z6,z923]),(0,[z1,z2,z237,z239,z5,z6]),(0,[z1,z2,z3,z1176,z5,z29]),(0,[z588,z2,z3,z4,z5,z29])]],
   [[(0,[z1,z2,z3,z1025,z5,z6]),(0,[z2,z3,z27,z5,z6,z614]),(0,[z1,z2,z3,z4,z5,z1397]),(0,[z1,z2,z454,z4,z457,z6]),(0,[z1,z2,z3,z1549,z5,z6])],[(0,[z1,z2,z3,z1193,z5,z6])],[(0,[z1,z235,z3,z4,z5,z29])],[(0,[z89,z2,z3,z4,z5,z102]),(0,[z1,z2,z3,z113,z5,z30]),(0,[z655,z1,z2,z3,z5,z29])],[(0,[z1,z2,z3,z4,z1528,z6])],[(0,[z1,z2,z3,z4,z5,z831]),(0,[z331,z170,z1,z36,z4,z5])],[(0,[z1,z2,z3,z834,z5,z6]),(0,[z1,z2,z3,z5,z6,z1072]),(0,[z452,z2,z3,z4,z458,z6])],[(0,[z2,z42,z3,z4,z5,z29]),(0,[z1,z2,z3,z5,z29,z652]),(0,[z1,z2,z3,z296,z5,z29]),(0,[z331,z1,z2,z3,z34,z5]),(0,[z452,z2,z454,z4,z5,z6])],[(0,[z1,z1185,z3,z4,z5,z29])],[(0,[z1,z2,z3,z5,z6,z192]),(0,[z1,z2,z3,z333,z28,z5]),(0,[z1,z2,z3,z5,z1502,z6]),(0,[z1,z2,z3,z1646,z4,z6])],[(0,[z572,z2,z3,z576,z5,z6])],[(0,[z1,z2,z3,z4,z5,z892]),(0,[z579,z2,z3,z4,z5,z29]),(0,[z1,z411,z3,z4,z38,z6]),(0,[z1,z1365,z2,z3,z5,z6]),(0,[z1419,z2,z3,z4,z5,z6]),(0,[z1,z2,z1430,z4,z5,z6]),(0,[z660,z2,z3,z233,z5,z6])],[(0,[z1,z2,z3,z4,z29,z305]),(0,[z644,z2,z3,z4,z5,z30]),(0,[z170,z1,z323,z36,z5,z6]),(0,[z1,z2,z3,z4,z5,z1316]),(0,[z1,z2,z3,z5,z1566,z6])],[(0,[z1,z2,z11,z4,z5,z25]),(0,[z1,z2,z32,z237,z5,z6]),(0,[z1,z2,z3,z546,z5,z30]),(0,[z1,z2,z3,z4,z5,z1358])],[(0,[z484,z2,z3,z28,z5,z6]),(0,[z1,z2,z1175,z4,z5,z6]),(0,[z1,z795,z2,z3,z4,z30])],[(0,[z31,z1,z2,z13,z5,z6]),(0,[z1212,z1,z2,z3,z5,z30]),(0,[z1,z2,z3,z5,z6,z1465]),(0,[z31,z1,z2,z648,z5,z6])]],
   [[(0,[z814,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z94,z5,z104]),(0,[z1,z2,z3,z4,z98,z104]),(0,[z375,z2,z3,z27,z5,z6]),(0,[z1,z2,z3,z379,z6,z206]),(0,[z1,z2,z1686,z3,z5,z6])],[(0,[z35,z2,z3,z4,z5,z71]),(0,[z1,z2,z3,z27,z5,z134]),(0,[z1,z2,z3,z966,z5,z136]),(0,[z1,z2,z32,z454,z5,z6])],[(0,[z1,z2,z3,z659,z5,z30]),(0,[z508,z2,z3,z4,z5,z29])],[(0,[z1,z2,z3,z796,z5,z6]),(0,[z1,z199,z3,z200,z5,z29]),(0,[z1,z2,z453,z455,z5,z6])],[(0,[z1,z2,z3,z4,z368,z29]),(0,[z1,z2,z3,z5,z29,z1180]),(0,[z1,z2,z3,z340,z344,z6]),(0,[z1325,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z1505,z6]),(0,[z2,z3,z699,z4,z271,z5])],[(0,[z572,z2,z3,z27,z5,z6]),(0,[z1,z2,z237,z4,z5,z29]),(0,[z175,z1,z3,z4,z5,z299]),(0,[z1,z2,z3,z325,z333,z5]),(0,[z1,z2,z3,z456,z5,z6])],[(0,[z1,z2,z3,z4,z935,z29]),(0,[z1,z2,z3,z1469,z5,z6])],[(0,[z1,z2,z1111,z4,z5,z6]),(0,[z93,z483,z2,z3,z5,z6]),(0,[z1,z2,z32,z3,z5,z879])],[(0,[z1,z2,z11,z5,z6,z33]),(0,[z1,z2,z3,z5,z6,z836]),(0,[z2,z32,z3,z507,z5,z29]),(0,[z1,z573,z3,z4,z5,z30])],[(0,[z1,z2,z3,z5,z6,z1434])],[(0,[z1,z236,z3,z4,z5,z30]),(0,[z1,z2,z453,z4,z5,z29])],[(0,[z571,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z134,z945]),(0,[z1,z2,z3,z4,z5,z242]),(0,[z1,z2,z3,z333,z5,z33])],[(0,[z1,z2,z3,z117,z4,z30]),(0,[z1,z3,z4,z5,z1458,z176]),(0,[z1,z2,z3,z4,z1660,z6])],[(0,[z89,z2,z105,z4,z5,z29]),(0,[z1,z2,z3,z28,z5,z134]),(0,[z1,z2,z3,z5,z6,z303]),(0,[z1,z2,z3,z1320,z5,z6]),(0,[z1,z2,z1349,z4,z5,z6])],[(0,[z1,z2,z3,z233,z5,z30]),(0,[z655,z1,z2,z5,z6,z504])],[(0,[z1,z2,z3,z34,z100,z6]),(0,[z31,z1,z1498,z3,z5,z6])]],
   [[],[(0,[z31,z1,z2,z3,z5,z71]),(0,[z572,z2,z3,z28,z5,z6]),(0,[z1,z2,z3,z280,z5,z29]),(0,[z1,z2,z3,z1595,z5,z6]),(0,[z1,z2,z3,z1660,z6,z33])],[(0,[z1,z2,z13,z27,z5,z6]),(0,[z1,z2,z3,z5,z6,z864]),(0,[z1,z306,z2,z3,z4,z196])],[(0,[z1,z2,z3,z1447,z5,z6])],[(0,[z1,z2,z3,z4,z898,z6]),(0,[z152,z2,z3,z28,z5,z30]),(0,[z1,z2,z1073,z3,z5,z6]),(0,[z1377,z2,z3,z4,z5,z6]),(0,[z31,z1,z2,z663,z5,z6])],[(0,[z1270,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z1510,z5,z6])],[(0,[z2,z3,z113,z105,z5,z29]),(0,[z1,z2,z3,z5,z29,z565]),(0,[z84,z1,z3,z4,z5,z299]),(0,[z1,z2,z3,z4,z1221,z6]),(0,[z452,z2,z3,z456,z5,z6]),(0,[z1,z2,z3,z5,z6,z1593])],[(0,[z1,z2,z3,z4,z5,z104]),(0,[z1,z2,z3,z5,z6,z479]),(0,[z1,z2,z3,z4,z577,z6])],[(0,[z1,z2,z3,z98,z6,z33]),(0,[z1,z2,z110,z237,z4,z6])],[(0,[z321,z26,z3,z4,z5,z6]),(0,[z1,z2,z3,z972,z5,z6])],[(0,[z1,z2,z3,z4,z6,z923]),(0,[z700,z2,z3,z4,z5,z29]),(0,[z1,z2,z3,z5,z30,z792]),(0,[z1232,z2,z3,z4,z5,z6])],[(0,[z1,z1149,z2,z3,z5,z6]),(0,[z1,z2,z1209,z3,z5,z6]),(0,[z1,z2,z3,z706,z5,z30])],[(0,[z1,z2,z3,z4,z5,z1643]),(0,[z1,z2,z3,z34,z5,z610])],[(0,[z1,z2,z3,z5,z136,z33]),(0,[z1,z2,z3,z1481,z5,z6])],[(0,[z1,z2,z13,z28,z5,z6]),(0,[z1,z2,z3,z507,z5,z30]),(0,[z31,z1218,z2,z3,z5,z6])],[]],
   [[(0,[z283,z26,z3,z4,z5,z6]),(0,[z2,z3,z4,z132,z5,z29]),(0,[z1,z2,z3,z34,z5,z220]),(0,[z165,z2,z3,z4,z6,z252]),(0,[z1,z1168,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z6,z1250]),(0,[z1,z2,z1380,z4,z5,z6])],[],[(0,[z1,z2,z3,z1416,z5,z6]),(0,[z1484,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z6,z599]),(0,[z1664,z1,z2,z3,z5,z6])],[(0,[z1,z2,z3,z791,z5,z6]),(0,[z1,z2,z3,z4,z1244,z6]),(0,[z1,z2,z3,z4,z1274,z6])],[(0,[z493,z1,z2,z3,z5,z29])],[(0,[z1,z2,z3,z198,z5,z492])],[],[(0,[z1,z2,z3,z5,z69,z815]),(0,[z651,z2,z3,z4,z5,z29])],[(0,[z1,z2,z3,z964,z5,z6])],[(0,[z2,z3,z28,z27,z5,z29]),(0,[z165,z2,z3,z27,z166,z6]),(0,[z1,z2,z3,z1441,z5,z6]),(0,[z1,z2,z3,z657,z6,z206])],[],[(0,[z1,z2,z722,z3,z5,z6]),(0,[z1,z2,z3,z1234,z5,z6]),(0,[z1,z2,z3,z5,z6,z1312])],[(0,[z1,z2,z3,z4,z21,z29]),(0,[z1,z1471,z2,z3,z5,z6]),(0,[z1,z2,z3,z1657,z5,z33]),(0,[z1,z2,z1658,z3,z5,z6])],[(0,[z1,z2,z3,z193,z5,z6]),(0,[z31,z1,z2,z365,z5,z6]),(0,[z1,z2,z3,z1623,z5,z6])],[(0,[z1,z306,z2,z3,z4,z29]),(0,[z1,z2,z3,z4,z1286,z6])],[(0,[z1,z2,z11,z34,z5,z6]),(0,[z1,z2,z3,z4,z1318,z6])]],
   [[(0,[z1,z2,z3,z27,z5,z244]),(0,[z2,z3,z4,z168,z5,z29]),(0,[z306,z2,z3,z4,z30,z29]),(0,[z1,z2,z3,z425,z5,z6])],[(0,[z1,z2,z754,z4,z5,z6]),(0,[z1,z2,z3,z5,z136,z965]),(0,[z1,z2,z3,z209,z5,z192]),(0,[z170,z1,z333,z36,z4,z5]),(0,[z1,z177,z573,z3,z4,z5])],[],[(0,[z169,z2,z3,z27,z5,z29]),(0,[z2,z3,z4,z174,z168,z29]),(0,[z1,z2,z1392,z4,z5,z6])],[(0,[z115,z1,z2,z3,z4,z30]),(0,[z1,z2,z3,z34,z5,z222]),(0,[z1,z2,z3,z4,z1355,z6]),(0,[z1,z2,z3,z1443,z5,z6]),(0,[z571,z2,z3,z4,z5,z186])],[(0,[z1,z2,z3,z4,z547,z196])],[(0,[z1,z2,z1174,z4,z5,z6]),(0,[z1,z2,z3,z416,z5,z30]),(0,[z451,z2,z3,z4,z5,z30]),(0,[z139,z484,z2,z3,z5,z6])],[(0,[z1,z2,z3,z94,z5,z102])],[(0,[z1,z2,z3,z4,z5,z134]),(0,[z88,z2,z3,z507,z5,z6]),(0,[z2,z3,z237,z4,z5,z29]),(0,[z183,z1,z2,z584,z5,z184]),(0,[z1,z2,z3,z5,z6,z1663])],[(0,[z1,z2,z982,z3,z5,z6]),(0,[z2,z3,z699,z27,z5,z6]),(0,[z1,z236,z237,z4,z5,z6]),(0,[z1,z2,z3,z304,z5,z30]),(0,[z1,z2,z3,z1173,z4,z5]),(0,[z1,z197,z2,z3,z1674,z4])],[(0,[z1,z2,z3,z5,z320,z33]),(0,[z1,z2,z32,z3,z342,z6])],[(0,[z1,z2,z238,z5,z6,z33]),(0,[z1,z2,z3,z4,z458,z30]),(0,[z1459,z1,z2,z3,z5,z6])],[(0,[z572,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z28,z5,z244]),(0,[z1,z2,z454,z4,z5,z30])],[(0,[z1,z2,z3,z4,z5,z728]),(0,[z89,z2,z3,z5,z29,z192]),(0,[z2,z3,z4,z5,z30,z595]),(0,[z1,z173,z3,z425,z38,z6])],[(0,[z1,z2,z3,z338,z342,z6]),(0,[z1,z2,z1393,z4,z5,z6]),(0,[z1,z2,z3,z5,z1401,z6])],[(0,[z1,z2,z3,z1036,z5,z6]),(0,[z169,z2,z3,z28,z5,z29]),(0,[z1,z2,z3,z583,z5,z30])]],
   [[(0,[z1,z2,z3,z4,z5,z812]),(0,[z1543,z1,z2,z3,z5,z6])],[(0,[z1,z2,z3,z5,z30,z192]),(0,[z165,z2,z3,z4,z5,z262]),(0,[z1,z2,z3,z575,z5,z30])],[(0,[z1,z2,z3,z777,z5,z6]),(0,[z8,z483,z2,z3,z5,z6]),(0,[z1,z2,z3,z480,z5,z6]),(0,[z1,z2,z3,z425,z6,z206])],[],[(0,[z1,z2,z32,z3,z98,z6]),(0,[z170,z1,z36,z27,z5,z6]),(0,[z1,z2,z3,z259,z5,z30]),(0,[z2,z32,z3,z699,z5,z6])],[(0,[z1,z2,z3,z96,z5,z104]),(0,[z2,z3,z699,z28,z5,z6]),(0,[z1,z2,z3,z34,z5,z232]),(0,[z1,z2,z3,z209,z5,z303]),(0,[z1,z2,z3,z5,z6,z1410]),(0,[z1,z2,z32,z637,z5,z6])],[(0,[z1,z2,z3,z34,z5,z69]),(0,[z1,z2,z3,z4,z344,z30]),(0,[z1,z2,z3,z5,z1206,z6]),(0,[z1,z1251,z2,z3,z5,z6]),(0,[z1,z2,z3,z605,z6,z206])],[(0,[z1,z2,z3,z891,z5,z6]),(0,[z179,z1,z2,z32,z5,z6]),(0,[z1,z2,z32,z3,z877,z6])],[(0,[z1,z483,z2,z3,z5,z6])],[(0,[z1,z2,z13,z4,z5,z6]),(0,[z1,z2,z3,z1142,z5,z6]),(0,[z1,z2,z3,z1171,z5,z30])],[(0,[z1,z235,z3,z240,z5,z6]),(0,[z1,z2,z664,z3,z5,z29]),(0,[z1,z2,z1409,z3,z5,z6]),(0,[z1,z2,z3,z4,z1521,z6]),(0,[z571,z2,z3,z4,z5,z184]),(0,[z493,z1,z2,z663,z5,z6])],[(0,[z1,z2,z3,z958,z5,z6]),(0,[z1,z2,z3,z1613,z5,z6])],[(0,[z283,z1,z3,z4,z5,z176])],[(0,[z1,z2,z3,z705,z5,z29]),(0,[z1,z2,z3,z1252,z4,z5]),(0,[z1,z2,z3,z4,z5,z1592])],[(0,[z1,z2,z3,z821,z5,z6]),(0,[z1,z573,z4,z5,z6,z184])],[(0,[z2,z3,z4,z282,z5,z29])]],
   [[(0,[z1,z90,z105,z4,z5,z6]),(0,[z1,z2,z3,z28,z5,z262]),(0,[z170,z1,z36,z28,z5,z6]),(0,[z1,z1492,z3,z4,z5,z6])],[(0,[z1,z2,z3,z744,z5,z6]),(0,[z1,z2,z3,z914,z5,z6]),(0,[z1,z2,z3,z1668,z5,z6])],[(1,[z2,z237,z4,z5,z29]),(0,[z1,z940,z2,z3,z4,z30])],[(0,[z1,z2,z3,z15,z5,z29]),(0,[z1,z1526,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z817]),(0,[z89,z2,z3,z233,z5,z29]),(0,[z483,z2,z3,z28,z5,z6]),(0,[z2,z275,z3,z4,z5,z29]),(0,[z1,z2,z3,z1295,z5,z6]),(0,[z1,z2,z3,z1302,z5,z6])],[(0,[z31,z1,z2,z3,z19,z6]),(0,[z1,z2,z238,z4,z5,z244]),(0,[z1,z2,z3,z5,z30,z303])],[(0,[z1,z2,z3,z837,z5,z6]),(0,[z1,z2,z3,z4,z5,z1438]),(0,[z1,z2,z3,z1639,z5,z6])],[],[(0,[z2,z3,z4,z5,z30,z29]),(0,[z1,z2,z3,z5,z29,z1182]),(0,[z1,z2,z32,z3,z5,z1518]),(0,[z1,z2,z3,z1531,z5,z6])],[(0,[z1,z3,z4,z5,z29,z932]),(0,[z1,z2,z3,z4,z1304,z6])],[(0,[z1,z2,z3,z5,z6,z921]),(0,[z1,z2,z3,z128,z5,z29]),(0,[z31,z1,z236,z3,z5,z6]),(0,[z1,z2,z3,z1657,z5,z6])],[(0,[z1,z2,z32,z3,z5,z6]),(0,[z1,z2,z3,z1626,z5,z6])],[(0,[z1,z2,z3,z17,z21,z6]),(0,[z1645,z1,z3,z34,z5,z6])],[(0,[z1,z2,z13,z4,z19,z6]),(0,[z1,z2,z3,z100,z6,z33]),(0,[z1,z2,z237,z240,z5,z6]),(0,[z1,z2,z3,z34,z30,z305])],[(0,[z307,z2,z3,z27,z5,z6]),(0,[z165,z2,z3,z5,z29,z192]),(0,[z1,z2,z3,z1373,z5,z6])],[(0,[z1,z2,z226,z204,z5,z6]),(0,[z1,z2,z3,z1186,z5,z6]),(0,[z1,z2,z3,z338,z5,z6]),(0,[z1,z2,z3,z4,z5,z1364]),(0,[z181,z1,z2,z546,z109,z6]),(0,[z700,z2,z3,z706,z5,z6])]],
   [[(0,[z165,z2,z3,z4,z166,z6]),(0,[z651,z2,z3,z5,z29,z33]),(0,[z2,z3,z659,z5,z6,z29]),(0,[z1,z2,z3,z4,z1237,z6])],[(0,[z1,z2,z3,z5,z6,z965]),(0,[z139,z1,z2,z225,z5,z6]),(0,[z1,z2,z3,z1389,z5,z6])],[(0,[z1,z2,z3,z1048,z5,z6])],[(0,[z1,z2,z3,z5,z164,z33])],[(0,[z1,z2,z3,z4,z5,z830]),(0,[z1,z90,z3,z27,z5,z6]),(0,[z2,z3,z105,z27,z5,z29]),(0,[z1,z2,z3,z280,z5,z6]),(0,[z1,z306,z2,z3,z27,z6]),(0,[z1352,z2,z3,z4,z5,z6])],[(0,[z1,z2,z32,z3,z457,z6])],[(0,[z1,z2,z3,z34,z5,z23]),(0,[z181,z1,z235,z3,z4,z6])],[(0,[z2,z3,z4,z5,z122,z29]),(0,[z1,z2,z3,z27,z578,z6]),(0,[z1,z2,z3,z4,z5,z244]),(0,[z165,z2,z238,z4,z5,z29]),(0,[z1,z2,z3,z1242,z5,z6]),(0,[z175,z1,z3,z456,z5,z176])],[(0,[z1,z2,z3,z117,z6,z33]),(0,[z581,z1,z36,z4,z5,z6]),(0,[z1,z173,z32,z3,z38,z6]),(0,[z1,z2,z3,z566,z5,z6]),(0,[z1,z2,z3,z1534,z5,z6])],[(0,[z483,z2,z26,z3,z5,z6])],[(0,[z1,z2,z3,z1065,z5,z6]),(0,[z169,z2,z3,z4,z5,z29]),(0,[z1,z2,z3,z5,z30,z599]),(0,[z1,z2,z3,z1395,z5,z6]),(0,[z451,z2,z453,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z871]),(0,[z1,z2,z3,z584,z5,z29]),(0,[z1,z2,z3,z4,z1309,z6]),(0,[z1,z2,z3,z5,z6,z1479])],[(0,[z1,z2,z3,z4,z6,z939]),(0,[z2,z3,z5,z6,z652,z192]),(0,[z1,z2,z3,z295,z5,z29]),(0,[z1,z2,z3,z5,z6,z1265]),(0,[z452,z2,z32,z3,z5,z6])],[(0,[z1,z2,z3,z1013,z5,z6]),(0,[z2,z3,z274,z4,z5,z29]),(0,[z2,z3,z623,z4,z5,z29]),(0,[z1,z2,z3,z1254,z5,z6])],[(0,[z1,z2,z11,z4,z5,z29]),(0,[z1,z2,z3,z1210,z5,z6]),(0,[z1,z2,z513,z3,z514,z6]),(0,[z1,z2,z3,z1691,z5,z6])],[(0,[z31,z1,z2,z156,z5,z6]),(0,[z1,z2,z453,z4,z458,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q5_0 : chunkOK 5 ((bk5.flatten.drop 0).take 158).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q5_1 : chunkOK 5 ((bk5.flatten.drop 158).take 158).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q5_2 : chunkOK 5 ((bk5.flatten.drop 316).take 158).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q5_3 : chunkOK 5 ((bk5.flatten.drop 474).take 158).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q5_4 : chunkOK 5 ((bk5.flatten.drop 632).take 158).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q5_5 : chunkOK 5 ((bk5.flatten.drop 790).take 154).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q5_end : ((bk5.flatten.drop 944)).isEmpty = true := by
  decide +kernel

theorem wq5 : windowsF 5 bk5.flatten 0 [158, 158, 158, 158, 158, 154] = true :=
  windowsF_cons q5_0 (windowsF_cons q5_1 (windowsF_cons q5_2 (windowsF_cons q5_3 (windowsF_cons q5_4 (windowsF_cons q5_5 (windowsF_nil q5_end))))))

theorem f5 : FalseAt 5 bk5.flatten.flatten := base wq5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q6_0 : chunkB (fun c => !inB2 16 944 bk5 c) 1 ((bk6.flatten.flatten.drop 0).take 500) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q6_1 : chunkB (fun c => !inB2 16 944 bk5 c) 1 ((bk6.flatten.flatten.drop 500).take 500) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q6_2 : chunkB (fun c => !inB2 16 944 bk5 c) 1 ((bk6.flatten.flatten.drop 1000).take 500) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q6_3 : chunkB (fun c => !inB2 16 944 bk5 c) 1 ((bk6.flatten.flatten.drop 1500).take 271) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q6_end : ((bk6.flatten.flatten.drop 1771)).isEmpty = true := by
  decide +kernel

theorem wq6 : windowsG (chunkB (fun c => !inB2 16 944 bk5 c) 1) bk6.flatten.flatten 0 [500, 500, 500, 271] = true :=
  windowsG_cons q6_0 (windowsG_cons q6_1 (windowsG_cons q6_2 (windowsG_cons q6_3 (windowsG_nil q6_end))))

theorem f6 : FalseAt 6 bk6.flatten.flatten := stage (J := 5) (d := 1) f5 wq6

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem qt_0 : chunkB (fun c => !inB2 16 592 bk6 c) 2 (((level0 8 rows).drop 0).take 1) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem qt_end : (((level0 8 rows).drop 1)).isEmpty = true := by
  decide +kernel

theorem wqt : windowsG (chunkB (fun c => !inB2 16 592 bk6 c) 2) (level0 8 rows) 0 [1] = true :=
  windowsG_cons qt_0 (windowsG_nil qt_end)

theorem ftop : FalseAt 8 (level0 8 rows) := stage (J := 6) (d := 2) f6 wqt

theorem reject : search 8 rows = false := search_of_false ftop

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem witness_ok : ∀ x : Fin 6 → Bool, Circuit.eval witness (List.ofFn x) = target x := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sample_ok : ∀ k : Fin 256, target (fun i => (rows.getD i.val 0)[k.val]) = (~~~goal)[k.val] := by
  decide +kernel

theorem solve (s : ℕ) (hs : HasCircuitSize 6 target s) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x := by
  obtain ⟨C, fits, size, computes⟩ := hs
  by_cases hasNot : ∃ g ∈ C.gates, g.op = GateOp.not
  · obtain ⟨g, mem, op⟩ := hasNot
    have short : binaryCost C.gates < C.size :=
      (List.length_filter_lt_length_iff_exists (p := isBinary)).mpr
        ⟨g, mem, by simp [isBinary, op]⟩
    have bound := bound_from_search rows rfl (by decide) reject sample_ok C.gates C.output fits computes
    refine ⟨witness, by simp [Monotone2, witness], ?_, witness_ok⟩
    change 10 ≤ s
    omega
  · refine ⟨C, ?_, size, computes⟩
    intro g mem
    obtain ⟨op, cap⟩ := fits g mem
    change g.op = .and ∨ g.op = .or ∨ g.op = .not at op
    exact ⟨op.elim Or.inl (fun h => h.elim Or.inr (fun eq => (hasNot ⟨g, mem, eq⟩).elim)), cap⟩

end PEqualNP.Outside.L_meta_36232

theorem PEqualNP.Outside.L_meta_36232 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4277074664 * 2 ^ 32 + 4276943560) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4277074664 * 2 ^ 32 + 4276943560) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_36232.solve
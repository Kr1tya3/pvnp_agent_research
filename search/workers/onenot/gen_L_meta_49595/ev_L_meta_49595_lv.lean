import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_49595
noncomputable section
universe u
@[macro_inline] def evBool {β : Sort u} (f t : β) (c : Bool) : β := match c with | false => f | true => t
def evList {α : Type} {β : Sort u} (n : β) (c : α → List α → β → β) : List α → β
  | [] => n
  | a :: l => c a l (evList n c l)
def evNat {β : Sort u} (z : β) (s : Nat → β → β) : Nat → β
  | 0 => z
  | n + 1 => s n (evNat z s n)

def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fffdfffffdff 64) 0xfffdf7ffffefbefb) 64) 0xefffffeefffffdf7) 64) 0xddfffffbdf77def7) 64) 0xfffd5ff55ff57fd5) 64) 0x7fd57fd7fdff5abf) 64) 0xf6d6b5ffadaffdff) 64) 0xaaad6d55ffaffdff) 64) 0xadb56ffdbff6dbff) 64) 0x0
def bigNat_1 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2a00aa00a802a 64) 0x802a80280200a540) 64) 0x9294a0052500200) 64) 0x555292aa00500200) 64) 0x524a900240092400) 64) 0x0
def bigNat_2 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8000200000200 64) 0x2080000104104) 64) 0x1000001100000208) 64) 0x2200000420882108) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0
def bigNat_3 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffe000000 64) 0x1fffff81f07c) 64) 0xf0000000a000a10) 64) 0x4800491051050160) 64) 0xa002000920a05) 64) 0xb000400440a205) 64) 0xb0014609182424) 64) 0x8260000000000000) 64) 0x112402092402) 64) 0x524100849208208) 64) 0x2214cea001088c10) 64) 0x441259981f07c0f0) 64) 0x1124000000010000) 64) 0x11001001ff0000) 64) 0x6000021a001ff) 64) 0x820c0144002001ff) 64) 0x803460018006dbff) 64) 0x5556add5ab56eadf
def bigNat_4 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffff 64) 0xc07c1fffffbc007d) 64) 0xe000000006000600) 64) 0x19102940310380c0) 64) 0x6000840524203) 64) 0x8060001045006203) 64) 0x8062085003080e61) 64) 0x8140000000000000) 64) 0x224804124804) 64) 0xa48201092410410) 64) 0x402110c212555807) 64) 0xc0146ab3c007de00) 64) 0x2248000000000011) 64) 0x140017fc000000) 64) 0x1084002c2ffc00) 64) 0x8210c50002ffc00) 64) 0x21850001bff61800) 64) 0x999b36e6cd9b736d
def bigNat_5 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1fffffc000000000 64) 0xfffff) 64) 0xdf001fffffbdf700) 64) 0x446004601) 64) 0x19412951381304c0) 64) 0x886040b0452d823) 64) 0x460001205447023) 64) 0x462405223808c6c) 64) 0x940000000000000) 64) 0x409008209109) 64) 0x6c90002024820820) 64) 0x80402304144669f0) 64) 0x184cd3df700000) 64) 0x4090400000000014) 64) 0x157fc000000080) 64) 0xc0b0002d800000) 64) 0x20816055ff800000) 64) 0x2c056ffc0006c000) 64) 0xe1e3c778f1e3bc76
def bigNat_6 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7ffffe03 64) 0xe03e0000000fffff) 64) 0xdf7dc00000000000) 64) 0x14442440) 64) 0x9150b000a00a0284) 64) 0x202420094160000a) 64) 0x142a016d0024012) 64) 0x242da0012004849) 64) 0x580000000000000) 64) 0x840410440410) 64) 0x3004424538203e03) 64) 0xe082042018644df7) 64) 0xdc20801801004010) 64) 0x8404000440040015) 64) 0x7fc0000000004200) 64) 0x600b5ff80000000) 64) 0x2a016d0000000000) 64) 0x2db000000006dbff) 64) 0xfe03f87f01fc3f87
def bigNat_7 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1fffff 64) 0xc00000007ffffef8) 64) 0x3efffffee00000) 64) 0x0) 64) 0x109850a852) 64) 0xe002c002c02c0b05) 64) 0x812869600980004c) 64) 0x982aac0000a8054) 64) 0xa8093045c117000) 64) 0x1600000000000000) 64) 0x1001921781820) 64) 0x4018028438cf8003) 64) 0xe30447ce20007020) 64) 0x804000e042108201) 64) 0x19000500057fc0) 64) 0x5800) 64) 0x6d6000000000000) 64) 0x2aac000000000000) 64) 0x2db56ffdbff00000) 64) 0xfffc007ffe003ff8
def bigNat_8 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7ffffefb 64) 0xef80000000000000) 64) 0x0) 64) 0x10543000) 64) 0x8000800080080204) 64) 0xa030000001000008) 64) 0x102aa8490030018) 64) 0x300000010004000) 64) 0x400000000000000) 64) 0x208e04180e041) 64) 0x80e083063f0fbef8) 64) 0x408780040878041) 64) 0x810f0084210422) 64) 0x8e000055ff00000) 64) 0x5abf) 64) 0xf000000000000000) 64) 0x2aad6d55ffaffdff) 64) 0x8000000000000000) 64) 0x7fffffc000
def bigNat_9 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1fffff 64) 0xdfffffdf00000000) 64) 0x0) 64) 0x0) 64) 0x14e000c003) 64) 0x3000300300c01) 64) 0x9c04d420e009070) 64) 0xe000000000c0060) 64) 0xc00000060018000) 64) 0x1800000000000000) 64) 0x40f0181ff0181) 64) 0xff01f407c0041041) 64) 0x80f800080f80082) 64) 0x901f00108020844) 64) 0xf015ff000000000) 64) 0x5abf) 64) 0xf6d6b5ffadaffdff) 64) 0x8000000000000000) 64) 0x0) 64) 0xffffff8000000000
def bigNat_10 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fffc00000 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x100010004) 64) 0x4000400401000) 64) 0x200000010000080) 64) 0x1000000000100080) 64) 0x1000000080020000) 64) 0x2000000000000000) 64) 0x7f001fe0001fe) 64) 0x107f800082082) 64) 0xff00008ff000104) 64) 0x11fe000210441087) 64) 0xf0015ff55ff57fd5) 64) 0x7fd57fd7fdff0000) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0
def bigNat_11 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fffdfffffdff 64) 0xfffdf7ffffefbefb) 64) 0xefffffeefffffdf7) 64) 0xddfffffbdf77def7) 64) 0xfffd5ff55ff57fd5) 64) 0x7fd57fd7fdff5abf) 64) 0xf6d6b5ffadaffdff) 64) 0xaaad6d55ffaffdff) 64) 0xadb56ffdbff6dbff) 64) 0xffffffffffffffff
variable {R : ℕ → ℕ}
def op (d : Bool) (a b : ℕ) : ℕ := bif d then a ||| b else a &&& b
def Al (R : ℕ → ℕ) (d : Bool) (a b : ℕ) : Prop := (R a &&& R b) ≤ (bif d then 1 else 0)
def Z0 : ℕ → ℕ := fun _ => 0
inductive Sol (R : ℕ → ℕ) (m T : ℕ) : ℕ → ℕ → Set ℕ → Prop
  | done {q u : ℕ} {S : Set ℕ} : T ∈ S → Sol R m T q u S
  | un {q u : ℕ} {S : Set ℕ} {a : ℕ} : a ∈ S → Sol R m T q u (insert (a ^^^ m) S) → Sol R m T (q + 1) (u + 1) S
  | bi {q u : ℕ} {S : Set ℕ} {d : Bool} {a b : ℕ} : a ∈ S → b ∈ S → Al R d a b →
      Sol R m T q u (insert (op d a b) S) → Sol R m T (q + 1) u S
inductive Live (R : ℕ → ℕ) (m T : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | stop : Live R m T 0 0 {T}
  | un {k t : ℕ} {a : ℕ} {U : Finset ℕ} : Live R m T k t (insert (a ^^^ m) U) →
      Live R m T (k + 1) (t + 1) (insert a U)
  | bi {k t : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b → Al R d a b → Live R m T k t (insert (op d a b) U) →
      Live R m T (k + 1) t (insert a (insert b U))
def C (m : ℕ) (S : Set ℕ) : Set ℕ := S ∪ {0, m}
def Un (m a : ℕ) (S S' : Finset ℕ) : Prop := ∃ U, S = insert a U ∧ S' = insert (a ^^^ m) U
def Bi (R : ℕ → ℕ) (d : Bool) (a b : ℕ) (S S' : Finset ℕ) : Prop :=
  a ≠ b ∧ ∃ U, S = insert a (insert b U) ∧ S' = insert (op d a b) U ∧ Al R d a b
def Min (R : ℕ → ℕ) (m T k t : ℕ) (S : Finset ℕ) : Prop := Live R m T k t S ∧ ∀ q < k, ¬ Sol Z0 m T q t (C m S)
def phi (a n : ℕ) (X : Finset ℕ) : Finset ℕ := insert a (X.erase n)
abbrev Cst (n x : ℕ) : Prop := x &&& n = 0 ∨ x &&& n = n
def Im (n : ℕ) (S : Finset ℕ) : Set ℕ := (fun x => x &&& n) '' (S : Set ℕ)
section proj
end proj
def sepb (N : ℕ) (d : Bool) (w i : ℕ) : Bool :=
  bif d then xor (w.testBit i) (w.testBit (N + i)) else w.testBit i && !w.testBit (N + i)
def pos' (t : ℕ) : Bool := decide (0 < t)
section cov
variable {N m T i : ℕ} (m1 : m.testBit i = true) (m2 : m.testBit (N + i) = true)
  (t1 : T.testBit i = true) (t2 : T.testBit (N + i) = false)
end cov
def Uq (N : ℕ) (e : Bool) (S : Finset ℕ) (a i : ℕ) : Prop :=
  sepb N e a i = true ∧ ∀ c ∈ S, c ≠ a → sepb N e c i = false
section rect
variable {N m T : ℕ}
def Lg (N m T i : ℕ) : Prop := m.testBit i = true ∧ m.testBit (N + i) = true ∧ T.testBit i = true ∧ T.testBit (N + i) = false
end rect
section chrom
variable {N m T : ℕ}
def Ht (N m T : ℕ) (e : Bool) (S : Finset ℕ) (a b : ℕ) : Prop := ∃ i1 i2 j1 j2, Lg N m T i1 ∧ Lg N m T i2 ∧ Lg N m T j1 ∧ Lg N m T j2 ∧
  (∀ w ∈ S, w.testBit i1 = w.testBit i2) ∧ (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) ∧
  Uq N e S a i1 ∧ Uq N e S b i2 ∧ Uq N e S a j1 ∧ Uq N e S b j2 ∧ a.testBit i1 = a.testBit j1 ∧ b.testBit i2 = b.testBit j2
end chrom
structure W where
  s : Nat
  a : Nat
  b : Nat
  c : Nat
  r : Nat
structure X where
  w : W
  s : Nat
  q : Nat
  u : Nat
def evX {β : Sort u} (h : W → Nat → Nat → Nat → β) (x : X) : β := h x.w x.s x.q x.u
structure Cm where
  a : List Nat
  b : List Nat
def NN : Nat := 628
def AA : Nat := bigNat_0
def HX : Nat := bigNat_1
def HY : Nat := bigNat_2
section core
def st (n : Nat) (f : Nat → Bool) : Bool := f n
def sp (d : Bool) (l s : Nat) : Nat :=
  Nat.land (Nat.xor s (Nat.land (Nat.shiftRight s NN) l)) (evBool (β := Nat) (Nat.land s l) l d)
def cov (d : Bool) (l : Nat) (v : List W) : Nat :=
  evList (β := Nat) 0 (fun w _ ih => Nat.lor (sp d l w.s) ih) v
def twice (d : Bool) (l : Nat) (v : List W) : Nat :=
  evList (β := Nat) 0 (fun w t ih => Nat.lor (Nat.land (sp d l w.s) (cov d l t)) ih) v
def hit (f e : Nat) : Bool := (evBool (β := Bool) ((evBool (β := Bool) (true) (false) (Nat.beq (Nat.land (Nat.land f e) HY) 0))) (false) (Nat.beq (Nat.land (Nat.land f e) HX) 0))
def hits (f : Nat) (m : List Nat) : Bool := (evList (β := Bool) (false) (fun e _ ih => (evBool (β := Bool) (ih) (true) (hit f e))) (m))
def flag (d : Bool) (l o : Nat) (w : W) : Nat := Nat.add (Nat.land (sp d l w.s) o) AA
def rect (d : Bool) (l o : Nat) (v : List W) : List Nat → Bool :=
  evList (β := List Nat → Bool) (fun _ => false)
    (fun w _ ih m => (evBool (β := Bool) (ih (flag d l o w :: m)) (true) (hits (flag d l o w) m))) v
def app (x y : List Nat) : List Nat := evList (β := List Nat) y (fun e _ ih => e :: ih) x
def join (k : List Cm → Bool) (f : Nat) (cs : List Cm) : List Nat → List Nat → List Cm → Bool :=
  evList (β := List Nat → List Nat → List Cm → Bool) (fun S O R => k (⟨S, O⟩ :: R))
    (fun c _ ih S O R => evBool (β := Bool)
      (evBool (β := Bool) (ih S O (c :: R)) (ih (app c.a S) (app c.b O) R) (hits f c.b))
      (evBool (β := Bool) (ih (app c.b S) (app c.a O) R) true (hits f c.b)) (hits f c.a)) cs
def bip (l o : Nat) (v : List W) : List Cm → Bool :=
  evList (β := List Cm → Bool) (fun _ => false)
    (fun w _ ih cs => (fun f => join ih f cs [f] [] []) (flag false l o w)) v
def anyE (m : List Nat) : Bool := evList (β := Bool) false (fun f t ih => evBool (β := Bool) ih true (hits f t)) m
def rmF (f : Nat) (m : List Nat) : List Nat :=
  evList (β := List Nat) [] (fun e t ih => evBool (β := List Nat) (e :: ih) t (hit f e)) m
def star (m : List Nat) : Bool := evList (β := Bool) true (fun f t ih => evBool (β := Bool) ih
  (evBool (β := Bool) true (evBool (β := Bool) (evBool (β := Bool) true false (anyE (rmF f t))) false (hits f (rmF f t))) (anyE t)) (hits f t)) m
def flk (l o : Nat) (v : List W) : (List Nat → Bool) → Bool :=
  evList (β := (List Nat → Bool) → Bool) (fun k => k []) (fun w _ ih k => (fun f => ih (fun r => k (f :: r))) (flag false l o w)) v
def mkX (d : Bool) (l o : Nat) (v : List W) : List X :=
  evList (β := List X) [] (fun w _ ih => ⟨w, w.s, Nat.shiftRight w.s NN, Nat.land (sp d l w.s) o⟩ :: ih) v
def rm (x y : Nat) (v : List W) : (List W → Bool) → Bool :=
  evList (β := (List W → Bool) → Bool) (fun h => h []) (fun w _ ih h => evBool (β := Bool) (evBool (β := Bool) (ih (fun r => h (w :: r))) (ih h) (Nat.beq w.s y)) (ih h) (Nat.beq w.s x)) v
def ins (o : W) (v : List W) : (List W → Bool) → Bool :=
  evList (β := (List W → Bool) → Bool) (fun h => h [o]) (fun w t ih h => evBool (β := Bool) (ih (fun r => h (w :: r))) (evBool (β := Bool) (h (o :: w :: t)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def child (f : Nat → List W → Bool) (g : Nat) (mk : (List W → Bool) → Bool) (z : Nat) : Bool :=
  evBool (β := Bool) false (st z (fun z => mk (f z))) (Nat.beq (Nat.land z g) g)
def put (m s x y : Nat) (v : List W) (h : List W → Bool) : Bool :=
  (st (s) (fun s => (evBool (β := Bool) ((evBool (β := Bool) ((st (x) (fun x1 => (st (y) (fun y1 => (st (Nat.lor x y) (fun w => ins ⟨s, x1, y1, w, 0⟩ v h))))))) (false) (Nat.beq s m))) (false) (Nat.beq s 0))))
def kids (c : ((List W → Bool) → Bool) → Nat → Bool) (e n z x y a c' : Nat) (oa oc : Bool) (mk : (List W → Bool) → Bool) : Bool :=
  (evBool (β := Bool) ((evBool (β := Bool) ((evBool (β := Bool) (false) (c mk (Nat.sub (Nat.sub z x) y)) (Nat.ble (Nat.succ (Nat.succ n)) e))) (true) ((evBool (β := Bool) (false) ((evBool (β := Bool) ((evBool (β := Bool) (false) (c (fun h => mk (fun r => rm a a r h)) (Nat.sub z y)) (oa))) (true) ((evBool (β := Bool) (false) (c (fun h => mk (fun r => rm c' c' r h)) (Nat.sub z x)) (oc))))) (Nat.ble (Nat.succ n) e))))) (true) ((evBool (β := Bool) (false) ((evBool (β := Bool) (false) (c (fun h => mk (fun r => rm a c' r h)) z) (oc))) (oa))))
def mid (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W) (a c : W) (da dc s x y : Nat) : Bool :=
  (evBool (β := Bool) (false) ((st (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) (fun z => kids (child f g) e n z a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0) (put m s x y v)))) (Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g))
def f0 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool :=
  evBool (β := Bool) false (evBool (β := Bool) false (h a c 0 0 s x y) (Nat.beq dc 0)) (Nat.beq da 0)
def f1 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool :=
  evBool (β := Bool) (evBool (β := Bool) false (h a c 1 0 s x y) (Nat.beq dc 0)) (h a c 0 dc s x y) (Nat.beq da 0)
def f2 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool := h a c da dc s x y
def pair (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : X) : Bool :=
  evX (β := Bool) (fun a s q u => evX (β := Bool) (fun c s' q' u' => (evBool (β := Bool) (h a c (Nat.land u q') (Nat.land u' q) (Nat.lor s s') (Nat.land a.a c.a) (Nat.lor a.b c.b)) (true) (h a c (Nat.xor (Nat.land u s') u) (Nat.xor (Nat.land u' s) u') (Nat.land s s') (Nat.lor a.a c.a) (Nat.land a.b c.b)))) c) a
def scan (p : X → Bool) (xs : List X) : Bool := (evList (β := Bool) (false) (fun c _ jh => (evBool (β := Bool) (jh) (true) (p c))) (xs))
def pairs (h : X → X → Bool) (xs : List X) : Bool :=
  (evList (β := Bool) (false) (fun a r ih => (evBool (β := Bool) (ih) (true) (scan (h a) r))) (xs))
def pairsP (q : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => (evBool (β := Bool) (false) (scan (fun c => (evBool (β := Bool) (h a c) (false) (Nat.beq c.s q))) xs) (Nat.beq a.s q))) xs
def pairsQ (q q' : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => (evBool (β := Bool) (false) (scan (fun c => (evBool (β := Bool) (false) (h a c) (Nat.beq c.s q'))) xs) (Nat.beq a.s q))) xs
def fr (xs : List X) : List X := evList (β := List X) [] (fun a _ ih => evBool (β := List X) ih (a :: ih) (Nat.beq a.w.r 0)) xs
def fs (xs : List X) : List X := evList (β := List X) [] (fun a _ ih => evBool (β := List X) (a :: ih) ih (Nat.beq a.w.r 0)) xs
def pairsN (h : X → X → Bool) (xs : List X) : Bool :=
  evBool (β := Bool) (scan (fun a => scan (h a) (fs xs)) (fr xs)) true (pairs h (fr xs))
def pairsS (h : X → X → Bool) (xs : List X) : Bool := pairs h (fs xs)
def nots (f : Nat → Nat → List W → Bool) (m g e n z q : Nat) (v r : List W) : Bool :=
  (evList (β := Bool) (false) (fun a _ ih => (evBool (β := Bool) (ih) (true) ((evBool (β := Bool) ((st (Nat.xor a.s m) (fun s => (st (Nat.sub z a.c) (fun z => ins ⟨s, a.b, a.a, a.c, 0⟩ v (fun v => (evBool (β := Bool) ((evBool (β := Bool) (false) (child (f s) g (fun h => h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((evBool (β := Bool) (false) (child (f s) g (rm a.s a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))))) (r))
def pos (t : Nat) : Bool := !(Nat.beq t 0)
def wst (d : Bool) (l : Nat) (v : List W) : Nat := Nat.xor l (twice d l v)
def node (f : Nat → List W → Bool) (d : Bool) (l m g e n z : Nat) (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun h => (fun xs => evBool (β := Bool) (go (pair (f0 h)) xs)
    (evBool (β := Bool) (go (pair (f1 h)) xs) (go (pair (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
    (mkX d l (wst d l v) v))
  (mid f m g e (Nat.pred n) z v)
def prd (t : Nat) (h : Nat → Bool) : Bool := match t with | 0 => false | s + 1 => h s
def cv (d : Bool) (l : Nat) (v : List W) (b : Bool) : Bool :=
  evBool (β := Bool) (evBool (β := Bool) false b (Nat.beq (cov d l v) l)) b d
def tst (d : Bool) (l e : Nat) (v : List W) (F : Nat → Bool) : Bool :=
  (fun n => evBool (β := Bool)
    (evBool (β := Bool) (F 0) (evBool (β := Bool) (evBool (β := Bool) (F 1) (F 0) (flk l (wst d l v) v star)) false (bip l (wst d l v) v []))
      (Nat.beq (Nat.succ n) e))
    (evBool (β := Bool) (F 0) false (rect d l (wst d l v) v [])) (Nat.beq n e)) v.length
def mv (F : Nat → Nat → Nat → List W → Bool) (l m g k t z : Nat) (v : List W) (y : Nat) : Bool :=
  (fun n => evBool (β := Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (Nat.sub k s) v (fun y =>
      evBool (β := Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
          node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
          m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
        (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
      m g (Nat.sub (Nat.sub k s) y) n z 0 v v)) true
    (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length
def look (l m g : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  evNat (β := Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => evBool (β := Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => mv ih l m g k t z v y)) true (Nat.ble v.length 1)) fuel
def look1 (l m g K : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  evNat (β := Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => evBool (β := Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      evBool (β := Bool) (mv (look l m g K) l m g k t z v y) true
        (node (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)) fuel
end core
def Rep (v : List W) (S : Finset ℕ) : Prop := (v.map W.s).Nodup ∧ (v.map W.s).toFinset = S
def segsX : List (ℕ × ℕ) := [(63, 74), (74, 77), (77, 80), (80, 83), (83, 94), (94, 97), (97, 108), (108, 111), (111, 113), (113, 115), (115, 118), (118, 121), (121, 124), (124, 126), (126, 137), (137, 148), (148, 150), (150, 161), (161, 163), (163, 165), (165, 167), (167, 169), (169, 172), (172, 175), (175, 177), (177, 180), (180, 182), (182, 184), (184, 186), (186, 188), (188, 190), (190, 201), (201, 212), (212, 214), (214, 217), (217, 220), (220, 222), (222, 233), (233, 235), (235, 238), (238, 240), (240, 243), (243, 245), (245, 248), (248, 251), (251, 262), (262, 264), (264, 266), (266, 269), (269, 271), (271, 281), (281, 291), (291, 293), (293, 303), (303, 305), (305, 307), (307, 309), (309, 319), (319, 321), (321, 323), (323, 325), (325, 335), (335, 337), (337, 339), (339, 349), (349, 351), (351, 353), (353, 355), (355, 365), (365, 367), (367, 369)]
def segsY : List (ℕ × ℕ) := [(369, 387), (387, 392), (392, 397), (397, 403), (403, 407), (407, 413), (413, 418), (418, 441), (441, 445), (445, 451), (451, 457), (457, 480), (480, 484), (484, 508), (508, 514), (514, 520), (520, 526), (526, 532), (532, 555), (555, 561), (561, 585), (585, 609), (609, 627)]
def segOk (s : ℕ × ℕ) : Bool := decide (s.1 < s.2) && decide (AA % 2 ^ s.2 + 2 ^ (s.1 + 1) = 2 ^ s.2 + AA % 2 ^ s.1) &&
  !AA.testBit s.1 && !AA.testBit s.2
def bitsOf (L : List (ℕ × ℕ)) : ℕ := L.foldr (fun s x => 2 ^ s.2 ||| x) 0
def Same (L : List (ℕ × ℕ)) (i j : ℕ) : Prop := ∃ s ∈ L, s.1 < i ∧ i < s.2 ∧ s.1 < j ∧ j < s.2
def Good (l s : ℕ) : Prop := (∀ i j, Same segsX i j → l.testBit i = true → l.testBit j = true → s.testBit i = s.testBit j) ∧
  (∀ i j, Same segsY i j → l.testBit i = true → l.testBit j = true → s.testBit (NN + i) = s.testBit (NN + j))
def pk (n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ j ∈ Finset.range n, f j * 2 ^ (5 * j)
def isPk (n x : ℕ) : Prop := ∀ i, x.testBit i = true → i % 5 = 0 ∧ i / 5 < n
def fl (w : W) (j : ℕ) : ℕ := (w.c.testBit (5 * j)).toNat
def cnt (v : List W) (j : ℕ) : ℕ := (v.map (fun w => fl w j)).sum
structure WOk (P : List ℕ) (w : W) : Prop where
  pa : isPk P.length w.a
  pb : isPk P.length w.b
  ec : w.c = w.a ||| w.b
  ca : ∀ j < P.length, w.a.testBit (5 * j) = true → w.s &&& P.getD j 0 = 0
  cb : ∀ j < P.length, w.b.testBit (5 * j) = true → w.s &&& P.getD j 0 = P.getD j 0
def Cl (P : List ℕ) (T k u : ℕ) (b : ℕ → ℕ) (S : Finset ℕ) : Prop := ∀ j < P.length, ∀ q, q + b j < k →
  ¬ Sol Z0 (P.getD j 0) (T &&& P.getD j 0) q u (C (P.getD j 0) (Im (P.getD j 0) S))
structure StOk (P : List ℕ) (T l k t z : ℕ) (v : List W) (S : Finset ℕ) : Prop where
  rep : Rep v S
  wok : ∀ w ∈ v, WOk P w
  good : ∀ w ∈ v, Good l w.s
  bud : ∃ b : ℕ → ℕ, (∀ j < P.length, b j ≤ 15) ∧ Cl P T k t b S ∧ z = pk P.length (fun j => 16 + b j - cnt v j)
structure Ctx (P : List ℕ) (l m g T : ℕ) : Prop where
  lg : ∀ i, l.testBit i = true → Lg NN m T i ∧ AA.testBit i = true
  hP : ∀ j < P.length, P.getD j 0 &&& m = P.getD j 0 ∧ T &&& P.getD j 0 ≠ 0 ∧ T &&& P.getD j 0 ≠ P.getD j 0
  hg : g = pk P.length (fun _ => 16)
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
end sound
inductive Shape (o a c : W) (v : List W) : Bool → Bool → List W → Prop
  | ff {r} : (a :: c :: r).Perm (o :: v) → Shape o a c v false false r
  | tf {r} : (c :: r).Perm (o :: v) → Shape o a c v true false r
  | ft {r} : (a :: r).Perm (o :: v) → Shape o a c v false true r
  | tt {r} : r.Perm (o :: v) → Shape o a c v true true r
def opW (d : Bool) (a c : W) : W := bif d then ⟨a.s ||| c.s, a.a &&& c.a, a.b ||| c.b, (a.a &&& c.a) ||| (a.b ||| c.b), 0⟩
  else ⟨a.s &&& c.s, a.a ||| c.a, a.b &&& c.b, (a.a ||| c.a) ||| (a.b &&& c.b), 0⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
end sound
def mkx (d : Bool) (l o : ℕ) (w : W) : X := ⟨w, w.s, Nat.shiftRight w.s NN, Nat.land (sp d l w.s) o⟩
def modeF (n e : ℕ) : (W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) → W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  bif Nat.ble n e then (bif Nat.ble (Nat.succ n) e then f2 else f1) else f0
def dfc (d d' : Bool) (l o : ℕ) (a c : W) : ℕ := bif d' then Nat.land (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN)
  else Nat.xor (Nat.land (Nat.land (sp d l a.s) o) c.s) (Nat.land (sp d l a.s) o)
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
end sound
def CmOk (F : W → ℕ) (r : List W) (col : ℕ → ℕ) (c : Cm) : Prop := ∃ κ ≤ 1, (∀ e ∈ c.a, ∃ w ∈ r, F w = e ∧ col w.s = κ) ∧
  ∀ e ∈ c.b, ∃ w ∈ r, F w = e ∧ col w.s = 1 - κ
def NK (R : ℕ → ℕ) (m T k' t : ℕ) (S : Finset ℕ) : Prop :=
  (∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → S1.card < S.card) ∧
  ∀ a S1 k0 t0, k' = k0 + 1 → t = t0 + 1 → Un m a S S1 → Live R m T k0 t0 S1 → S1.card ≤ S.card
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
end sound
def notW (m : ℕ) (a : W) : W := ⟨a.s ^^^ m, a.b, a.a, a.c, 0⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
end sound
def Cod (R : ℕ → ℕ) (v : List W) : Prop := ∀ w ∈ v, w.r = 0 ∨ w.r = R w.s
def RR (R : ℕ → ℕ) : Prop := ∀ d a b, R a ≠ 0 → R b ≠ 0 → ¬ Al R d a b
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
end sound
def rawP : List ℕ := [bigNat_3, bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_10]
def xw (e : ℕ × ℕ) : ℕ := rawP.getD e.1 0 ||| rawP.getD e.2 0
def rawL (E : List (ℕ × ℕ)) : List ℕ := rawP ++ E.map xw
def six : List (ℕ × ℕ) := []
def rawG : List ℕ := rawL six
def FPM : ℕ := 2 ^ 64 - 1
def FULL : ℕ := 2 ^ NN - 1
def TG : ℕ := bigNat_11
def kz (Z : ℕ) : ℕ := (List.range 8).foldr (fun i x => bif Nat.testBit Z i then Nat.lor x (Nat.land (Nat.lor (rawP.getD i 0) (Nat.shiftRight (rawP.getD i 0) NN)) FULL) else x) 0
def lz (Z : ℕ) : ℕ := Nat.land AA (Nat.xor (kz Z) FULL)
def fz (Z : ℕ) : ℕ := Nat.land FPM (Nat.xor (kz Z) FULL)
def mz (Z : ℕ) : ℕ := Nat.lor (Nat.lor (lz Z) (fz Z)) (Nat.shiftLeft (lz Z) NN)
def tz (Z : ℕ) : ℕ := Nat.land TG (mz Z)
def segGood (w o : ℕ) (s : ℕ × ℕ) : Bool :=
  Nat.beq ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)) 0 || Nat.beq ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)) (2 ^ (s.2 - s.1 - 1) - 1)
section
def pL (L : List ℕ) : ℕ := evList (β := ℕ) 0 (fun d _ ih => Nat.add (Nat.shiftLeft ih 5) d) L
end
def bit01 (b : Bool) : ℕ := bif b then 1 else 0
def mkW (P : List ℕ) (s : ℕ) : W := ⟨s, pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0)), pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n)),
  Nat.lor (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0))) (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n))), 3⟩
section
def addS (o : W) (v : List W) : List W := evList (β := List W) [o]
  (fun w t ih => evBool (β := List W) (w :: ih) (evBool (β := List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def avl (P : List ℕ) (m : ℕ) (L : List ℕ) : List W := evList (β := List W) []
  (fun w _ ih => evBool (β := List W) (evBool (β := List W) (addS (mkW P (Nat.land w m)) ih) ih (Nat.beq (Nat.land w m) m)) ih (Nat.beq (Nat.land w m) 0)) L
def frc (v : List W) : (List W → Bool) → Bool := evList (β := (List W → Bool) → Bool) (fun h => h [])
  (fun w _ ih h => st w.s fun s => st w.a fun a => st w.b fun b => st w.c fun c => ih fun r => h (⟨s, a, b, c, w.r⟩ :: r)) v
def anySub (d : Bool) (l : ℕ) (v : List W) : ℕ → (List W → Bool) → Bool := evList (β := ℕ → (List W → Bool) → Bool) (fun _ h => h [])
  (fun w t ih c h => evBool (β := Bool) (evBool (β := Bool) false (ih c h) (Nat.beq (Nat.lor c (cov d l t)) l)) true
    (st (Nat.lor c (sp d l w.s)) fun c => ih c fun r => h (w :: r))) v
def sumc (v : List W) : ℕ := evList (β := ℕ) 0 (fun w _ ih => Nat.add w.c ih) v
def MM : ℕ := 214
def hb (H x : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight H (Nat.mod x MM)) 1) 1
def pairsC (H : ℕ) (h : X → X → Bool) (xs : List X) : Bool :=
  evList (β := Bool) false (fun a r ih => evBool (β := Bool) ih true
    (scan (fun x => evBool (β := Bool) false (h a x) (hb H (Nat.add a.s x.s))) r)) xs
def topC (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  evBool (β := Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    evBool (β := Bool) (evBool (β := Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (node (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) true (Nat.ble v.length 1)
def hasP (p : ℕ) (v : List W) : Bool := evBool (β := Bool)
  (evList (β := Bool) false (fun w _ ih => evBool (β := Bool) ih true (Nat.beq w.s p)) v) true (Nat.beq p 0)
def startv (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
  evBool (β := Bool) false (evBool (β := Bool) false
    (child (fun z r => topC l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
end
def Srt (v : List W) : Prop := v.Pairwise (fun a b => b.s < a.s)
def mFull (M : List (ℕ × ℕ)) : Bool := (List.range MM).all (fun r => M.any (fun p => hb p.1 r)) && M.any (fun p => Nat.beq p.2 1)
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
end sound
def WZ (E : List (ℕ × ℕ)) (Z : ℕ) : Set ℕ := {x | ∃ w ∈ rawL E, x = w &&& mz Z}
def Imp (E : List (ℕ × ℕ)) (Z L : ℕ) : Prop := ∀ q < L, ¬ Sol Z0 (mz Z) (tz Z) q 1 (C (mz Z) (WZ E Z))
def PZ (Q : List (ℕ × ℕ)) : List ℕ := Q.map (fun e => mz e.1)
def pOk (Z : ℕ) (Q : List (ℕ × ℕ)) : Bool := !Nat.beq (tz Z) 0 && !Nat.beq (tz Z) (mz Z) && Q.all (fun e => Nat.beq (Nat.land (mz e.1) (mz Z)) (mz e.1) &&
  !Nat.beq (tz e.1) 0 && !Nat.beq (tz e.1) (mz e.1))
def pwr (E : List (ℕ × ℕ)) (Z : ℕ) : ℕ := (E.map fun e => Nat.land (xw e) (mz Z)).headD 0
def chk (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => startv l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
open Classical in
def RZ (E : List (ℕ × ℕ)) (Z : ℕ) : ℕ → ℕ := fun s => if s ∈ WZ E Z then 3 else 0
def FF : ℕ := 2 ^ MM - 1
def okT (E Q : List (ℕ × ℕ)) (Z L : ℕ) (ts : List ℕ) : Bool := ts.all (fun t => !chk E Q Z (L - 1) t FF 1)
def okE (E Q : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool := pOk e.1 Q && Nat.ble e.2 15 && (Q.any (fun x => Nat.ble e.2 x.2) || okT E Q e.1 e.2 (List.range (min e.2 2)))
def rt3 : List (ℕ × ℕ) := [(7, 6), (11, 7), (13, 8), (14, 8), (19, 7), (21, 8), (22, 8), (25, 8), (26, 8), (28, 8), (35, 8), (37, 7), (38, 8), (41, 7), (42, 8), (44, 7), (49, 6), (50, 8), (52, 8), (56, 6), (67, 6), (69, 6), (70, 6), (73, 6), (74, 7), (76, 7), (81, 6), (82, 7), (84, 7), (88, 6), (97, 6), (98, 8), (100, 8), (104, 6), (112, 6), (131, 5), (133, 6), (134, 5), (137, 6), (138, 7), (140, 7), (145, 6), (146, 7), (148, 7), (152, 6), (161, 5), (162, 6), (164, 7), (168, 5), (176, 5), (193, 3), (194, 5), (196, 5), (200, 5), (208, 5), (224, 4)]
def rt2 : List (ℕ × ℕ) := [(3, 10), (5, 9), (6, 9), (9, 10), (10, 10), (12, 10), (17, 9), (18, 10), (20, 10), (24, 9), (33, 10), (34, 11), (36, 10), (40, 10), (48, 9), (65, 7), (66, 10), (68, 10), (72, 8), (80, 8), (96, 9), (129, 7), (130, 8), (132, 9), (136, 9), (144, 9), (160, 8), (192, 6)]
def rt1 : List (ℕ × ℕ) := [(1, 12), (2, 13), (4, 12), (8, 12), (16, 12), (32, 13), (64, 11), (128, 10)]
def pr (T : List (ℕ × ℕ)) (Z : ℕ) : List (ℕ × ℕ) := T.filter (fun e => Nat.beq (Nat.land Z e.1) Z && !Nat.beq Z e.1)
def rt : List (ℕ × ℕ) := rt1 ++ rt2 ++ rt3
def rt1L : List (ℕ × ℕ) := [(1, 12), (4, 12), (8, 12), (64, 11), (128, 10)]
def r1H0_5_0 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3fbffd 64) 0xfb7fffe7fffff7ff) 64) 0xcffffcff7ffff7ff) 64) 0xefffffef6fffffff
def r1H0_5_1 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x800000000 64) 0x2000010000000000) 64) 0x1000000080000000
def r1H0_5_2 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4000 64) 0x480000000000000) 64) 0x80000800) 64) 0x1010000000
def r1H0_5_3 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2 64) 0x1000000800) 64) 0x1000020000000000) 64) 0x0
def r1M0_5 : List (ℕ × ℕ) := [(r1H0_5_0, 1), (r1H0_5_1, 0), (r1H0_5_2, 0), (r1H0_5_3, 0)]
def pH_0 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3e7fff 64) 0xf7fffbfffffffeff) 64) 0xf7ffebffdffff7bf) 64) 0xffffbeffffffff7f
def pH_1 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x10000 64) 0x40000000100) 64) 0x40000000840) 64) 0x10000000000
def pH_2 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8000 64) 0x800000000000000) 64) 0x800100020000000) 64) 0x400000000080
def pM : List (ℕ × ℕ) := [(pH_0, 1), (pH_1, 0), (pH_2, 0)]
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

end
open PEqualNP.Outside.L_meta_49595
def emit (s : String) : IO Unit := do
  IO.FS.withFile "/home/ubuntu/pnp_hard/search/workers/onenot/gen_L_meta_49595/stream_lv.out" .append (fun h => h.putStrLn s)
  IO.println s
def tmB (f : Unit → Bool) : IO (Bool × Nat) := do
  let t0 ← IO.monoNanosNow
  let r ← IO.lazyPure f
  let t1 ← IO.monoNanosNow
  return (r, (t1 - t0) / 1000000)
def resid (tag : String) (Q : List (ℕ × ℕ)) (z K t : ℕ) : IO Unit := do
  let (r, ms) ← tmB (fun _ => chk [] Q z K t 0 1)
  emit s!"BASE {tag} {z} {t} {r} {ms}"
  for i in List.range MM do
    let (r, ms) ← tmB (fun _ => chk [] Q z K t (2 ^ i) 0)
    emit s!"RES {tag} {z} {t} {i} {r} {ms}"
def tsplit (tag : String) (Q : List (ℕ × ℕ)) (z K : ℕ) (thr : ℕ) : IO Unit := do
  for t in [0, 1] do
    let (r, ms) ← tmB (fun _ => chk [] Q z K t FF 1)
    emit s!"T {tag} {z} {t} {r} {ms}"
    if ms ≥ thr then resid tag Q z K t
def level (caps : List (ℕ × ℕ)) (prev : List (ℕ × ℕ)) (zs : List ℕ) (tag : String) (heavy split : ℕ) : IO (List (ℕ × ℕ)) := do
  let mut out : List (ℕ × ℕ) := []
  for z in zs do
    let Q := pr prev z
    let base := Q.foldl (fun a e => max a e.2) 0
    let cap := ((caps.find? (fun e => e.1 == z)).map (·.2)).getD 15
    let mut L := base
    let mut ms := 0
    let mut go := true
    while go do
      if L ≥ min cap 15 then
        go := false
      else
        let (r, t) ← tmB (fun _ => okE [] Q (z, L + 1))
        emit s!"TRY {tag} {z} {L + 1} {r} {t}"
        if r then
          L := L + 1
          ms := t
        else
          go := false
    emit s!"RT {tag} {z} {L} {ms}"
    if ms ≥ heavy && L > base then tsplit tag Q z (L - 1) split
    out := out ++ [(z, L)]
  return out
def runLevels (caps : List (ℕ × ℕ)) (z3 z2 z1 : List ℕ) (heavy split : ℕ) : IO Unit := do
  let r3 ← level caps [] z3 "r3" heavy split
  let r2 ← level caps r3 z2 "r2" heavy split
  let _ ← level caps (r2 ++ r3) z1 "r1" heavy split
  emit s!"LEVELSDONE"
def runRoot (rt : List (ℕ × ℕ)) (K split : ℕ) : IO Unit := do
  let (r, ms) ← tmB (fun _ => okT [] rt 0 K [0, 1])
  emit s!"ROOTOK {K} {r} {ms}"
  if r then
    let (r, ms) ← tmB (fun _ => chk [] rt 0 K 1 FF 1)
    emit s!"PROOT {K} {r} {ms}"
    if !r && ms ≥ split then resid "root" rt 0 K 1
  emit s!"ROOTDONE"
#eval runLevels [(1, 12), (2, 13), (4, 14), (8, 14), (16, 13), (32, 13), (64, 13), (128, 13), (3, 10), (5, 11), (6, 10), (9, 11), (10, 12), (12, 13), (17, 10), (18, 11), (20, 12), (24, 12), (33, 10), (34, 11), (36, 12), (40, 12), (48, 11), (65, 10), (66, 11), (68, 12), (72, 12), (80, 9), (96, 11), (129, 10), (130, 11), (132, 12), (136, 12), (144, 11), (160, 10), (192, 9), (7, 7), (11, 9), (13, 10), (14, 9), (19, 8), (21, 9), (22, 9), (25, 9), (26, 10), (28, 11), (35, 8), (37, 9), (38, 8), (41, 9), (42, 10), (44, 11), (49, 8), (50, 9), (52, 10), (56, 10), (67, 8), (69, 9), (70, 8), (73, 9), (74, 10), (76, 11), (81, 6), (82, 8), (84, 8), (88, 7), (97, 8), (98, 9), (100, 10), (104, 10), (112, 7), (131, 8), (133, 9), (134, 8), (137, 9), (138, 10), (140, 11), (145, 8), (146, 9), (148, 10), (152, 10), (161, 7), (162, 6), (164, 9), (168, 9), (176, 6), (193, 3), (194, 7), (196, 8), (200, 8), (208, 5), (224, 6)] [7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 35, 37, 38, 41, 42, 44, 49, 50, 52, 56, 67, 69, 70, 73, 74, 76, 81, 82, 84, 88, 97, 98, 100, 104, 112, 131, 133, 134, 137, 138, 140, 145, 146, 148, 152, 161, 162, 164, 168, 176, 193, 194, 196, 200, 208, 224] [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48, 65, 66, 68, 72, 80, 96, 129, 130, 132, 136, 144, 160, 192] [1, 2, 4, 8, 16, 32, 64, 128] 4000 12000

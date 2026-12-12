/-
  ym/RingD — T45, G56e-4b2: a dense three-variable normal form for ring expressions (LibRing.E), checked in the kernel.
  A polynomial in x with coefficients in C is a list [c₀, c₁, …] with value evP x = c₀ + x·(c₁ + x·(…)) (Horner);
  sums are zipAdd, products are convolutions (mulP), and nesting three times gives Z[x₁, x₂, x₃] with Nat-pair
  coefficients (p, q) ↦ p − q.  nfD sends an expression in var 0, var 1, var 2 to its dense form, and
      sound :  check e₁ e₂ = true  ⇒  eval ρ e₁ = eval ρ e₂.
  Unlike ring_z (monomials as sorted atom lists, collected at the end) the cost is the size of the dense tensors,
  so identities of degree ~60 in one variable are cheap.  Lean 4 core only, no axioms.
-/
import ym.PolyBox

namespace RingD

open DetChain LibRing

section Gen
variable {R : Type} (K : CRing R)
variable {C : Type} (add : C → C → C) (mul : C → C → C) (neg : C → C) (zero : C) (ev : C → R)

/-- c₀ + x·(c₁ + x·(…)) -/
def evP (x : R) : List C → R
  | [] => K.zero
  | c :: r => K.add (ev c) (K.mul x (evP x r))

def mulP : List C → List C → List C
  | [], _ => []
  | a :: p, q => PolyBox.zipAdd add (q.map (mul a)) (zero :: mulP p q)

theorem evP_zip (hadd : ∀ a b, ev (add a b) = K.add (ev a) (ev b)) (x : R) :
    ∀ u v : List C, evP K ev x (PolyBox.zipAdd add u v) = K.add (evP K ev x u) (evP K ev x v)
  | [], v => by show evP K ev x v = K.add K.zero (evP K ev x v); rw [K.zero_add]
  | a :: u, [] => by show evP K ev x (a :: u) = K.add (evP K ev x (a :: u)) K.zero; rw [add_zero' K]
  | a :: u, b :: v => by
    show K.add (ev (add a b)) (K.mul x (evP K ev x (PolyBox.zipAdd add u v))) =
      K.add (K.add (ev a) (K.mul x (evP K ev x u))) (K.add (ev b) (K.mul x (evP K ev x v)))
    rw [hadd, evP_zip hadd x u v]
    generalize ev a = p; generalize ev b = q; generalize evP K ev x u = s; generalize evP K ev x v = t
    lib_ring

theorem evP_mapmul (hmul : ∀ a b, ev (mul a b) = K.mul (ev a) (ev b)) (x : R) (a : C) :
    ∀ q : List C, evP K ev x (q.map (mul a)) = K.mul (ev a) (evP K ev x q)
  | [] => by show K.zero = K.mul (ev a) K.zero; lib_ring
  | b :: q => by
    show K.add (ev (mul a b)) (K.mul x (evP K ev x (q.map (mul a)))) = K.mul (ev a) (K.add (ev b) (K.mul x (evP K ev x q)))
    rw [hmul, evP_mapmul hmul x a q]
    generalize ev a = p; generalize ev b = r; generalize evP K ev x q = s
    lib_ring

theorem evP_mulP (hadd : ∀ a b, ev (add a b) = K.add (ev a) (ev b)) (hmul : ∀ a b, ev (mul a b) = K.mul (ev a) (ev b))
    (hz : ev zero = K.zero) (x : R) :
    ∀ p q : List C, evP K ev x (mulP add mul zero p q) = K.mul (evP K ev x p) (evP K ev x q)
  | [], q => by show K.zero = K.mul K.zero (evP K ev x q); lib_ring
  | a :: p, q => by
    show evP K ev x (PolyBox.zipAdd add (q.map (mul a)) (zero :: mulP add mul zero p q)) =
      K.mul (K.add (ev a) (K.mul x (evP K ev x p))) (evP K ev x q)
    rw [evP_zip K add ev hadd, evP_mapmul K mul ev hmul]
    show K.add (K.mul (ev a) (evP K ev x q)) (K.add (ev zero) (K.mul x (evP K ev x (mulP add mul zero p q)))) = _
    rw [hz, evP_mulP hadd hmul hz x p q]
    generalize ev a = u; generalize evP K ev x p = s; generalize evP K ev x q = t
    lib_ring

theorem evP_neg (hneg : ∀ a, ev (neg a) = K.neg (ev a)) (x : R) :
    ∀ u : List C, evP K ev x (u.map neg) = K.neg (evP K ev x u)
  | [] => by show K.zero = K.neg K.zero; lib_ring
  | a :: u => by
    show K.add (ev (neg a)) (K.mul x (evP K ev x (u.map neg))) = K.neg (K.add (ev a) (K.mul x (evP K ev x u)))
    rw [hneg, evP_neg hneg x u]
    generalize ev a = p; generalize evP K ev x u = s
    lib_ring

theorem evP_allZ (z : C → Bool) (hz : ∀ c, z c = true → ev c = K.zero) (x : R) :
    ∀ u : List C, PolyBox.allT z u = true → evP K ev x u = K.zero
  | [], _ => rfl
  | a :: u, h => by
    show K.add (ev a) (K.mul x (evP K ev x u)) = K.zero
    rw [hz a (RingZ.and_l h), evP_allZ z hz x u (RingZ.and_r h)]
    lib_ring

end Gen

/-! ## three nested levels over Nat pairs -/

section Nest
variable {R : Type} (K : CRing R)

abbrev C0 := Nat × Nat
abbrev C1 := List C0
abbrev C2 := List C1
abbrev C3 := List C2

def mul0 (a b : C0) : C0 := (a.1 * b.1 + a.2 * b.2, a.1 * b.2 + a.2 * b.1)
def neg0 (a : C0) : C0 := (a.2, a.1)
def z0 (a : C0) : Bool := Nat.beq a.1 a.2

def add1 : C1 → C1 → C1 := PolyBox.zipAdd PolyBox.add0
def mul1 : C1 → C1 → C1 := mulP PolyBox.add0 mul0 (0, 0)
def neg1 (a : C1) : C1 := a.map neg0
def add2 : C2 → C2 → C2 := PolyBox.zipAdd add1
def mul2 : C2 → C2 → C2 := mulP add1 mul1 []
def neg2 (a : C2) : C2 := a.map neg1
def add3 : C3 → C3 → C3 := PolyBox.zipAdd add2
def mul3 : C3 → C3 → C3 := mulP add2 mul2 []
def neg3 (a : C3) : C3 := a.map neg2

def ev1 (x3 : R) : C1 → R := evP K (PolyBox.ev0 K) x3
def ev2 (x2 x3 : R) : C2 → R := evP K (ev1 K x3) x2
def ev3 (x1 x2 x3 : R) : C3 → R := evP K (ev2 K x2 x3) x1

theorem hmul0 (a b : C0) : PolyBox.ev0 K (mul0 a b) = K.mul (PolyBox.ev0 K a) (PolyBox.ev0 K b) := by
  show K.add (SU2Char.cN K (a.1 * b.1 + a.2 * b.2)) (K.neg (SU2Char.cN K (a.1 * b.2 + a.2 * b.1))) =
    K.mul (K.add (SU2Char.cN K a.1) (K.neg (SU2Char.cN K a.2))) (K.add (SU2Char.cN K b.1) (K.neg (SU2Char.cN K b.2)))
  rw [SU2Char.cN_add, SU2Char.cN_add, SU2CharExp.cN_mul, SU2CharExp.cN_mul, SU2CharExp.cN_mul, SU2CharExp.cN_mul]
  generalize SU2Char.cN K a.1 = p; generalize SU2Char.cN K a.2 = q
  generalize SU2Char.cN K b.1 = p'; generalize SU2Char.cN K b.2 = q'
  lib_ring

theorem hneg0 (a : C0) : PolyBox.ev0 K (neg0 a) = K.neg (PolyBox.ev0 K a) := by
  show K.add (SU2Char.cN K a.2) (K.neg (SU2Char.cN K a.1)) = K.neg (K.add (SU2Char.cN K a.1) (K.neg (SU2Char.cN K a.2)))
  generalize SU2Char.cN K a.1 = p; generalize SU2Char.cN K a.2 = q
  lib_ring

theorem hzz0 (a : C0) (h : z0 a = true) : PolyBox.ev0 K a = K.zero := by
  show K.add (SU2Char.cN K a.1) (K.neg (SU2Char.cN K a.2)) = K.zero
  rw [Nat.eq_of_beq_eq_true h]; exact K.add_neg _

theorem hz0 : PolyBox.ev0 K ((0, 0) : C0) = K.zero := by
  show K.add K.zero (K.neg K.zero) = K.zero; lib_ring

theorem hadd1 (x3 : R) (a b : C1) : ev1 K x3 (add1 a b) = K.add (ev1 K x3 a) (ev1 K x3 b) :=
  evP_zip K PolyBox.add0 (PolyBox.ev0 K) (PolyBox.hadd0 K) x3 a b
theorem hmul1 (x3 : R) (a b : C1) : ev1 K x3 (mul1 a b) = K.mul (ev1 K x3 a) (ev1 K x3 b) :=
  evP_mulP K PolyBox.add0 mul0 (0, 0) (PolyBox.ev0 K) (PolyBox.hadd0 K) (hmul0 K) (hz0 K) x3 a b
theorem hneg1 (x3 : R) (a : C1) : ev1 K x3 (neg1 a) = K.neg (ev1 K x3 a) :=
  evP_neg K neg0 (PolyBox.ev0 K) (hneg0 K) x3 a
theorem hzz1 (x3 : R) (a : C1) (h : PolyBox.allT z0 a = true) : ev1 K x3 a = K.zero :=
  evP_allZ K (PolyBox.ev0 K) z0 (hzz0 K) x3 a h

theorem hadd2 (x2 x3 : R) (a b : C2) : ev2 K x2 x3 (add2 a b) = K.add (ev2 K x2 x3 a) (ev2 K x2 x3 b) :=
  evP_zip K add1 (ev1 K x3) (hadd1 K x3) x2 a b
theorem hmul2 (x2 x3 : R) (a b : C2) : ev2 K x2 x3 (mul2 a b) = K.mul (ev2 K x2 x3 a) (ev2 K x2 x3 b) :=
  evP_mulP K add1 mul1 [] (ev1 K x3) (hadd1 K x3) (hmul1 K x3) rfl x2 a b
theorem hneg2 (x2 x3 : R) (a : C2) : ev2 K x2 x3 (neg2 a) = K.neg (ev2 K x2 x3 a) :=
  evP_neg K neg1 (ev1 K x3) (hneg1 K x3) x2 a
theorem hzz2 (x2 x3 : R) (a : C2) (h : PolyBox.allT (PolyBox.allT z0) a = true) : ev2 K x2 x3 a = K.zero :=
  evP_allZ K (ev1 K x3) (PolyBox.allT z0) (hzz1 K x3) x2 a h

theorem hadd3 (x1 x2 x3 : R) (a b : C3) : ev3 K x1 x2 x3 (add3 a b) = K.add (ev3 K x1 x2 x3 a) (ev3 K x1 x2 x3 b) :=
  evP_zip K add2 (ev2 K x2 x3) (hadd2 K x2 x3) x1 a b
theorem hmul3 (x1 x2 x3 : R) (a b : C3) : ev3 K x1 x2 x3 (mul3 a b) = K.mul (ev3 K x1 x2 x3 a) (ev3 K x1 x2 x3 b) :=
  evP_mulP K add2 mul2 [] (ev2 K x2 x3) (hadd2 K x2 x3) (hmul2 K x2 x3) rfl x1 a b
theorem hneg3 (x1 x2 x3 : R) (a : C3) : ev3 K x1 x2 x3 (neg3 a) = K.neg (ev3 K x1 x2 x3 a) :=
  evP_neg K neg2 (ev2 K x2 x3) (hneg2 K x2 x3) x1 a
theorem hzz3 (x1 x2 x3 : R) (a : C3) (h : PolyBox.allT (PolyBox.allT (PolyBox.allT z0)) a = true) :
    ev3 K x1 x2 x3 a = K.zero :=
  evP_allZ K (ev2 K x2 x3) (PolyBox.allT (PolyBox.allT z0)) (hzz2 K x2 x3) x1 a h

def one3 : C3 := [[[(1, 0)]]]

def pw3 (p : C3) : Nat → C3
  | 0 => one3
  | n + 1 => mul3 (pw3 p n) p

def var3 (i : Nat) : C3 :=
  cond (Nat.beq i 0) [[], [[(1, 0)]]] (cond (Nat.beq i 1) [[[], [(1, 0)]]] [[[(0, 0), (1, 0)]]])

def constD : Int → C3
  | .ofNat n => [[[(n, 0)]]]
  | .negSucc n => [[[(0, n + 1)]]]

def nfD : E → C3
  | .var i => var3 i
  | .zero => []
  | .one => one3
  | .const c => constD c
  | .add a b => add3 (nfD a) (nfD b)
  | .mul a b => mul3 (nfD a) (nfD b)
  | .neg a => neg3 (nfD a)
  | .sub a b => add3 (nfD a) (neg3 (nfD b))
  | .pow a n => pw3 (nfD a) n

def vars3 : E → Bool
  | .var i => Nat.blt i 3
  | .zero => true
  | .one => true
  | .const _ => true
  | .add a b => vars3 a && vars3 b
  | .mul a b => vars3 a && vars3 b
  | .neg a => vars3 a
  | .sub a b => vars3 a && vars3 b
  | .pow a _ => vars3 a

theorem ev_one3 (x1 x2 x3 : R) : ev3 K x1 x2 x3 one3 = K.one := by
  show K.add (K.add (K.add (K.add (LibRing.castN K 1) (K.neg (LibRing.castN K 0))) (K.mul x3 K.zero)) (K.mul x2 K.zero))
    (K.mul x1 K.zero) = K.one
  show K.add (K.add (K.add (K.add (K.add K.one K.zero) (K.neg K.zero)) (K.mul x3 K.zero)) (K.mul x2 K.zero))
    (K.mul x1 K.zero) = K.one
  lib_ring

theorem ev_pw3 (x1 x2 x3 : R) (p : C3) : ∀ n, ev3 K x1 x2 x3 (pw3 p n) = pw K (ev3 K x1 x2 x3 p) n
  | 0 => ev_one3 K x1 x2 x3
  | n + 1 => by
    show ev3 K x1 x2 x3 (mul3 (pw3 p n) p) = K.mul (pw K (ev3 K x1 x2 x3 p) n) (ev3 K x1 x2 x3 p)
    rw [hmul3, ev_pw3 x1 x2 x3 p n]

theorem ev_var3 (ρ : Nat → R) : ∀ i, Nat.blt i 3 = true → ev3 K (ρ 0) (ρ 1) (ρ 2) (var3 i) = ρ i
  | 0, _ => by
    show K.add K.zero (K.mul (ρ 0) (K.add (K.add (K.add (K.add (K.add K.one K.zero) (K.neg K.zero)) (K.mul (ρ 2) K.zero))
      (K.mul (ρ 1) K.zero)) (K.mul (ρ 0) K.zero))) = ρ 0
    lib_ring
  | 1, _ => by
    show K.add (K.add K.zero (K.mul (ρ 1) (K.add (K.add (K.add (K.add K.one K.zero) (K.neg K.zero)) (K.mul (ρ 2) K.zero))
      (K.mul (ρ 1) K.zero)))) (K.mul (ρ 0) K.zero) = ρ 1
    lib_ring
  | 2, _ => by
    show K.add (K.add (K.add (K.add K.zero (K.neg K.zero)) (K.mul (ρ 2) (K.add (K.add (K.add K.one K.zero) (K.neg K.zero))
      (K.mul (ρ 2) K.zero)))) (K.mul (ρ 1) K.zero)) (K.mul (ρ 0) K.zero) = ρ 2
    lib_ring
  | _ + 3, h => absurd h (by intro e; cases e)

theorem ev_const (x1 x2 x3 : R) : ∀ c, ev3 K x1 x2 x3 (constD c) = castZ K c
  | .ofNat n => by
    show K.add (K.add (K.add (K.add (LibRing.castN K n) (K.neg K.zero)) (K.mul x3 K.zero)) (K.mul x2 K.zero))
      (K.mul x1 K.zero) = LibRing.castN K n
    generalize LibRing.castN K n = c; lib_ring
  | .negSucc n => by
    show K.add (K.add (K.add (K.add K.zero (K.neg (LibRing.castN K (n + 1)))) (K.mul x3 K.zero)) (K.mul x2 K.zero))
      (K.mul x1 K.zero) = K.neg (LibRing.castN K (n + 1))
    generalize LibRing.castN K (n + 1) = c; lib_ring

theorem eval_nfD (ρ : Nat → R) : ∀ e : E, vars3 e = true → eval K ρ e = ev3 K (ρ 0) (ρ 1) (ρ 2) (nfD e)
  | .var i, h => (ev_var3 K ρ i h).symm
  | .zero, _ => rfl
  | .one, _ => (ev_one3 K _ _ _).symm
  | .const c, _ => (ev_const K _ _ _ c).symm
  | .add a b, h => by
    show K.add (eval K ρ a) (eval K ρ b) = ev3 K (ρ 0) (ρ 1) (ρ 2) (add3 (nfD a) (nfD b))
    rw [hadd3, eval_nfD ρ a (RingZ.and_l h), eval_nfD ρ b (RingZ.and_r h)]
  | .mul a b, h => by
    show K.mul (eval K ρ a) (eval K ρ b) = ev3 K (ρ 0) (ρ 1) (ρ 2) (mul3 (nfD a) (nfD b))
    rw [hmul3, eval_nfD ρ a (RingZ.and_l h), eval_nfD ρ b (RingZ.and_r h)]
  | .neg a, h => by
    show K.neg (eval K ρ a) = ev3 K (ρ 0) (ρ 1) (ρ 2) (neg3 (nfD a))
    rw [hneg3, eval_nfD ρ a h]
  | .sub a b, h => by
    show K.add (eval K ρ a) (K.neg (eval K ρ b)) = ev3 K (ρ 0) (ρ 1) (ρ 2) (add3 (nfD a) (neg3 (nfD b)))
    rw [hadd3, hneg3, eval_nfD ρ a (RingZ.and_l h), eval_nfD ρ b (RingZ.and_r h)]
  | .pow a n, h => by
    show pw K (eval K ρ a) n = ev3 K (ρ 0) (ρ 1) (ρ 2) (pw3 (nfD a) n)
    rw [ev_pw3, eval_nfD ρ a h]

def check (e1 e2 : E) : Bool :=
  vars3 e1 && vars3 e2 && PolyBox.allT (PolyBox.allT (PolyBox.allT z0)) (nfD (.sub e1 e2))

/-- **soundness** -/
theorem sound (ρ : Nat → R) (e1 e2 : E) (h : check e1 e2 = true) : eval K ρ e1 = eval K ρ e2 := by
  have h12 := RingZ.and_l h
  have hv : vars3 (.sub e1 e2) = true := h12
  have z : eval K ρ (.sub e1 e2) = K.zero := by
    rw [eval_nfD K ρ _ hv]; exact hzz3 K _ _ _ _ (RingZ.and_r h)
  have e : eval K ρ e1 = K.add (eval K ρ (.sub e1 e2)) (eval K ρ e2) := by
    show eval K ρ e1 = K.add (K.add (eval K ρ e1) (K.neg (eval K ρ e2))) (eval K ρ e2)
    generalize eval K ρ e1 = a; generalize eval K ρ e2 = b; lib_ring
  rw [e, z]; exact K.zero_add _

end Nest

/-! ## homogeneous tensors as expressions (for the kernel check of a tensor against a polynomial) -/

section Link
variable {R : Type} (K : CRing R)

def toEB {C : Type} (cE : C → E) (X W : E) : List C → Nat → E
  | [], _ => .zero
  | c :: r, n => .add (.mul (cE c) (.pow W n)) (.mul X (toEB cE X W r (n - 1)))

theorem eval_toEB {C : Type} (cE : C → E) (ev : C → R) (ρ : Nat → R) (hc : ∀ c, eval K ρ (cE c) = ev c) (X W : E) :
    ∀ (a : List C) (n : Nat), eval K ρ (toEB cE X W a n) = PolyBox.evB K ev (eval K ρ X) (eval K ρ W) a n
  | [], _ => rfl
  | c :: r, n => by
    show K.add (K.mul (eval K ρ (cE c)) (pw K (eval K ρ W) n)) (K.mul (eval K ρ X) (eval K ρ (toEB cE X W r (n - 1)))) =
      K.add (K.mul (ev c) (pw K (eval K ρ W) n)) (K.mul (eval K ρ X) (PolyBox.evB K ev (eval K ρ X) (eval K ρ W) r (n - 1)))
    rw [hc, eval_toEB cE ev ρ hc X W r (n - 1)]

def c0E (a : Nat × Nat) : E := .sub (.const (Int.ofNat a.1)) (.const (Int.ofNat a.2))

theorem eval_c0E (ρ : Nat → R) (a : Nat × Nat) : eval K ρ (c0E a) = PolyBox.ev0 K a := rfl

def toE3 (X1 W1 X2 W2 X3 W3 : E) (n1 n2 n3 : Nat) (T : List (List (List (Nat × Nat)))) : E :=
  toEB (fun t2 => toEB (fun t3 => toEB c0E X3 W3 t3 n3) X2 W2 t2 n2) X1 W1 T n1

theorem eval_toE3 (ρ : Nat → R) (X1 W1 X2 W2 X3 W3 : E) (n1 n2 n3 : Nat) (T : List (List (List (Nat × Nat)))) :
    eval K ρ (toE3 X1 W1 X2 W2 X3 W3 n1 n2 n3 T) =
      PolyBox.evNest K (eval K ρ X1) (eval K ρ W1) (eval K ρ X2) (eval K ρ W2) (eval K ρ X3) (eval K ρ W3) n1 n2 n3 T :=
  eval_toEB K _ _ ρ (fun t2 => eval_toEB K _ _ ρ (fun t3 => eval_toEB K c0E (PolyBox.ev0 K) ρ (eval_c0E K ρ) X3 W3 t3 n3)
    X2 W2 t2 n2) X1 W1 T n1

end Link

/-! ## tests -/
section Tests
open LibRing
example : check (.pow (.add (.var 0) (.var 1)) 2)
    (.add (.add (.pow (.var 0) 2) (.mul (.const 2) (.mul (.var 0) (.var 1)))) (.pow (.var 1) 2)) = true := by decide
example : check (.mul (.sub (.var 2) (.const 3)) (.add (.var 2) (.const 3))) (.sub (.pow (.var 2) 2) (.const 9)) = true := by
  decide
end Tests

end RingD

#print axioms RingD.evP_mulP
#print axioms RingD.eval_nfD
#print axioms RingD.sound
#print axioms RingD.eval_toE3

/-
  ym/RingS — a sparse identity checker for ring expressions in three variables (var 0, var 1, var 2), for the large
  e8b-L2 identities where the dense checker RingD runs out of memory.
  A term (p, q, a, b, e) stands for (p − q)·x^a·y^b·z^e (Nat-pair coefficients, no subtraction on Nat).
  Polynomials are lists of terms; addition is a merge of exponent-sorted lists (with fuel, so the recursion is
  structural), so sums of sorted lists cost linear time.  Soundness does not depend on sortedness or on the fuel;
  sortedness only makes the check complete.
      check e1 e2 = true  →  eval ρ e1 = eval ρ e2
  Lean 4 core only, no axioms.
-/
import ym.RingD

namespace RingS

open DetChain LibRing

/-- a term (p, q, a, b, e) stands for (p − q)·x^a·y^b·z^e -/
structure T where
  p : Nat
  q : Nat
  a : Nat
  b : Nat
  e : Nat

/-- lexicographic order on the exponents (a, b, e) -/
def ltT (t s : T) : Bool :=
  Nat.blt t.a s.a || (Nat.beq t.a s.a && (Nat.blt t.b s.b || (Nat.beq t.b s.b && Nat.blt t.e s.e)))

def eqT (t s : T) : Bool := Nat.beq t.a s.a && (Nat.beq t.b s.b && Nat.beq t.e s.e)

def comb (t s : T) : T := ⟨t.p + s.p, t.q + s.q, t.a, t.b, t.e⟩

/-- merge of two lists with fuel n -/
def mg : Nat → List T → List T → List T
  | 0, l1, l2 => l1 ++ l2
  | _ + 1, [], l2 => l2
  | _ + 1, t :: l1, [] => t :: l1
  | n + 1, t :: l1, s :: l2 =>
    cond (ltT t s) (t :: mg n l1 (s :: l2))
      (cond (ltT s t) (s :: mg n (t :: l1) l2)
        (cond (eqT t s) (comb t s :: mg n l1 l2) (t :: mg n l1 (s :: l2))))

def add2 (l1 l2 : List T) : List T := mg (l1.length + l2.length) l1 l2

def mulT (t s : T) : T :=
  ⟨t.p * s.p + t.q * s.q, t.p * s.q + t.q * s.p, t.a + s.a, t.b + s.b, t.e + s.e⟩

def scale (t : T) : List T → List T
  | [] => []
  | s :: l => mulT t s :: scale t l

def mulS : List T → List T → List T
  | [], _ => []
  | t :: l, m => add2 (scale t m) (mulS l m)

def negS : List T → List T
  | [] => []
  | t :: l => ⟨t.q, t.p, t.a, t.b, t.e⟩ :: negS l

def oneS : List T := [⟨1, 0, 0, 0, 0⟩]

def powS (l : List T) : Nat → List T
  | 0 => oneS
  | n + 1 => mulS l (powS l n)

def constS : Int → List T
  | .ofNat n => [⟨n, 0, 0, 0, 0⟩]
  | .negSucc n => [⟨0, n + 1, 0, 0, 0⟩]

def varS : Nat → List T
  | 0 => [⟨1, 0, 1, 0, 0⟩]
  | i + 1 => match i with
    | 0 => [⟨1, 0, 0, 1, 0⟩]
    | j + 1 => match j with
      | 0 => [⟨1, 0, 0, 0, 1⟩]
      | _ + 1 => []

def nf : E → List T
  | .var i => varS i
  | .zero => []
  | .one => oneS
  | .const c => constS c
  | .add a b => add2 (nf a) (nf b)
  | .mul a b => mulS (nf a) (nf b)
  | .neg a => negS (nf a)
  | .sub a b => add2 (nf a) (negS (nf b))
  | .pow a n => powS (nf a) n

def allZ : List T → Bool
  | [] => true
  | t :: l => Nat.beq t.p t.q && allZ l

def check (e1 e2 : E) : Bool :=
  RingD.vars3 e1 && RingD.vars3 e2 && allZ (nf (.sub e1 e2))

section Sound
variable {R : Type} (K : CRing R)

def evT (x y z : R) (t : T) : R :=
  K.mul (sub K (castN K t.p) (castN K t.q)) (K.mul (K.mul (pw K x t.a) (pw K y t.b)) (pw K z t.e))

def evL (x y z : R) : List T → R
  | [] => K.zero
  | t :: l => K.add (evT K x y z t) (evL x y z l)

theorem evL_append (x y z : R) : ∀ l1 l2, evL K x y z (l1 ++ l2) = K.add (evL K x y z l1) (evL K x y z l2)
  | [], l2 => by show evL K x y z l2 = K.add K.zero _; generalize evL K x y z l2 = B; lib_ring
  | t :: l1, l2 => by
    show K.add (evT K x y z t) (evL K x y z (l1 ++ l2)) = K.add (K.add (evT K x y z t) (evL K x y z l1)) _
    rw [evL_append x y z l1 l2]
    generalize evT K x y z t = A; generalize evL K x y z l1 = B; generalize evL K x y z l2 = C; lib_ring

theorem beq_eq {m n : Nat} (h : Nat.beq m n = true) : m = n := Nat.eq_of_beq_eq_true h

theorem evT_comb (x y z : R) (t s : T) (h : eqT t s = true) :
    evT K x y z (comb t s) = K.add (evT K x y z t) (evT K x y z s) := by
  have ha : t.a = s.a := beq_eq (RingZ.and_l h)
  have hb : t.b = s.b := beq_eq (RingZ.and_l (RingZ.and_r h))
  have he : t.e = s.e := beq_eq (RingZ.and_r (RingZ.and_r h))
  show K.mul (sub K (castN K (t.p + s.p)) (castN K (t.q + s.q))) (K.mul (K.mul (pw K x t.a) (pw K y t.b)) (pw K z t.e))
    = K.add (K.mul (sub K (castN K t.p) (castN K t.q)) (K.mul (K.mul (pw K x t.a) (pw K y t.b)) (pw K z t.e)))
      (K.mul (sub K (castN K s.p) (castN K s.q)) (K.mul (K.mul (pw K x s.a) (pw K y s.b)) (pw K z s.e)))
  rw [← ha, ← hb, ← he, RingZ.castN_add, RingZ.castN_add]
  generalize castN K t.p = P1; generalize castN K s.p = P2; generalize castN K t.q = Q1; generalize castN K s.q = Q2
  generalize K.mul (K.mul (pw K x t.a) (pw K y t.b)) (pw K z t.e) = M
  lib_ring

theorem evL_mg (x y z : R) : ∀ n l1 l2, evL K x y z (mg n l1 l2) = K.add (evL K x y z l1) (evL K x y z l2)
  | 0, l1, l2 => evL_append K x y z l1 l2
  | _ + 1, [], l2 => by show evL K x y z l2 = K.add K.zero _; generalize evL K x y z l2 = B; lib_ring
  | _ + 1, t :: l1, [] => by
    show evL K x y z (t :: l1) = K.add (evL K x y z (t :: l1)) K.zero
    generalize evL K x y z (t :: l1) = B; lib_ring
  | n + 1, t :: l1, s :: l2 => by
    show evL K x y z (cond (ltT t s) (t :: mg n l1 (s :: l2))
      (cond (ltT s t) (s :: mg n (t :: l1) l2)
        (cond (eqT t s) (comb t s :: mg n l1 l2) (t :: mg n l1 (s :: l2))))) =
      K.add (K.add (evT K x y z t) (evL K x y z l1)) (K.add (evT K x y z s) (evL K x y z l2))
    cases h1 : ltT t s with
    | true =>
      show K.add (evT K x y z t) (evL K x y z (mg n l1 (s :: l2))) = _
      rw [evL_mg x y z n l1 (s :: l2)]
      show K.add (evT K x y z t) (K.add (evL K x y z l1) (K.add (evT K x y z s) (evL K x y z l2))) = _
      generalize evT K x y z t = A; generalize evL K x y z l1 = B; generalize evT K x y z s = C
      generalize evL K x y z l2 = D; lib_ring
    | false =>
      cases h2 : ltT s t with
      | true =>
        show K.add (evT K x y z s) (evL K x y z (mg n (t :: l1) l2)) = _
        rw [evL_mg x y z n (t :: l1) l2]
        show K.add (evT K x y z s) (K.add (K.add (evT K x y z t) (evL K x y z l1)) (evL K x y z l2)) = _
        generalize evT K x y z t = A; generalize evL K x y z l1 = B; generalize evT K x y z s = C
        generalize evL K x y z l2 = D; lib_ring
      | false =>
        cases h3 : eqT t s with
        | true =>
          show K.add (evT K x y z (comb t s)) (evL K x y z (mg n l1 l2)) = _
          rw [evL_mg x y z n l1 l2, evT_comb K x y z t s h3]
          generalize evT K x y z t = A; generalize evL K x y z l1 = B; generalize evT K x y z s = C
          generalize evL K x y z l2 = D; lib_ring
        | false =>
          show K.add (evT K x y z t) (evL K x y z (mg n l1 (s :: l2))) = _
          rw [evL_mg x y z n l1 (s :: l2)]
          show K.add (evT K x y z t) (K.add (evL K x y z l1) (K.add (evT K x y z s) (evL K x y z l2))) = _
          generalize evT K x y z t = A; generalize evL K x y z l1 = B; generalize evT K x y z s = C
          generalize evL K x y z l2 = D; lib_ring

theorem evL_add2 (x y z : R) (l1 l2 : List T) :
    evL K x y z (add2 l1 l2) = K.add (evL K x y z l1) (evL K x y z l2) :=
  evL_mg K x y z _ l1 l2

theorem pw_add (x : R) (a : Nat) : ∀ b, LibRing.pw K x (a + b) = K.mul (LibRing.pw K x a) (LibRing.pw K x b)
  | 0 => by
    show LibRing.pw K x a = K.mul (LibRing.pw K x a) K.one
    generalize LibRing.pw K x a = p; lib_ring
  | b + 1 => by
    show K.mul (LibRing.pw K x (a + b)) x = K.mul (LibRing.pw K x a) (K.mul (LibRing.pw K x b) x)
    rw [pw_add x a b]
    generalize LibRing.pw K x a = p; generalize LibRing.pw K x b = q; lib_ring

theorem evT_mulT (x y z : R) (t s : T) : evT K x y z (mulT t s) = K.mul (evT K x y z t) (evT K x y z s) := by
  show K.mul (sub K (castN K (t.p * s.p + t.q * s.q)) (castN K (t.p * s.q + t.q * s.p)))
      (K.mul (K.mul (pw K x (t.a + s.a)) (pw K y (t.b + s.b))) (pw K z (t.e + s.e))) =
    K.mul (K.mul (sub K (castN K t.p) (castN K t.q)) (K.mul (K.mul (pw K x t.a) (pw K y t.b)) (pw K z t.e)))
      (K.mul (sub K (castN K s.p) (castN K s.q)) (K.mul (K.mul (pw K x s.a) (pw K y s.b)) (pw K z s.e)))
  rw [RingZ.castN_add, RingZ.castN_add, RingZ.castN_mul, RingZ.castN_mul, RingZ.castN_mul, RingZ.castN_mul,
    pw_add, pw_add, pw_add]
  generalize castN K t.p = P1; generalize castN K s.p = P2; generalize castN K t.q = Q1; generalize castN K s.q = Q2
  generalize pw K x t.a = U1; generalize pw K x s.a = U2; generalize pw K y t.b = V1; generalize pw K y s.b = V2
  generalize pw K z t.e = W1; generalize pw K z s.e = W2
  lib_ring

theorem evL_scale (x y z : R) (t : T) : ∀ l, evL K x y z (scale t l) = K.mul (evT K x y z t) (evL K x y z l)
  | [] => by show K.zero = K.mul _ K.zero; generalize evT K x y z t = A; lib_ring
  | s :: l => by
    show K.add (evT K x y z (mulT t s)) (evL K x y z (scale t l)) = K.mul _ (K.add (evT K x y z s) (evL K x y z l))
    rw [evT_mulT, evL_scale x y z t l]
    generalize evT K x y z t = A; generalize evT K x y z s = B; generalize evL K x y z l = C; lib_ring

theorem evL_mulS (x y z : R) : ∀ l m, evL K x y z (mulS l m) = K.mul (evL K x y z l) (evL K x y z m)
  | [], m => by show K.zero = K.mul K.zero _; generalize evL K x y z m = A; lib_ring
  | t :: l, m => by
    show evL K x y z (add2 (scale t m) (mulS l m)) = K.mul (K.add (evT K x y z t) (evL K x y z l)) _
    rw [evL_add2, evL_scale, evL_mulS x y z l m]
    generalize evT K x y z t = A; generalize evL K x y z l = B; generalize evL K x y z m = C; lib_ring

theorem evL_negS (x y z : R) : ∀ l, evL K x y z (negS l) = K.neg (evL K x y z l)
  | [] => by show K.zero = K.neg K.zero; lib_ring
  | t :: l => by
    show K.add (K.mul (sub K (castN K t.q) (castN K t.p)) (K.mul (K.mul (pw K x t.a) (pw K y t.b)) (pw K z t.e)))
        (evL K x y z (negS l)) =
      K.neg (K.add (K.mul (sub K (castN K t.p) (castN K t.q)) (K.mul (K.mul (pw K x t.a) (pw K y t.b)) (pw K z t.e)))
        (evL K x y z l))
    rw [evL_negS x y z l]
    generalize castN K t.p = P; generalize castN K t.q = Q
    generalize K.mul (K.mul (pw K x t.a) (pw K y t.b)) (pw K z t.e) = M; generalize evL K x y z l = C; lib_ring

theorem evL_one (x y z : R) : evL K x y z oneS = K.one := by
  show K.add (K.mul (sub K (K.add K.one K.zero) K.zero) (K.mul (K.mul K.one K.one) K.one)) K.zero = K.one
  lib_ring

theorem evL_powS (x y z : R) (l : List T) : ∀ n, evL K x y z (powS l n) = pw K (evL K x y z l) n
  | 0 => evL_one K x y z
  | n + 1 => by
    show evL K x y z (mulS l (powS l n)) = K.mul (pw K (evL K x y z l) n) (evL K x y z l)
    rw [evL_mulS, evL_powS x y z l n]
    generalize evL K x y z l = A; generalize pw K A n = B; lib_ring

theorem evL_constS (x y z : R) : ∀ c, evL K x y z (constS c) = castZ K c
  | .ofNat n => by
    show K.add (K.mul (sub K (castN K n) K.zero) (K.mul (K.mul K.one K.one) K.one)) K.zero = castN K n
    generalize castN K n = C; lib_ring
  | .negSucc n => by
    show K.add (K.mul (sub K K.zero (castN K (n + 1))) (K.mul (K.mul K.one K.one) K.one)) K.zero
      = K.neg (castN K (n + 1))
    generalize castN K (n + 1) = C; lib_ring

theorem evL_varS (ρ : Nat → R) : ∀ i, Nat.blt i 3 = true → evL K (ρ 0) (ρ 1) (ρ 2) (varS i) = ρ i
  | 0, _ => by
    show K.add (K.mul (sub K (K.add K.one K.zero) K.zero) (K.mul (K.mul (K.mul K.one (ρ 0)) K.one) K.one)) K.zero = ρ 0
    lib_ring
  | 1, _ => by
    show K.add (K.mul (sub K (K.add K.one K.zero) K.zero) (K.mul (K.mul K.one (K.mul K.one (ρ 1))) K.one)) K.zero = ρ 1
    lib_ring
  | 2, _ => by
    show K.add (K.mul (sub K (K.add K.one K.zero) K.zero) (K.mul (K.mul K.one K.one) (K.mul K.one (ρ 2)))) K.zero = ρ 2
    lib_ring
  | _ + 3, h => absurd h (by intro e; cases e)

theorem eval_nf (ρ : Nat → R) : ∀ e : E, RingD.vars3 e = true → eval K ρ e = evL K (ρ 0) (ρ 1) (ρ 2) (nf e)
  | .var i, h => (evL_varS K ρ i h).symm
  | .zero, _ => rfl
  | .one, _ => (evL_one K _ _ _).symm
  | .const c, _ => (evL_constS K _ _ _ c).symm
  | .add a b, h => by
    show K.add (eval K ρ a) (eval K ρ b) = evL K (ρ 0) (ρ 1) (ρ 2) (add2 (nf a) (nf b))
    rw [evL_add2, eval_nf ρ a (RingZ.and_l h), eval_nf ρ b (RingZ.and_r h)]
  | .mul a b, h => by
    show K.mul (eval K ρ a) (eval K ρ b) = evL K (ρ 0) (ρ 1) (ρ 2) (mulS (nf a) (nf b))
    rw [evL_mulS, eval_nf ρ a (RingZ.and_l h), eval_nf ρ b (RingZ.and_r h)]
  | .neg a, h => by
    show K.neg (eval K ρ a) = evL K (ρ 0) (ρ 1) (ρ 2) (negS (nf a))
    rw [evL_negS, eval_nf ρ a h]
  | .sub a b, h => by
    show K.add (eval K ρ a) (K.neg (eval K ρ b)) = evL K (ρ 0) (ρ 1) (ρ 2) (add2 (nf a) (negS (nf b)))
    rw [evL_add2, evL_negS, eval_nf ρ a (RingZ.and_l h), eval_nf ρ b (RingZ.and_r h)]
  | .pow a n, h => by
    show pw K (eval K ρ a) n = evL K (ρ 0) (ρ 1) (ρ 2) (powS (nf a) n)
    rw [evL_powS, eval_nf ρ a h]

theorem evL_allZ (x y z : R) : ∀ l, allZ l = true → evL K x y z l = K.zero
  | [], _ => rfl
  | t :: l, h => by
    have hp : t.p = t.q := beq_eq (RingZ.and_l h)
    show K.add (K.mul (sub K (castN K t.p) (castN K t.q)) (K.mul (K.mul (pw K x t.a) (pw K y t.b)) (pw K z t.e)))
      (evL K x y z l) = K.zero
    rw [evL_allZ x y z l (RingZ.and_r h), hp]
    generalize castN K t.q = Q; generalize K.mul (K.mul (pw K x t.a) (pw K y t.b)) (pw K z t.e) = M; lib_ring

/-- **soundness** -/
theorem sound (ρ : Nat → R) (e1 e2 : E) (h : check e1 e2 = true) : eval K ρ e1 = eval K ρ e2 := by
  have h12 := RingZ.and_l h
  have hv : RingD.vars3 (.sub e1 e2) = true := h12
  have z : eval K ρ (.sub e1 e2) = K.zero := by
    rw [eval_nf K ρ _ hv]; exact evL_allZ K _ _ _ _ (RingZ.and_r h)
  have e : eval K ρ e1 = K.add (eval K ρ (.sub e1 e2)) (eval K ρ e2) := by
    show eval K ρ e1 = K.add (K.add (eval K ρ e1) (K.neg (eval K ρ e2))) (eval K ρ e2)
    generalize eval K ρ e1 = a; generalize eval K ρ e2 = b; lib_ring
  rw [e, z]; exact K.zero_add _

end Sound

theorem test1 : check (.mul (.add (.var 0) (.var 2)) (.sub (.var 0) (.var 2)))
    (.sub (.pow (.var 0) 2) (.pow (.var 2) 2)) = true := by decide +kernel

theorem test2 : check (.pow (.sub .one (.var 2)) 3)
    (.add (.add (.sub .one (.mul (.const 3) (.var 2))) (.mul (.const 3) (.pow (.var 2) 2))) (.neg (.pow (.var 2) 3)))
    = true := by decide +kernel

end RingS

#print axioms RingS.evL_mg
#print axioms RingS.evL_mulS
#print axioms RingS.eval_nf
#print axioms RingS.sound
#print axioms RingS.test1
#print axioms RingS.test2

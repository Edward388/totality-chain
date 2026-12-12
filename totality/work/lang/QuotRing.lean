/-
  lang/QuotRing — the quotient K/(F) of a commutative ring by a principal ideal, given canonical representatives
  (tool F5 of NFDom). Data (QData): F, a map pr : K → K with
      P1  x = pr x + Q F for some Q,        P2  x = y + W F ⇒ pr x = pr y.
  Elements are the fixed points of pr; the operations are pr of the operations of K. Every ring law holds because
  both sides are pr of elements differing by an explicit multiple of F (lib_ring).
    QData, Qt, idem, mk, ext, mk_eq, mk_self, mk_val     data, elements, normal form
    qadd, qmul, qneg, qzero, qone, qring                  the ring K/(F)
    mk_add, mk_mul, mk_pw                                 x ↦ mk x is a ring map
  Lean 4 core plus lib/RingTac and lang/Frobenius; proofs by hand (lib_ring), no axioms.
-/
import lib.RingTac
import lang.Frobenius

namespace QuotRing

/-- canonical representatives modulo F. -/
structure QData {R : Type} (K : DetChain.CRing R) where
  F : R
  pr : R → R
  P1 : ∀ x : R, Exists fun Q : R => x = K.add (pr x) (K.mul Q F)
  P2 : ∀ x y W : R, x = K.add y (K.mul W F) → pr x = pr y

section
variable {R : Type} (K : DetChain.CRing R) (D : QData K)

/-- the elements of K/(F): fixed points of pr. -/
def Qt : Type := { x : R // D.pr x = x }

theorem idem (x : R) : D.pr (D.pr x) = D.pr x :=
  match D.P1 x with
  | ⟨Q, hQ⟩ => D.P2 (D.pr x) x (K.neg Q) (
      calc D.pr x = K.add (K.add (D.pr x) (K.mul Q D.F)) (K.mul (K.neg Q) D.F) := by lib_ring
        _ = K.add x (K.mul (K.neg Q) D.F) := by rw [← hQ])

/-- the class of x. -/
def mk (x : R) : Qt K D := ⟨D.pr x, idem K D x⟩

theorem ext : ∀ a b : Qt K D, a.1 = b.1 → a = b
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

theorem mk_eq (x y W : R) (h : x = K.add y (K.mul W D.F)) : mk K D x = mk K D y :=
  ext K D _ _ (D.P2 x y W h)

theorem mk_self (a : Qt K D) : mk K D a.1 = a := ext K D _ _ a.2

theorem mk_val (x : R) : Exists fun Q : R => (mk K D x).1 = K.add x (K.mul Q D.F) :=
  match D.P1 x with
  | ⟨Q, hQ⟩ => ⟨K.neg Q,
      calc D.pr x = K.add (K.add (D.pr x) (K.mul Q D.F)) (K.mul (K.neg Q) D.F) := by lib_ring
        _ = K.add x (K.mul (K.neg Q) D.F) := by rw [← hQ]⟩

def qadd (a b : Qt K D) : Qt K D := mk K D (K.add a.1 b.1)
def qmul (a b : Qt K D) : Qt K D := mk K D (K.mul a.1 b.1)
def qneg (a : Qt K D) : Qt K D := mk K D (K.neg a.1)
def qzero : Qt K D := mk K D K.zero
def qone : Qt K D := mk K D K.one

theorem qadd_assoc (a b c : Qt K D) : qadd K D (qadd K D a b) c = qadd K D a (qadd K D b c) :=
  match mk_val K D (K.add a.1 b.1), mk_val K D (K.add b.1 c.1) with
  | ⟨Q1, h1⟩, ⟨Q2, h2⟩ => mk_eq K D _ _ (K.add Q1 (K.neg Q2)) (by
      show K.add (mk K D (K.add a.1 b.1)).1 c.1
        = K.add (K.add a.1 (mk K D (K.add b.1 c.1)).1) (K.mul (K.add Q1 (K.neg Q2)) D.F)
      rw [h1, h2]
      lib_ring)

theorem qadd_comm (a b : Qt K D) : qadd K D a b = qadd K D b a :=
  mk_eq K D _ _ K.zero (by lib_ring)

theorem qzero_add (a : Qt K D) : qadd K D (qzero K D) a = a :=
  match mk_val K D K.zero with
  | ⟨Q, h⟩ => (mk_eq K D _ a.1 Q (by
      show K.add (mk K D K.zero).1 a.1 = K.add a.1 (K.mul Q D.F)
      rw [h]
      lib_ring)).trans (mk_self K D a)

theorem qadd_neg (a : Qt K D) : qadd K D a (qneg K D a) = qzero K D :=
  match mk_val K D (K.neg a.1) with
  | ⟨Q, h⟩ => mk_eq K D _ _ Q (by
      show K.add a.1 (mk K D (K.neg a.1)).1 = K.add K.zero (K.mul Q D.F)
      rw [h]
      lib_ring)

theorem qmul_assoc (a b c : Qt K D) : qmul K D (qmul K D a b) c = qmul K D a (qmul K D b c) :=
  match mk_val K D (K.mul a.1 b.1), mk_val K D (K.mul b.1 c.1) with
  | ⟨Q1, h1⟩, ⟨Q2, h2⟩ => mk_eq K D _ _ (K.add (K.mul Q1 c.1) (K.neg (K.mul a.1 Q2))) (by
      show K.mul (mk K D (K.mul a.1 b.1)).1 c.1
        = K.add (K.mul a.1 (mk K D (K.mul b.1 c.1)).1) (K.mul (K.add (K.mul Q1 c.1) (K.neg (K.mul a.1 Q2))) D.F)
      rw [h1, h2]
      lib_ring)

theorem qmul_comm (a b : Qt K D) : qmul K D a b = qmul K D b a :=
  mk_eq K D _ _ K.zero (by lib_ring)

theorem qone_mul (a : Qt K D) : qmul K D (qone K D) a = a :=
  match mk_val K D K.one with
  | ⟨Q, h⟩ => (mk_eq K D _ a.1 (K.mul Q a.1) (by
      show K.mul (mk K D K.one).1 a.1 = K.add a.1 (K.mul (K.mul Q a.1) D.F)
      rw [h]
      lib_ring)).trans (mk_self K D a)

theorem qdistrib (a b c : Qt K D) :
    qmul K D a (qadd K D b c) = qadd K D (qmul K D a b) (qmul K D a c) :=
  match mk_val K D (K.add b.1 c.1), mk_val K D (K.mul a.1 b.1), mk_val K D (K.mul a.1 c.1) with
  | ⟨Q, h⟩, ⟨Q1, h1⟩, ⟨Q2, h2⟩ => mk_eq K D _ _ (K.add (K.mul a.1 Q) (K.neg (K.add Q1 Q2))) (by
      show K.mul a.1 (mk K D (K.add b.1 c.1)).1
        = K.add (K.add (mk K D (K.mul a.1 b.1)).1 (mk K D (K.mul a.1 c.1)).1)
            (K.mul (K.add (K.mul a.1 Q) (K.neg (K.add Q1 Q2))) D.F)
      rw [h, h1, h2]
      lib_ring)

/-- **K/(F) as a commutative ring**. -/
def qring : DetChain.CRing (Qt K D) where
  add := qadd K D
  mul := qmul K D
  neg := qneg K D
  zero := qzero K D
  one := qone K D
  add_assoc := qadd_assoc K D
  add_comm := qadd_comm K D
  zero_add := qzero_add K D
  add_neg := qadd_neg K D
  mul_assoc := qmul_assoc K D
  mul_comm := qmul_comm K D
  one_mul := qone_mul K D
  distrib := qdistrib K D

theorem mk_add (x y : R) : mk K D (K.add x y) = (qring K D).add (mk K D x) (mk K D y) :=
  match mk_val K D x, mk_val K D y with
  | ⟨Q1, h1⟩, ⟨Q2, h2⟩ => (mk_eq K D _ _ (K.neg (K.add Q1 Q2)) (by
      show K.add x y = K.add (K.add (mk K D x).1 (mk K D y).1) (K.mul (K.neg (K.add Q1 Q2)) D.F)
      rw [h1, h2]
      lib_ring))

theorem mk_mul (x y : R) : mk K D (K.mul x y) = (qring K D).mul (mk K D x) (mk K D y) :=
  match mk_val K D x, mk_val K D y with
  | ⟨Q1, h1⟩, ⟨Q2, h2⟩ => (mk_eq K D _ _ (K.neg (K.add (K.mul x Q2) (K.add (K.mul Q1 y) (K.mul Q1 (K.mul Q2 D.F))))) (by
      show K.mul x y = K.add (K.mul (mk K D x).1 (mk K D y).1)
        (K.mul (K.neg (K.add (K.mul x Q2) (K.add (K.mul Q1 y) (K.mul Q1 (K.mul Q2 D.F))))) D.F)
      rw [h1, h2]
      lib_ring))

theorem mk_pw (x : R) : ∀ n, mk K D (Frobenius.pw K x n) = Frobenius.pw (qring K D) (mk K D x) n
  | 0 => rfl
  | n + 1 => by
    show mk K D (K.mul (Frobenius.pw K x n) x) = (qring K D).mul (Frobenius.pw (qring K D) (mk K D x) n) (mk K D x)
    rw [mk_mul, mk_pw x n]

end

end QuotRing

#print axioms QuotRing.QData
#print axioms QuotRing.Qt
#print axioms QuotRing.idem
#print axioms QuotRing.mk
#print axioms QuotRing.ext
#print axioms QuotRing.mk_eq
#print axioms QuotRing.mk_self
#print axioms QuotRing.mk_val
#print axioms QuotRing.qadd
#print axioms QuotRing.qmul
#print axioms QuotRing.qneg
#print axioms QuotRing.qzero
#print axioms QuotRing.qone
#print axioms QuotRing.qadd_assoc
#print axioms QuotRing.qadd_comm
#print axioms QuotRing.qzero_add
#print axioms QuotRing.qadd_neg
#print axioms QuotRing.qmul_assoc
#print axioms QuotRing.qmul_comm
#print axioms QuotRing.qone_mul
#print axioms QuotRing.qdistrib
#print axioms QuotRing.qring
#print axioms QuotRing.mk_add
#print axioms QuotRing.mk_mul
#print axioms QuotRing.mk_pw

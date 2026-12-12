/-
  T333 piece Mot60. found/Mot60 -- the ring of polynomials in one variable over a commutative ring
  with a zero test is a commutative ring (so polynomial rings can be iterated, and the Sylvester
  determinant of Mot53 can be taken with polynomial coefficients).

  ZTest K: a sound zero test (isZ a = true gives a = 0, and isZ 0 = true). PolT Z: the coefficient
  lists without trailing zeros (trim l = l). mk l = trim l. Sum, negative and product are the
  trimmed raw operations of Mot58; zero is [] and one is mk [1]. Two trimmed forms are equal as soon
  as the raw lists are coefficient-equal (mk_eq, Mot57 trim_ext), so every ring law reduces to the
  coefficient laws of Mot58/Mot59 (assoc_add, comm_add, neg_add, polRing).
    * ZTest, PolT, mk, pAdd, pNeg, pMul, pZero, pOne, polRing;
    * mk_eq, mk_val, ext_mk, assoc_add, comm_add, neg_add.
  Written with ASCII forms only. CIC dependence: definitional proof irrelevance (equality of the
  subtype PolT by its list, Subtype.ext).
-/
import found.Mot59

namespace Found.Mot60

open DetChain (CRing)
open Found.Mot57 (coef Ext ext_symm ext_refl ext_trans trim trim_ext trim_trim ext_trim trim_nil coef_trim)
open Found.Mot58 (addR negR mulR coef_add coef_neg add_congr mul_congr_l mul_congr_r)
open Found.Mot59 (mul_add mul_comm' mul_assoc' one_mul)

/-- A sound zero test. -/
structure ZTest {R : Type} (K : CRing R) where
  isZ : R -> Bool
  sound : forall a, isZ a = true -> a = K.zero
  zero : isZ K.zero = true

section
variable {R : Type} (K : CRing R) (Z : ZTest K)

/-- Polynomials: coefficient lists without trailing zeros. -/
def PolT : Type := { l : List R // trim Z.isZ l = l }

def mk (l : List R) : PolT K Z := ⟨trim Z.isZ l, trim_trim K Z.isZ Z.sound Z.zero l⟩

def pAdd (p q : PolT K Z) : PolT K Z := mk K Z (addR K p.1 q.1)
def pNeg (p : PolT K Z) : PolT K Z := mk K Z (negR K p.1)
def pMul (p q : PolT K Z) : PolT K Z := mk K Z (mulR K p.1 q.1)
def pZero : PolT K Z := ⟨[], rfl⟩
def pOne : PolT K Z := mk K Z [K.one]

theorem mk_eq (x y : List R) (h : Ext K x y) : mk K Z x = mk K Z y :=
  Subtype.ext (trim_ext K Z.isZ Z.zero x y h)

theorem mk_val (p : PolT K Z) : mk K Z p.1 = p := Subtype.ext p.2

theorem ext_mk (l : List R) : Ext K (mk K Z l).1 l := ext_trim K Z.isZ Z.sound l

theorem assoc_add (a b c : List R) : Ext K (addR K (addR K a b) c) (addR K a (addR K b c)) := fun i => by
  rw [coef_add, coef_add, coef_add, coef_add, K.add_assoc]

theorem comm_add (a b : List R) : Ext K (addR K a b) (addR K b a) := fun i => by
  rw [coef_add, coef_add, K.add_comm]

theorem neg_add (a : List R) : Ext K (addR K a (negR K a)) [] := fun i => by
  rw [coef_add, coef_neg, K.add_neg]
  rfl

/-- The polynomial ring. -/
def polRing : CRing (PolT K Z) where
  add := pAdd K Z
  mul := pMul K Z
  neg := pNeg K Z
  zero := pZero K Z
  one := pOne K Z
  add_assoc := fun _ _ _ => mk_eq K Z _ _
    (ext_trans K _ _ _ (add_congr K _ _ _ _ (ext_mk K Z _) (ext_refl K _))
      (ext_trans K _ _ _ (assoc_add K _ _ _) (add_congr K _ _ _ _ (ext_refl K _) (ext_symm K _ _ (ext_mk K Z _)))))
  add_comm := fun _ _ => mk_eq K Z _ _ (comm_add K _ _)
  zero_add := fun a => mk_val K Z a
  add_neg := fun _ => Subtype.ext (trim_nil K Z.isZ Z.zero _
    (ext_trans K _ _ _ (add_congr K _ _ _ _ (ext_refl K _) (ext_mk K Z _)) (neg_add K _)))
  mul_assoc := fun _ _ _ => mk_eq K Z _ _
    (ext_trans K _ _ _ (mul_congr_l K _ _ _ (ext_mk K Z _))
      (ext_trans K _ _ _ (mul_assoc' K _ _ _) (mul_congr_r K _ _ (ext_symm K _ _ (ext_mk K Z _)) _)))
  mul_comm := fun _ _ => mk_eq K Z _ _ (mul_comm' K _ _)
  one_mul := fun a => (mk_eq K Z _ _ (ext_trans K _ _ _ (mul_congr_l K _ _ _ (ext_mk K Z _)) (one_mul K _))).trans
    (mk_val K Z a)
  distrib := fun _ _ _ => mk_eq K Z _ _
    (ext_trans K _ _ _ (mul_congr_r K _ _ (ext_mk K Z _) _)
      (ext_trans K _ _ _ (mul_add K _ _ _)
        (add_congr K _ _ _ _ (ext_symm K _ _ (ext_mk K Z _)) (ext_symm K _ _ (ext_mk K Z _)))))

end

end Found.Mot60

#print axioms Found.Mot60.mk_eq
#print axioms Found.Mot60.mk_val
#print axioms Found.Mot60.ext_mk
#print axioms Found.Mot60.assoc_add
#print axioms Found.Mot60.comm_add
#print axioms Found.Mot60.neg_add
#print axioms Found.Mot60.polRing

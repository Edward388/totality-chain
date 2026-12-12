/-
  lang/RatFieldT — ℚ as a field with a decidable zero test (ResEuclid.FieldT), and number fields ℚ[y]/(h) for
  h irreducible over ℚ as FieldT (lang/ResField). TowerExists step T4, number-field route: the gcd arguments of
  lang/GcdBeta and lang/PrimBeta need a zero test, which ℓ-adic layers lack; the layers K_m = ℚ_ℓ[y]/(h_m) are
  replaced by the number fields ℚ[y]/(h_m) (h_m irreducible over ℚ_ℓ, hence over ℚ), the ℓ-adic data being kept as
  root sequences (lang/AlgClos.RootSeq).
    isZN, isZI, isZI_sound         zero tests on Nat and Int
    isZQ, isZQ_sound, isZQ_zero    the zero test (numerator 0)
    ne_of_isZQ                     isZQ x = false ⇒ x ≠ 0
    ratFT                          ℚ as a FieldT (inverse LibRat.invQ)
    numField                       ℚ[y]/(h ++ [1]) as a FieldT for irreducible h ++ [1]
  Lean 4 core plus lib/RatField and lang/ResField; proofs by hand, no axioms.
-/
import lib.RatField
import lang.ResField

namespace RatFieldT

open LibRat
open ResEuclid (FieldT)
open Found.Mot60 (ZTest)

/-- zero test on Nat (non-overlapping patterns: an overlapping match pulls in propext). -/
def isZN : Nat → Bool
  | 0 => true
  | _ + 1 => false

/-- zero test on Int. -/
def isZI : Int → Bool
  | Int.ofNat n => isZN n
  | Int.negSucc _ => false

theorem isZI_sound : ∀ z : Int, isZI z = true → z = 0
  | Int.ofNat 0, _ => rfl
  | Int.ofNat (_ + 1), h => Bool.noConfusion h
  | Int.negSucc _, h => Bool.noConfusion h

/-- the zero test: the (reduced) numerator is 0. -/
def isZQ (x : Q) : Bool := isZI x.num

theorem isZQ_sound (x : Q) (h : isZQ x = true) : x = ratR.zero := zero_eq x (isZI_sound x.num h)

theorem isZQ_zero : isZQ ratR.zero = true := rfl

theorem ne_of_isZQ (x : Q) (h : isZQ x = false) : x ≠ zeroQ := fun e => by
  rw [e] at h
  exact Bool.noConfusion (h.symm.trans isZQ_zero)

/-- the zero test of ℚ. -/
def ratZ : ZTest ratR where
  isZ := isZQ
  sound := isZQ_sound
  zero := isZQ_zero

/-- **ℚ is a field with a zero test**. -/
def ratFT : FieldT ratR where
  Z := ratZ
  inv := invQ
  inv_mul a h := (ratR.mul_comm (invQ a) a).trans (mul_invQ a (ne_of_isZQ a h))

/-- **the number field ℚ[y]/(h ++ [1])** for h ++ [1] irreducible over ℚ. -/
def numField (h : List Q) (hI : ResField.Irr ratR ratFT h) : FieldT (PolQuot.qRing ratR ratFT h) :=
  ResField.resField ratR ratFT h hI

end RatFieldT

#print axioms RatFieldT.isZI_sound
#print axioms RatFieldT.isZQ_sound
#print axioms RatFieldT.isZQ_zero
#print axioms RatFieldT.ne_of_isZQ
#print axioms RatFieldT.ratFT
#print axioms RatFieldT.numField

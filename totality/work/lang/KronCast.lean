/-
  lang/KronCast — the cast ℤ → ℚ and integer coefficient lists over ℚ (Kronecker's factorisation over ℤ,
  TowerExists step T4, number-field route, step K6a). The cast is a ring map, so lang/KronUniq.factor_interp
  applies to it; a list of rationals coefficientwise equal to the cast of an integer polynomial g passes the
  integrality test, and its numerators are g coefficientwise.
    castQ, castQ_add, castQ_mul, castQ_zero, castQ_neg
                       z ↦ z/1, a ring map ℤ → ℚ
    castQ_num, castQ_den, castQ_inj
                       numerator z, denominator 1, injective
    isIntQ, int_of     denominator test; isIntQ q ⇒ q = castQ q.num
    coef_sub           all coefficients of p − q are 0 ⇒ coef p i = coef q i (any commutative ring)
    intL, numL         all entries integral; the list of numerators
    numL_of            coef qs i = castQ (cf g i) for all i ⇒ intL qs ∧ numL qs = g coefficientwise
    cast_numL          intL qs ⇒ coef qs i = castQ (cf (numL qs) i)
  Lean 4 core plus lang/RatFieldT, lang/KronUniq and lang/NumField; proofs by hand, no axioms.
-/
import lang.RatFieldT
import lang.KronUniq
import lang.NumField
import found.Mot57
import lib.IntRing
import lib.RingTac

namespace KronCast

open DetChain (CRing)
open LibRat (Q normQ addQ mulQ negQ zeroQ oneQ ratR absN Cop add_nn mul_nn neg_n normQ_eq_iff ofNat_mul_split
  ofNat_one_eq)
open LibPoly (addP mulC AllZ)
open Found.Mot57 (coef)
open NumField (ZP cf PEq)

/-- z as the reduced fraction z/1. -/
def castQ (z : Int) : Q := normQ z 1 (Nat.succ_pos 0)

/-- the reduced fraction z/1 written out. -/
def castR (z : Int) : Q := ⟨z, 1, Nat.succ_pos 0, fun _ _ h => LibGcd.dvd_one' h⟩

theorem castQ_eq (z : Int) : castQ z = castR z := (LibRat.self_norm (castR z)).symm

theorem castQ_num (z : Int) : (castQ z).num = z := congrArg Q.num (castQ_eq z)

theorem castQ_den (z : Int) : (castQ z).den = 1 := congrArg Q.den (castQ_eq z)

theorem castQ_inj (a b : Int) (h : castQ a = castQ b) : a = b :=
  (castQ_num a).symm.trans ((congrArg Q.num h).trans (castQ_num b))

theorem castQ_zero : castQ 0 = ratR.zero := rfl

theorem one_one : 0 < 1 * 1 := LibRat.mul_pos' (Nat.succ_pos 0) (Nat.succ_pos 0)

theorem add_ar (a b : Int) : (a + b) * Int.ofNat (1 * 1) = (a * Int.ofNat 1 + b * Int.ofNat 1) * Int.ofNat 1 := by
  rw [ofNat_mul_split, ofNat_one_eq]
  lib_int

theorem castQ_add (a b : Int) : castQ (a + b) = ratR.add (castQ a) (castQ b) :=
  ((normQ_eq_iff (a + b) (a * Int.ofNat 1 + b * Int.ofNat 1) 1 (1 * 1) (Nat.succ_pos 0) one_one).2
    (add_ar a b)).trans (add_nn a b 1 1 (Nat.succ_pos 0) (Nat.succ_pos 0)).symm

theorem castQ_mul (a b : Int) : castQ (a * b) = ratR.mul (castQ a) (castQ b) :=
  ((normQ_eq_iff (a * b) (a * b) 1 (1 * 1) (Nat.succ_pos 0) one_one).2 rfl).trans
    (mul_nn a b 1 1 (Nat.succ_pos 0) (Nat.succ_pos 0)).symm

theorem castQ_neg (a : Int) : castQ (-a) = ratR.neg (castQ a) := (neg_n a 1 (Nat.succ_pos 0)).symm

/-- the denominator is 1 (constructor matching). -/
def isOneN : Nat → Bool
  | 0 => false
  | n + 1 => (match n with
    | 0 => true
    | _ + 1 => false)

def isIntQ (q : Q) : Bool := isOneN q.den

theorem one_of_isOneN : ∀ n : Nat, isOneN n = true → n = 1
  | 0, h => Bool.noConfusion h
  | 1, _ => rfl
  | _ + 2, h => Bool.noConfusion h

theorem int_of (q : Q) (h : isIntQ q = true) : q = castQ q.num :=
  LibRat.Q_ext (castQ_num q.num).symm ((one_of_isOneN q.den h).trans (castQ_den q.num).symm)

theorem isIntQ_cast (z : Int) : isIntQ (castQ z) = true :=
  (congrArg isOneN (castQ_den z)).trans rfl

section Gen

variable {R : Type} (K : CRing R)

theorem eq_of_sub (a b : R) (h : K.add a (K.mul (K.neg K.one) b) = K.zero) : a = b :=
  calc a = K.add (K.add a (K.mul (K.neg K.one) b)) b := by lib_ring
    _ = K.add K.zero b := by rw [h]
    _ = b := by lib_ring

theorem zero_of_neg (b : R) (h : K.mul (K.neg K.one) b = K.zero) : K.zero = b :=
  calc K.zero = K.neg K.zero := by lib_ring
    _ = K.neg (K.mul (K.neg K.one) b) := by rw [h]
    _ = b := by lib_ring

theorem coef_nil_allZ : ∀ p : List R, AllZ K p → ∀ i, coef K p i = K.zero
  | [], _, _ => rfl
  | _ :: _, h, 0 => h.1
  | _ :: p, h, i + 1 => coef_nil_allZ p h.2 i

theorem allZ_mulC_neg : ∀ q : List R, AllZ K (mulC K (K.neg K.one) q) → ∀ i, K.zero = coef K q i
  | [], _, _ => rfl
  | _ :: _, h, 0 => zero_of_neg K _ h.1
  | _ :: q, h, i + 1 => allZ_mulC_neg q h.2 i

/-- **all coefficients of p − q are 0 ⇒ p and q agree coefficientwise**. -/
theorem coef_sub : ∀ p q : List R, AllZ K (KronUniq.subP K p q) → ∀ i, coef K p i = coef K q i
  | [], q, h, i => allZ_mulC_neg K q h i
  | a :: p, [], h, i => coef_nil_allZ K (a :: p) h i
  | _ :: _, _ :: _, h, 0 => eq_of_sub K _ _ h.1
  | _ :: p, _ :: q, h, i + 1 => coef_sub p q h.2 i

end Gen

/-- all entries are integral. -/
def intL : List Q → Bool
  | [] => true
  | q :: qs => isIntQ q && intL qs

/-- the numerators. -/
def numL (qs : List Q) : ZP := qs.map Q.num

theorem cf_nil (i : Nat) : cf [] i = 0 := rfl

theorem and_tt (a b : Bool) (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha; cases hb; rfl

/-- **a rational list equal to the cast of g is integral with numerators g**. -/
theorem numL_of : ∀ (qs : List Q) (g : ZP), (∀ i, coef ratR qs i = castQ (cf g i)) →
    intL qs = true ∧ PEq (numL qs) g
  | [], g, h => ⟨rfl, fun i => castQ_inj 0 (cf g i) (h i)⟩
  | q :: qs, [], h =>
    have hq : q = castQ 0 := h 0
    have ih := numL_of qs [] (fun i => h (i + 1))
    ⟨and_tt (isIntQ q) (intL qs) ((congrArg isIntQ hq).trans (isIntQ_cast 0)) ih.1,
     fun i => match i with
      | 0 => (congrArg Q.num hq).trans (castQ_num 0)
      | j + 1 => ih.2 j⟩
  | q :: qs, c :: g, h =>
    have hq : q = castQ c := h 0
    have ih := numL_of qs g (fun i => h (i + 1))
    ⟨and_tt (isIntQ q) (intL qs) ((congrArg isIntQ hq).trans (isIntQ_cast c)) ih.1,
     fun i => match i with
      | 0 => (congrArg Q.num hq).trans (castQ_num c)
      | j + 1 => ih.2 j⟩

theorem and_left : ∀ a b : Bool, (a && b) = true → a = true
  | true, _, _ => rfl
  | false, _, h => Bool.noConfusion h

theorem and_right : ∀ a b : Bool, (a && b) = true → b = true
  | true, _, h => h
  | false, _, h => Bool.noConfusion h

/-- **an integral rational list is the cast of its numerators**. -/
theorem cast_numL : ∀ qs : List Q, intL qs = true → ∀ i, coef ratR qs i = castQ (cf (numL qs) i)
  | [], _, _ => rfl
  | q :: qs, h, 0 => int_of q (and_left (isIntQ q) (intL qs) h)
  | q :: qs, h, i + 1 => cast_numL qs (and_right (isIntQ q) (intL qs) h) i

end KronCast

#print axioms KronCast.castQ
#print axioms KronCast.castR
#print axioms KronCast.castQ_eq
#print axioms KronCast.castQ_num
#print axioms KronCast.castQ_den
#print axioms KronCast.castQ_inj
#print axioms KronCast.castQ_zero
#print axioms KronCast.one_one
#print axioms KronCast.add_ar
#print axioms KronCast.castQ_add
#print axioms KronCast.castQ_mul
#print axioms KronCast.castQ_neg
#print axioms KronCast.isOneN
#print axioms KronCast.isIntQ
#print axioms KronCast.one_of_isOneN
#print axioms KronCast.int_of
#print axioms KronCast.isIntQ_cast
#print axioms KronCast.eq_of_sub
#print axioms KronCast.zero_of_neg
#print axioms KronCast.coef_nil_allZ
#print axioms KronCast.allZ_mulC_neg
#print axioms KronCast.coef_sub
#print axioms KronCast.intL
#print axioms KronCast.numL
#print axioms KronCast.cf_nil
#print axioms KronCast.and_tt
#print axioms KronCast.numL_of
#print axioms KronCast.and_left
#print axioms KronCast.and_right
#print axioms KronCast.cast_numL

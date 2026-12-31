/-
  lib/CastZ.lean — T46 shared library, cycle 54: the image map castZ of the integers is a ring homomorphism.

  K : DetChain.CRing R, LibRing.castZ K : Int → R:
    castZ_sNN        castZ (subNatNat m n) = castN m − castN n
    castZ_repr       castZ x = castN (pos x) − castN (ng x)
    castZ_add        castZ (x + y) = castZ x + castZ y
    castZ_mul        castZ (x y) = castZ x · castZ y
    castZ_neg        castZ (−x) = −castZ x
    castZ_sum        castZ (Σ fᵢ) = Σ castZ fᵢ
  (For transporting integer-valued counts and character sums to any ring. Built on IntRing's add_pn, mul_pn and Frob.castN_mul.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Frob

namespace LibCastZ
open DetChain LibRing LibInt LibSum

variable {R : Type} (K : CRing R)

theorem castZ_sNN : ∀ m n : Nat, castZ K (Int.subNatNat m n) = sub K (castN K m) (castN K n)
  | m, 0 => by rw [sNN_zero]; show castN K m = sub K (castN K m) K.zero; lib_ring
  | 0, n + 1 => by
    show K.neg (castN K (n + 1)) = sub K K.zero (castN K (n + 1)); lib_ring
  | m + 1, n + 1 => by
    rw [show Int.subNatNat (m + 1) (n + 1) = Int.subNatNat m n from sNN_add_k m n 1, castZ_sNN m n]
    show sub K (castN K m) (castN K n) = sub K (K.add K.one (castN K m)) (K.add K.one (castN K n))
    lib_ring

theorem castZ_repr (x : Int) : castZ K x = sub K (castN K (pos x)) (castN K (ng x)) := by
  conv => lhs; rw [LibInt.repr x]
  exact castZ_sNN K _ _

theorem castZ_add (x y : Int) : castZ K (x + y) = K.add (castZ K x) (castZ K y) := by
  rw [add_pn, castZ_sNN, castZ_repr K x, castZ_repr K y, LibBinom.castN_add, LibBinom.castN_add]
  lib_ring

theorem castZ_mul (x y : Int) : castZ K (x * y) = K.mul (castZ K x) (castZ K y) := by
  rw [mul_pn, castZ_sNN, castZ_repr K x, castZ_repr K y, LibBinom.castN_add, LibBinom.castN_add,
    LibFrob.castN_mul, LibFrob.castN_mul, LibFrob.castN_mul, LibFrob.castN_mul]
  lib_ring

theorem castZ_neg (x : Int) : castZ K (-x) = K.neg (castZ K x) := by
  rw [neg_pn, castZ_sNN, castZ_repr K x]; lib_ring

theorem castZ_sum {A : Type} (f : A → Int) : ∀ l : List A,
    castZ K (sum (toSemi intR) f l) = sum (toSemi K) (fun a => castZ K (f a)) l
  | [] => rfl
  | a :: l => by
    show castZ K (f a + sum (toSemi intR) f l) = K.add (castZ K (f a)) (sum (toSemi K) (fun a => castZ K (f a)) l)
    rw [castZ_add, castZ_sum f l]

end LibCastZ

#print axioms LibCastZ.castZ_sNN
#print axioms LibCastZ.castZ_add
#print axioms LibCastZ.castZ_mul
#print axioms LibCastZ.castZ_neg
#print axioms LibCastZ.castZ_sum

#print axioms LibCastZ.castZ_repr

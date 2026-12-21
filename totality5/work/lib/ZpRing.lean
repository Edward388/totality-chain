/-
  lib/ZpRing.lean — T46 shared library: Z/p (LibMod.znR k, p = k + 1) as an input to the characteristic-p ring
  results, and transport of equalities between castN and remainders.
    zp_char        castN p = 0 in Z/p
    zp_one_ne      1 ≠ 0 in Z/(j+2)
    castN_eq_md    castN a = castN b ⇒ a mod p = b mod p
    castN_of_md    a mod p = b mod p ⇒ castN a = castN b
    castN_pow      castN (a^m) = (castN a)^m        (any commutative ring)
    castN_zero_md  castN a = 0 ⇒ a mod p = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LegMulRing

namespace LibZpRing
open DetChain LibRing LibMod LibZp

theorem zp_char (k : Nat) : castN (znR k) (k + 1) = (znR k).zero :=
  eq_zero_of_val k ((LibFermat.castN_val k (k + 1)).trans (md_zero_of_dvd (pos k) ⟨1, by lib_nat⟩))

theorem zp_one_ne (j : Nat) : (znR (j + 1)).one ≠ (znR (j + 1)).zero := fun e => by
  have h := congrArg Subtype.val e
  have h1 : (znR (j + 1)).one.val = 1 := md_of_lt (pos (j + 1)) (Nat.succ_lt_succ (Nat.zero_lt_succ j))
  rw [h1] at h
  exact Nat.noConfusion h

theorem castN_eq_md (k : Nat) {a b : Nat} (h : castN (znR k) a = castN (znR k) b) : md (k + 1) a = md (k + 1) b :=
  (LibFermat.castN_val k a).symm.trans ((congrArg Subtype.val h).trans (LibFermat.castN_val k b))

theorem castN_of_md (k : Nat) {a b : Nat} (h : md (k + 1) a = md (k + 1) b) : castN (znR k) a = castN (znR k) b :=
  ext k (by rw [LibFermat.castN_val, LibFermat.castN_val, h])

theorem castN_zero_md (k : Nat) {a : Nat} (h : castN (znR k) a = (znR k).zero) : md (k + 1) a = 0 :=
  (LibFermat.castN_val k a).symm.trans (val_of_eq_zero k h)

theorem castN_pow {R : Type} (K : CRing R) (a : Nat) : ∀ m : Nat, castN K (a ^ m) = pw K (castN K a) m
  | 0 => by show K.add K.one K.zero = K.one; lib_ring
  | m + 1 => by
    rw [show a ^ (m + 1) = a ^ m * a from rfl, LibFrob.castN_mul, castN_pow K a m]; rfl

end LibZpRing

#print axioms LibZpRing.zp_char
#print axioms LibZpRing.zp_one_ne
#print axioms LibZpRing.castN_eq_md
#print axioms LibZpRing.castN_of_md
#print axioms LibZpRing.castN_zero_md
#print axioms LibZpRing.castN_pow

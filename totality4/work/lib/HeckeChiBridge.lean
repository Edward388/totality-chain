/-
  lib/HeckeChiBridge.lean — T46 shared library (G1458): Hecke eigenvalue sequences are SU(2)/GL(2) characters.

    us_chi        LibHeckePowOp.us l c r = LibSU2Char.chi l c r   (both: 1, l, l·x(r+1) − c·x(r))
    hkr_eig_chi   a T_p-eigenvector (eigenvalue l, factor c) has T_{p^r}-eigenvalue χ_r(l, c)
  So the character tools (Clebsch-Gordan cg_char, Satake forms, pow_chi) apply to the eigenvalues of T_{p^r}.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckePowOp
import lib.SU2Char

namespace LibHeckeChiBridge
open DetChain LibRing LibHeckeOp LibHeckePowOp LibSU2Char LibPow2

variable {R : Type} (K : CRing R)

theorem us_chi2 (l c : R) : ∀ r, us K l c r = chi K l c r ∧ us K l c (r + 1) = chi K l c (r + 1)
  | 0 => ⟨rfl, by
      show l = (uw K l c 1).1
      show l = K.add (K.mul l K.one) (K.neg (K.mul c K.zero))
      lib_ring⟩
  | r + 1 => by
    obtain ⟨ih0, ih1⟩ := us_chi2 l c r
    refine ⟨ih1, ?_⟩
    show K.add (K.mul l (us K l c (r + 1))) (K.neg (K.mul c (us K l c r))) = chi K l c (r + 2)
    rw [chi_rec, ih0, ih1]

theorem us_chi (l c : R) (r : Nat) : us K l c r = chi K l c r := (us_chi2 K l c r).1

theorem hkr_eig_chi (p : Nat) (c l : R) (a : Nat → R) (heig : ∀ n, hk K p c a n = K.mul l (a n)) (r n : Nat) :
    hkr K p c r a n = K.mul (chi K l c r) (a n) := by
  rw [hkr_eig K p c l a heig r n, us_chi]

end LibHeckeChiBridge

#print axioms LibHeckeChiBridge.us_chi
#print axioms LibHeckeChiBridge.hkr_eig_chi

#print axioms LibHeckeChiBridge.us_chi2

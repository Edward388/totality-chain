/-
  lib/ValOneMinus.lean — T46 shared library (G1652): an element of ℤ[ζ_ℓ] divisible by every power of (1 − ζ) is 0.

    nat_lt_pow      2 ≤ l ⇒ a < l^a
    int_zero_pows   x ∈ l^r ℤ for every r ⇒ x = 0
    castN_phi       castN ℓ = the constant ℓ in ℤ[ζ_ℓ]
    castN_pw        castN(a)^r = castN(a^r)
    one_sub_pow_ell (1 − ζ)^(ℓ r) = ℓ^r · W
    val_zero        (∀ m, (1 − ζ)^m ∣ A) ⇒ A = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FrobEll
import lib.IntZeroAllP
import lib.NormHom
import lib.LucasDbl

namespace LibValOneMinus
open DetChain LibRing LibSum LibSemi LibTPoly LibKumFrob LibMonicQuot LibPhiRed

theorem nat_lt_pow (l : Nat) (hl : 2 ≤ l) : ∀ a, a < l ^ a
  | 0 => Nat.zero_lt_one
  | a + 1 => by
    have ih := nat_lt_pow l hl a
    have h1 : l ^ a * 2 ≤ l ^ a * l := Nat.mul_le_mul_left (l ^ a) hl
    have h2 : l ^ a * 2 = l ^ a + l ^ a := Nat.mul_two (l ^ a)
    show a + 1 < l ^ a * l
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le ih (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le a) ih))) (h2 ▸ h1)

theorem int_zero_pows (l : Nat) (hl : 2 ≤ l) (x : Int) (h : ∀ r, ∃ q : Int, x = LibInt.intR.mul q (Int.ofNat (l ^ r))) : x = 0 := by
  have hlt := nat_lt_pow l hl x.natAbs
  obtain ⟨q, hq⟩ := h x.natAbs
  revert hlt hq
  cases l ^ x.natAbs with
  | zero => intro hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ p' => intro hlt hq; exact LibIntZeroAllP.small_mul p' x q hlt hq

variable (n : Nat)

theorem castN_phi (m : Nat) : castN (phiR n) m = mono LibInt.intR n 0 (Int.ofNat m) := by
  rw [← LibTracePhi.castN_int m]
  exact (LibHeckeHom.hom_castN LibInt.intR (phiR n) _ (LibNormHom.c0_hom LibInt.intR n (phig n) (phig_supp n)) m).symm

theorem castN_pw (a : Nat) : ∀ r, pw (phiR n) (castN (phiR n) a) r = castN (phiR n) (a ^ r)
  | 0 => by show (phiR n).one = (phiR n).add (phiR n).one (phiR n).zero; lib_ring
  | r + 1 => by
    show (phiR n).mul (pw (phiR n) (castN (phiR n) a) r) (castN (phiR n) a) = castN (phiR n) (a ^ r * a)
    rw [castN_pw a r, LibFrob.castN_mul]

theorem one_sub_pow_ell (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) (r : Nat) :
    ∃ W : TP Int n, pw (phiR n) (LibNormOneMinus.oneSubT n) ((n + 2) * r) = (phiR n).mul (castN (phiR n) ((n + 2) ^ r)) W := by
  obtain ⟨W, hW⟩ := LibFrobEll.one_sub_ell n hn hl
  refine ⟨pw (phiR n) W r, ?_⟩
  rw [LibEuler.pw_mul_r, hW, LibLucasDbl.mul_pw' (phiR n), castN_pw]

/-- **(∀ m, (1 − ζ)^m ∣ A) ⇒ A = 0.** -/
theorem val_zero (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) (A : TP Int n)
    (h : ∀ m, ∃ B : TP Int n, A = (phiR n).mul (pw (phiR n) (LibNormOneMinus.oneSubT n) m) B) : A = (phiR n).zero := by
  refine tp_ext LibInt.intR n _ _ (fun i hi => ?_)
  rw [show coeff LibInt.intR n (phiR n).zero i = 0 from coeff_build LibInt.intR n _ i hi]
  refine int_zero_pows (n + 2) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n))) _ (fun r => ?_)
  obtain ⟨B, hB⟩ := h ((n + 2) * r)
  obtain ⟨W, hW⟩ := one_sub_pow_ell n hn hl r
  refine ⟨coeff LibInt.intR n ((phiR n).mul W B) i, ?_⟩
  rw [hB, hW, (phiR n).mul_assoc, castN_phi]
  show coeff LibInt.intR n ((qR LibInt.intR n (phig n) (phig_supp n)).mul (mono LibInt.intR n 0 (Int.ofNat ((n + 2) ^ r))) ((phiR n).mul W B)) i = _
  rw [LibQNorm.coeff_cmul]
  exact LibInt.intR.mul_comm _ _

end LibValOneMinus

#print axioms LibValOneMinus.nat_lt_pow
#print axioms LibValOneMinus.int_zero_pows
#print axioms LibValOneMinus.castN_phi
#print axioms LibValOneMinus.castN_pw
#print axioms LibValOneMinus.one_sub_pow_ell
#print axioms LibValOneMinus.val_zero

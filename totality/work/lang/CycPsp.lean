/-
  lang/CycPsp — T49 (general ℓ = m + 1): **exponents of the character χ ∈ ℤ[C_ℓ] reduce modulo ℓ**:
    nsm_ell     (ℓq)·d = 0 in 𝔽_ℓ
    psp_ell     χ(x)^(a + 1 + ℓq) = χ(x)^(a + 1)       (x = 0 included, exponent ≥ 1)
  Used to rewrite the conjugates A(χ^c) = ∏ J(χ^(ci), χ^c) with reduced exponents ci mod ℓ.
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.CycPrim
import lang.Teich
import lib.Semi

namespace CycPsp

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob CharSumGen
open FiniteRecChain (ite_pos' ite_neg')

variable (m : Nat)

theorem nsm_ell (q : Nat) (d : Zp m) : nsm (ring m) ((m + 1) * q) d = (ring m).zero := by
  rw [nsm_mul_nat, Teich.nsm_one_mul (ring m) (m + 1) d, ZMod.char_p m,
    show (ring m).mul (ring m).zero d = (ring m).zero by lib_ring, Teich.nsm_zero]

/-- **χ(x)^(a + 1 + ℓq) = χ(x)^(a + 1)**. -/
theorem psp_ell (j : Nat) (g : Zp (j + 1 + 1)) (a q : Nat) (x : Zp (j + 1 + 1)) :
    psp (gring LibInt.intR m) j (CycPrim.chi m j g) (a + 1 + (m + 1) * q) x =
      psp (gring LibInt.intR m) j (CycPrim.chi m j g) (a + 1) x := by
  show pw (gring LibInt.intR m) (CycPrim.chi m j g x) (a + 1 + (m + 1) * q) = pw (gring LibInt.intR m) (CycPrim.chi m j g x) (a + 1)
  unfold CycPrim.chi
  by_cases hx : x = (ring (j + 1 + 1)).zero
  · rw [ite_pos' _ _ hx, show a + 1 + (m + 1) * q = (a + (m + 1) * q) + 1 by lib_nat,
      GroupRingFrob.pw_zero_succ' (gring LibInt.intR m) (a + (m + 1) * q), GroupRingFrob.pw_zero_succ' (gring LibInt.intR m) a]
  · rw [ite_neg' _ _ hx, mono_pow, mono_pow,
      Frobenius.nsm_add (ring m) (a + 1) ((m + 1) * q) (mk m (DLogF.dlog (j + 1) g x)), nsm_ell m q,
      show (ring m).add (nsm (ring m) (a + 1) (mk m (DLogF.dlog (j + 1) g x))) (ring m).zero =
        nsm (ring m) (a + 1) (mk m (DLogF.dlog (j + 1) g x)) by lib_ring]
    exact congrArg (mono LibInt.intR m (nsm (ring m) (a + 1) (mk m (DLogF.dlog (j + 1) g x))))
      ((NthEis.pw_one LibInt.intR (a + 1 + (m + 1) * q)).trans (NthEis.pw_one LibInt.intR (a + 1)).symm)

end CycPsp

#print axioms CycPsp.nsm_ell
#print axioms CycPsp.psp_ell

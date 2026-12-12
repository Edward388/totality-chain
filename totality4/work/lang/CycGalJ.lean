/-
  lang/CycGalJ — T49 (general ℓ): **the Galois action on the character and its Jacobi sums in ℤ[C_ℓ]**.
  With χ(x) = [dlog x] (CycPrim) and σ_c (CycGal, c = c'·1, c·d = 1):
    mono_mul_nsm   [a]·(c'·1) = c'·a in 𝔽_ℓ
    gsig_chi       σ_c(χ(x)) = χ(x)^c'                    (c' ≥ 1)
    gsig_j2        σ_c J(χ^a, χ^b) = J(χ^(ac'), χ^(bc'))
    gsig_jpr       σ_c ∏_(i ≤ k) J(χ^i, χ) = ∏_(i ≤ k) J((χ^c')^i, χ^c')
  so the conjugates of A are the elements A built from the characters χ^c' — the Galois structure used for the
  Stickelberger factorisation of A (ℓ = 5: Quint11).
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.CycGal
import lang.CycPrim
import lang.Teich

namespace CycGalJ

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob CharSumGen
open FiniteRecChain (ite_pos' ite_neg')

variable (m : Nat)

theorem mono_mul_nsm (a : Zp m) (c' : Nat) : (ring m).mul a (nsm (ring m) c' (ring m).one) = nsm (ring m) c' a := by
  rw [Teich.nsm_one_mul (ring m) c' a]
  lib_ring

variable (j : Nat) (g : Zp (j + 1 + 1)) (c d : Zp m) (hcd : (ring m).mul c d = (ring m).one)

include hcd in
/-- **σ_c(χ(x)) = χ(x)^c'** for c = c'·1, c' ≥ 1. -/
theorem gsig_chi (c' : Nat) (hc : c = nsm (ring m) (c' + 1) (ring m).one) (x : Zp (j + 1 + 1)) :
    CycGal.gsig LibInt.intR m d (CycPrim.chi m j g x) = pw (gring LibInt.intR m) (CycPrim.chi m j g x) (c' + 1) := by
  unfold CycPrim.chi
  by_cases hx : x = (ring (j + 1 + 1)).zero
  · rw [ite_pos' _ _ hx]
    exact (CycGal.gsig_zero LibInt.intR m d).trans (GroupRingFrob.pw_zero_succ' (gring LibInt.intR m) c').symm
  · rw [ite_neg' _ _ hx, CycGal.gsig_mono LibInt.intR m c d hcd, mono_pow, hc, mono_mul_nsm]
    exact congrArg (mono LibInt.intR m _) (NthEis.pw_one LibInt.intR (c' + 1)).symm

include hcd in
/-- **σ_c J(χ^a, χ^b) = J(χ^(ac'), χ^(bc'))**. -/
theorem gsig_j2 (c' : Nat) (hc : c = nsm (ring m) (c' + 1) (ring m).one) (a b : Nat) :
    CycGal.gsig LibInt.intR m d (J2 (gring LibInt.intR m) j (psp (gring LibInt.intR m) j (CycPrim.chi m j g) a)
        (psp (gring LibInt.intR m) j (CycPrim.chi m j g) b)) =
      J2 (gring LibInt.intR m) j (psp (gring LibInt.intR m) j (CycPrim.chi m j g) ((c' + 1) * a))
        (psp (gring LibInt.intR m) j (CycPrim.chi m j g) ((c' + 1) * b)) := by
  rw [JprHom.j2_map (gring LibInt.intR m) (gring LibInt.intR m) (CycGal.gsig LibInt.intR m d) j
    (CycGal.gsig_add LibInt.intR m d) (CycGal.gsig_zero LibInt.intR m d) (CycGal.gsig_mul LibInt.intR m c d hcd)]
  apply EisBridge.j2_congr
  · intro x
    show CycGal.gsig LibInt.intR m d (pw (gring LibInt.intR m) (CycPrim.chi m j g x) a) =
      pw (gring LibInt.intR m) (CycPrim.chi m j g x) ((c' + 1) * a)
    rw [JprHom.map_pw (gring LibInt.intR m) (gring LibInt.intR m) _ (CycGal.gsig_mul LibInt.intR m c d hcd)
      (CycGal.gsig_one LibInt.intR m c d hcd), gsig_chi m j g c d hcd c' hc x, TwoPower.pwpow]
  · intro x
    show CycGal.gsig LibInt.intR m d (pw (gring LibInt.intR m) (CycPrim.chi m j g x) b) =
      pw (gring LibInt.intR m) (CycPrim.chi m j g x) ((c' + 1) * b)
    rw [JprHom.map_pw (gring LibInt.intR m) (gring LibInt.intR m) _ (CycGal.gsig_mul LibInt.intR m c d hcd)
      (CycGal.gsig_one LibInt.intR m c d hcd), gsig_chi m j g c d hcd c' hc x, TwoPower.pwpow]

include hcd in
/-- **σ_c of the Jacobi product is the Jacobi product of χ^c'**. -/
theorem gsig_jpr (c' : Nat) (hc : c = nsm (ring m) (c' + 1) (ring m).one) (k : Nat) :
    CycGal.gsig LibInt.intR m d (jpr (gring LibInt.intR m) j (CycPrim.chi m j g) k) =
      jpr (gring LibInt.intR m) j (psp (gring LibInt.intR m) j (CycPrim.chi m j g) (c' + 1)) k := by
  rw [JprHom.jpr_map (gring LibInt.intR m) (gring LibInt.intR m) (CycGal.gsig LibInt.intR m d) j
    (CycGal.gsig_add LibInt.intR m d) (CycGal.gsig_zero LibInt.intR m d) (CycGal.gsig_mul LibInt.intR m c d hcd)
    (CycGal.gsig_one LibInt.intR m c d hcd)]
  exact EisBridge.jpr_congr (gring LibInt.intR m) j _ _ (gsig_chi m j g c d hcd c' hc) k

end CycGalJ

#print axioms CycGalJ.mono_mul_nsm
#print axioms CycGalJ.gsig_chi
#print axioms CycGalJ.gsig_j2
#print axioms CycGalJ.gsig_jpr

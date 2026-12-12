/-
  lang/CycAP1 — T49/T53 (general ℓ = m + 1): **the primary element A = ∏_(i ≤ k+1) J(χ^i, χ)·χ(−1) ∈ ℤ[C_ℓ] lies in P_1**
  (k + 3 ≤ ℓ, e.g. k + 1 = ℓ − 2): its last factor J(χ^(k+1), χ) does (CycStickAB, (k + 1) + 1 < ℓ), and ι is multiplicative.
    j2_chi1      J(χ^a, χ) = J(χ^a, χ^1)
    cyc_A_P1     ι(A) = 0
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.CycStickAB

namespace CycAP1

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob CharSumGen

theorem j2_chi1 (k j : Nat) (g : Zp (j + 1 + 1)) (a : Nat) :
    J2 (gring LibInt.intR (k + 1)) j (psp (gring LibInt.intR (k + 1)) j (CycPrim.chi (k + 1) j g) a) (CycPrim.chi (k + 1) j g) =
      J2 (gring LibInt.intR (k + 1)) j (psp (gring LibInt.intR (k + 1)) j (CycPrim.chi (k + 1) j g) a)
        (psp (gring LibInt.intR (k + 1)) j (CycPrim.chi (k + 1) j g) 1) :=
  EisBridge.j2_congr _ j _ _ _ _ (fun _ => rfl) (fun x => by
    show CycPrim.chi (k + 1) j g x = (gring LibInt.intR (k + 1)).mul (gring LibInt.intR (k + 1)).one (CycPrim.chi (k + 1) j g x)
    exact ((gring LibInt.intR (k + 1)).one_mul _).symm)

/-- **A ∈ P_1**. -/
theorem cyc_A_P1 (j : Nat) (g : Zp (j + 1 + 1)) (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)
    (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1)) (k n i : Nat) (hN : j + 1 + 1 = (k + 2) * n) (hi : i + 1 + 1 + 1 ≤ k + 2)
    (hn : 1 ≤ n) :
    CycEis.phz (ring (j + 1 + 1)) (k + 1) (pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g n) 1)
        (EisBridge.AA (gring LibInt.intR (k + 1)) j (CycPrim.chi (k + 1) j g) (i + 1)) = (ring (j + 1 + 1)).zero := by
  have hz := CycStick.z_ell j g hg k n 1 hN
  have hmul := CycEis.phz_mul (ring (j + 1 + 1)) (k + 1) _ hz
  show CycEis.phz (ring (j + 1 + 1)) (k + 1) _ ((gring LibInt.intR (k + 1)).mul
      ((gring LibInt.intR (k + 1)).mul (jpr (gring LibInt.intR (k + 1)) j (CycPrim.chi (k + 1) j g) i)
        (J2 (gring LibInt.intR (k + 1)) j (psp (gring LibInt.intR (k + 1)) j (CycPrim.chi (k + 1) j g) (i + 1)) (CycPrim.chi (k + 1) j g)))
      (CycPrim.chi (k + 1) j g (iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)))) = _
  rw [hmul, hmul, j2_chi1 k j g (i + 1), CycStickAB.cyc_ab_lt j g hpr hg k n (i + 1) 1 hN hi (Nat.le_add_left 1 i) hn]
  lib_ring

end CycAP1

#print axioms CycAP1.j2_chi1
#print axioms CycAP1.cyc_A_P1

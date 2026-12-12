/-
  lang/CycGalA — T49 (general ℓ = m + 1): **the Galois conjugates of the primary element A ∈ ℤ[C_ℓ]**.
  For c = (c' + 1)·1, c·d = 1 in 𝔽_ℓ:
    gsig_AA      σ_c(A(χ)) = A(χ^(c'+1))                          (A built from the character χ^c)
    phz_AA       φ_z(A(χ^(c'+1))) = φ_(z^c)(A(χ))                  (z^ℓ = 1)
  so the residue symbols of the conjugate elements A(χ^c) at the prime given by z are those of A at the prime given by z^c.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.CycGalJ
import lang.CycGalEv

namespace CycGalA

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob CharSumGen

variable (m j : Nat) (g : Zp (j + 1 + 1)) (c d : Zp m) (hcd : (ring m).mul c d = (ring m).one)

include hcd in
/-- **σ_c(A(χ)) = A(χ^(c'+1))**. -/
theorem gsig_AA (c' : Nat) (hc : c = nsm (ring m) (c' + 1) (ring m).one) (k : Nat) :
    CycGal.gsig LibInt.intR m d (EisBridge.AA (gring LibInt.intR m) j (CycPrim.chi m j g) k) =
      EisBridge.AA (gring LibInt.intR m) j (psp (gring LibInt.intR m) j (CycPrim.chi m j g) (c' + 1)) k := by
  show CycGal.gsig LibInt.intR m d (gmul LibInt.intR m (jpr (gring LibInt.intR m) j (CycPrim.chi m j g) k)
      (CycPrim.chi m j g (iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)))) =
    gmul LibInt.intR m (jpr (gring LibInt.intR m) j (psp (gring LibInt.intR m) j (CycPrim.chi m j g) (c' + 1)) k)
      (pw (gring LibInt.intR m) (CycPrim.chi m j g (iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one))) (c' + 1))
  rw [CycGal.gsig_mul LibInt.intR m c d hcd, CycGalJ.gsig_jpr m j g c d hcd c' hc k, CycGalJ.gsig_chi m j g c d hcd c' hc]

include hcd in
/-- **φ_z(A(χ^c)) = φ_(z^c)(A(χ))**. -/
theorem phz_AA {S : Type} (E : CRing S) (z : S) (hz : pw E z (m + 1) = E.one) (c' : Nat)
    (hc : c = nsm (ring m) (c' + 1) (ring m).one) (k : Nat) :
    CycEis.phz E m z (EisBridge.AA (gring LibInt.intR m) j (psp (gring LibInt.intR m) j (CycPrim.chi m j g) (c' + 1)) k) =
      CycEis.phz E m (pw E z c.val) (EisBridge.AA (gring LibInt.intR m) j (CycPrim.chi m j g) k) := by
  rw [← gsig_AA m j g c d hcd c' hc k]
  exact CycGalEv.phz_gsig E m z hz c d hcd _

end CycGalA

#print axioms CycGalA.gsig_AA
#print axioms CycGalA.phz_AA

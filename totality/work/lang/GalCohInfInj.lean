/-
  lang/GalCohInfInj — LGL Shimura step, piece E4 (the rest of inflation-restriction in degree 1 for the Frobenius
  tower F_q ⊂ F_(q^N), complementing lang/GalCohInfRes). For the Frobenius cocycles c_m of lang/GalCohFrob:
      c_m(N) = 0  ⇒  its restriction to ⟨F^N⟩ is the coboundary of 0       (inf_in_ker: inflation ⊂ ker restriction)
      c_m(N) = 0 and m = F b − b  ⇒  F^N b = b                          (inf_inj: an inflated class that dies in
                                                                          H^1(Gal, M) already dies in H^1(Z/N, M^G))
  so 0 → H^1(Z/N, M^G) → H^1(Gal, M) → H^1(Gal_N, M) is exact on the cocycle level.
    al0, al5, inf_in_ker, inf_inj
  Lean 4 core plus lang/GalCohFrob; proofs by hand (lib_ring), no axioms.
-/
import lang.GalCohFrob

namespace GalCohInfInj

open DetChain LibRing GalCohFrob

section
variable {R : Type} (K : CRing R)

theorem al0 (F : R → R) (hF0 : F K.zero = K.zero) (N : Nat) : K.zero = K.add (Fpow F N K.zero) (K.neg K.zero) := by
  rw [Fpow_zero K F hF0 N]
  lib_ring

theorem al5 (X b : R) (h : K.add X (K.neg b) = K.zero) : X = b := by
  have e : X = K.add (K.add X (K.neg b)) b := by lib_ring
  rw [e, h]
  lib_ring

/-- **inflation lands in the kernel of restriction: c_m(N) = 0 = G 0 − 0.** -/
theorem inf_in_ker (F : R → R) (hF0 : F K.zero = K.zero) (m : R) (N : Nat) (hN : cyc K F m N = K.zero) :
    cyc K F m N = K.add (Fpow F N K.zero) (K.neg K.zero) := by
  rw [hN]
  exact al0 K F hF0 N

/-- **inflation is injective: the trivialising b is fixed by F^N.** -/
theorem inf_inj (F : R → R) (hF : ∀ x y, F (K.add x y) = K.add (F x) (F y)) (hF0 : F K.zero = K.zero) (m b : R) (hm : m = K.add (F b) (K.neg b)) (N : Nat) (hN : cyc K F m N = K.zero) :
    Fpow F N b = b := by
  rw [cyc_cob K F hF hF0 b m hm N] at hN
  exact al5 K (Fpow F N b) b hN

end

end GalCohInfInj

#print axioms GalCohInfInj.al0
#print axioms GalCohInfInj.al5
#print axioms GalCohInfInj.inf_in_ker
#print axioms GalCohInfInj.inf_inj

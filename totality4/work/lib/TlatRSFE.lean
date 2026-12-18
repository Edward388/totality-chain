/-
  lib/TlatRSFE.lean — T46 shared library: the functional equation of the Rankin-Selberg degree-4 factor
  (lib/TlatRSRoots), from the duality of lib/EsymDual. Swapping al_i with be_i reverses the root list and pairs it
  with the original one, each pair multiplying to d1 d2.
    rv_rsl      rv (rsl al1 be1 al2 be2) = rsl be1 al1 be2 al2
    paired_rsl  paired (d1 d2) (rsl al1 be1 al2 be2) (rsl be1 al1 be2 al2)
    pr_rsl      the product of the four roots is d1^2 d2^2
    rs_fe       for k + r = 4:  e_k · d1^2 d2^2 = (d1 d2)^k · e_r
    rs_fe13     the case k = 1, r = 3:  a1 a2 d1^2 d2^2 = d1 d2 · (a1 a2 d1 d2)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatRSRoots

namespace LibTlatRSFE
open DetChain LibRing LibNewton LibEsymDual LibEsymRevL LibTlatRSRoots

section
variable {V : Type} (K : CRing V)
variable (al1 be1 al2 be2 d1 d2 : V)

theorem rv_rsl : rv (rsl K al1 be1 al2 be2) = rsl K be1 al1 be2 al2 := rfl

/-- **The swapped list is paired with the original one.** -/
theorem paired_rsl (hd1 : d1 = K.mul al1 be1) (hd2 : d2 = K.mul al2 be2) :
    paired K (K.mul d1 d2) (rsl K al1 be1 al2 be2) (rsl K be1 al1 be2 al2) := by
  rw [hd1, hd2]
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ trivial)))
  · show K.mul (K.mul al1 al2) (K.mul be1 be2) = _
    lib_ring
  · show K.mul (K.mul al1 be2) (K.mul be1 al2) = _
    lib_ring
  · show K.mul (K.mul be1 al2) (K.mul al1 be2) = _
    lib_ring
  · show K.mul (K.mul be1 be2) (K.mul al1 al2) = _
    lib_ring

/-- **The product of the four roots.** -/
theorem pr_rsl (hd1 : d1 = K.mul al1 be1) (hd2 : d2 = K.mul al2 be2) :
    LibNewtonLast.pr K (rsl K al1 be1 al2 be2) = K.mul (K.mul d1 d1) (K.mul d2 d2) := by
  rw [hd1, hd2]
  show K.mul (K.mul al1 al2) (K.mul (K.mul al1 be2)
      (K.mul (K.mul be1 al2) (K.mul (K.mul be1 be2) K.one))) = _
  lib_ring

/-- **The functional equation of the degree-4 factor.** -/
theorem rs_fe (hd1 : d1 = K.mul al1 be1) (hd2 : d2 = K.mul al2 be2) (k r : Nat) (h : 4 = k + r) :
    K.mul (esym K (rsl K al1 be1 al2 be2) k) (K.mul (K.mul d1 d1) (K.mul d2 d2))
      = K.mul (LibTlatUpPow.pw K (K.mul d1 d2) k) (esym K (rsl K al1 be1 al2 be2) r) := by
  have hl : (rsl K al1 be1 al2 be2).length = k + r := h
  have hd := esym_dual K (K.mul d1 d2) k r (rsl K al1 be1 al2 be2) (rsl K be1 al1 be2 al2)
    (paired_rsl K al1 be1 al2 be2 d1 d2 hd1 hd2) hl
  rw [pr_rsl K al1 be1 al2 be2 d1 d2 hd1 hd2, ← rv_rsl K al1 be1 al2 be2,
    esym_rv K (rsl K al1 be1 al2 be2) k] at hd
  exact hd

/-- **The case k = 1, r = 3.** -/
theorem rs_fe13 (a1 a2 : V) (ha1 : a1 = K.add al1 be1) (ha2 : a2 = K.add al2 be2)
    (hd1 : d1 = K.mul al1 be1) (hd2 : d2 = K.mul al2 be2) :
    K.mul (K.mul a1 a2) (K.mul (K.mul d1 d1) (K.mul d2 d2))
      = K.mul (K.mul d1 d2) (K.mul (K.mul a1 a2) (K.mul d1 d2)) := by
  have h := rs_fe K al1 be1 al2 be2 d1 d2 hd1 hd2 1 3 rfl
  rw [rs_e1 K al1 be1 al2 be2 a1 a2 ha1 ha2,
    rs_e3 K al1 be1 al2 be2 a1 d1 a2 d2 ha1 ha2 hd1 hd2] at h
  rw [h]
  show K.mul (K.mul K.one (K.mul d1 d2)) _ = _
  lib_ring
end

end LibTlatRSFE

#print axioms LibTlatRSFE.rv_rsl
#print axioms LibTlatRSFE.paired_rsl
#print axioms LibTlatRSFE.pr_rsl
#print axioms LibTlatRSFE.rs_fe
#print axioms LibTlatRSFE.rs_fe13

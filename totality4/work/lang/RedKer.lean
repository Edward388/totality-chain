/-
  lang/RedKer — T54, cycle 828 (step 7): **ℤ/p² facts for the Teichmüller root** (M + 1 = p·p, p = J + 2):
    P_sq     P·P = 0 for P = p·1
    red_ker  red(x) = 0 in 𝔽_p ⇒ x = P·t for some t
  With RedP2 (red is a ring map), ZMod.fermat (y^p = y in 𝔽_p) and TeichRoot.teich_root this gives z ∈ ℤ/p² with
  z^ℓ = 1 and red(z) = r for every r ∈ 𝔽_p with r^ℓ = 1.
  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import lang.RedP2
import lib.Semi

namespace RedP2

open ZMod Frobenius

variable (J M : Nat)

theorem P_sq (hM : M + 1 = (J + 1 + 1) * (J + 1 + 1)) :
    (ring M).mul (nsm (ring M) (J + 1 + 1) (ring M).one) (nsm (ring M) (J + 1 + 1) (ring M).one) = (ring M).zero :=
  Subtype.ext (by
    show md M ((nsm (ring M) (J + 1 + 1) (ring M).one).val * (nsm (ring M) (J + 1 + 1) (ring M).one).val) = 0
    rw [nsm_one_val, ← md_mul2, ← hM, md_self])

theorem red_ker (x : Zp M) (h : red J M x = (ring (J + 1)).zero) :
    ∃ t, x = (ring M).mul (nsm (ring M) (J + 1 + 1) (ring M).one) t := by
  have hv : md (J + 1) x.val = 0 := congrArg Subtype.val h
  obtain ⟨q, hq⟩ := md_zero_dv (J + 1) _ hv
  refine ⟨mk M q, Subtype.ext ?_⟩
  calc x.val = md M x.val := (md_small M _ x.property).symm
    _ = md M (q * (J + 1 + 1)) := by rw [hq]
    _ = md M ((J + 1 + 1) * q) := by rw [Nat.mul_comm]
    _ = md M (md M (J + 1 + 1) * md M q) := md_mul2 M _ _
    _ = ((ring M).mul (nsm (ring M) (J + 1 + 1) (ring M).one) (mk M q)).val := by
      show _ = md M ((nsm (ring M) (J + 1 + 1) (ring M).one).val * md M q)
      rw [nsm_one_val]

end RedP2

#print axioms RedP2.P_sq
#print axioms RedP2.red_ker

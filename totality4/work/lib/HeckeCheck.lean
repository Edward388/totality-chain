/-
  lib/HeckeCheck.lean — T46 shared library (G2442–G2443, for agent1 T48 (Hecke relations of the CM form)):
    nrmL_mul      β ∈ nrmL m, γ ∈ nrmL n ⇒ βγ ∈ nrmL (mn)
    checks7       d = 7 (K = 2), decided: a(22) = a(2) a(11), a(4) = a(2)² − (2, 0), a(9) = (−3, 0) (3 inert, −3 normalized),
                  a(3) = 0, a(8) = a(2) a(4) − 2 a(2)
  Lean 4 core only, proofs by hand plus decided computations, no axioms.
-/
import lib.ASum
import lib.HeckeS

namespace LibHeckeCheck
open LibInt LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibNrmDec
  LibNormList LibASum LibHeckeS

/-- **Normalized elements multiply into the list of the product norm.** -/
theorem nrmL_mul (k e : Nat) (hD : ∀ x, x ∣ e + 1 → x = 1 ∨ x = e + 1)
    (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (m n : Nat) (β γ : Int × Int)
    (hb : β ∈ nrmL k e m) (hg : γ ∈ nrmL k e n) : mul ((k + 2 : Nat) : Int) β γ ∈ nrmL k e (m * n) := by
  obtain ⟨hb1, hb2⟩ := (nrmL_iff k e m β).1 hb
  obtain ⟨hg1, hg2⟩ := (nrmL_iff k e n γ).1 hg
  refine (nrmL_iff k e (m * n) _).2 ⟨?_, nrm_mul hD _ hK β γ hb2 hg2⟩
  rw [norm_mul', hb1, hg1]; rfl

/-- **Hecke relations at d = 7, decided.** -/
theorem checks7 :
    aS 0 6 22 = mul 2 (aS 0 6 2) (aS 0 6 11) ∧
    aS 0 6 4 = add (mul 2 (aS 0 6 2) (aS 0 6 2)) (-2, 0) ∧
    aS 0 6 9 = (-3, 0) ∧ aS 0 6 3 = (0, 0) ∧
    aS 0 6 8 = add (mul 2 (aS 0 6 2) (aS 0 6 4)) (mul 2 (-2, 0) (aS 0 6 2)) := by
  decide +kernel

end LibHeckeCheck

#print axioms LibHeckeCheck.nrmL_mul
#print axioms LibHeckeCheck.checks7

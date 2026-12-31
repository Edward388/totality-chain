/-
  lib/acc/AccDiscCS.lean — T46 shared library, P vs NP cell 5' (round 1567, route F1 step 2). The one-player removal
  step of the discrepancy argument, over any commutative ring with a positive cone (LibCS.Pos; integers: intPos).
  For a list l of points z, a weight phi with phi(z)^2 <= 1 and any G, (sum phi G)^2 <= |l| * sum G^2 (one_remove).
  With G(z) = sum over the removed player's block, this is how each Cauchy–Schwarz step of
  Babai–Nisan–Szegedy squares away one cylinder factor. Reuses sA, sB, sC, cauchy_schwarz (CauchySchwarz).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CauchySchwarz
namespace LibAccDiscCS
set_option autoImplicit false
open DetChain LibRing LibCS

variable {R : Type} (K : CRing R)

/-- the pairs (phi z, G z). -/
def pr {Z : Type} (phi G : Z → R) : List Z → List (R × R)
  | [] => []
  | z :: l => (phi z, G z) :: pr phi G l

/-- the number of points, in R. -/
def cnt {Z : Type} : List Z → R
  | [] => K.zero
  | _ :: l => K.add K.one (cnt l)

theorem nn_sB (P : Pos K) : ∀ l : List (R × R), P.nn (sB K l)
  | [] => P.nn_zero
  | _ :: l => P.nn_add _ _ (P.nn_sq _) (nn_sB P l)

theorem sA_le {Z : Type} (P : Pos K) (phi G : Z → R) (hphi : ∀ z, P.nn (sub K K.one (K.mul (phi z) (phi z)))) :
    ∀ l : List Z, P.nn (sub K (cnt K l) (sA K (pr phi G l)))
  | [] => by
    have e : sub K (cnt K ([] : List Z)) (sA K (pr phi G [])) = K.mul K.zero K.zero := by
      show sub K K.zero K.zero = K.mul K.zero K.zero
      lib_ring
    rw [e]; exact P.nn_sq _
  | z :: l => by
    have e : sub K (cnt K (z :: l)) (sA K (pr phi G (z :: l))) =
        K.add (sub K K.one (K.mul (phi z) (phi z))) (sub K (cnt K l) (sA K (pr phi G l))) := by
      show sub K (K.add K.one (cnt K l)) (K.add (K.mul (phi z) (phi z)) (sA K (pr phi G l))) = _
      lib_ring
    rw [e]; exact P.nn_add _ _ (hphi z) (sA_le P phi G hphi l)

/-- **one_remove**: (sum phi G)^2 <= |l| * sum G^2 when every phi(z)^2 <= 1. -/
theorem one_remove {Z : Type} (P : Pos K) (phi G : Z → R) (hphi : ∀ z, P.nn (sub K K.one (K.mul (phi z) (phi z))))
    (l : List Z) :
    P.nn (sub K (K.mul (cnt K l) (sB K (pr phi G l))) (K.mul (sC K (pr phi G l)) (sC K (pr phi G l)))) := by
  have e : sub K (K.mul (cnt K l) (sB K (pr phi G l))) (K.mul (sC K (pr phi G l)) (sC K (pr phi G l))) =
      K.add (K.mul (sub K (cnt K l) (sA K (pr phi G l))) (sB K (pr phi G l)))
        (sub K (K.mul (sA K (pr phi G l)) (sB K (pr phi G l))) (K.mul (sC K (pr phi G l)) (sC K (pr phi G l)))) := by
    generalize cnt K l = c
    generalize sA K (pr phi G l) = a
    generalize sB K (pr phi G l) = b
    generalize sC K (pr phi G l) = d
    lib_ring
  rw [e]
  exact P.nn_add _ _ (P.nn_mul _ _ (sA_le K P phi G hphi l) (nn_sB K P _)) (cauchy_schwarz K P _)

end LibAccDiscCS

#print axioms LibAccDiscCS.nn_sB
#print axioms LibAccDiscCS.sA_le
#print axioms LibAccDiscCS.one_remove

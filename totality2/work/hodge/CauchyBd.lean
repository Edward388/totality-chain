/-
  hodge/CauchyBd.lean — HODGE goal HC-T3c-3g2e (a Cauchy sequence is eventually bounded): for CauchyC z there are
  B >= 0 and M with |z n|^2 <= B^2 for all n >= M; with e = 1 in the Cauchy condition, B = 1 + (|z N|^2 + 1), by the
  triangle inequality of hodge/GTri (z n = (z n - z N) + z N) and |a|^2 <= (|a|^2 + 1)^2.
    sq_cover     g >= 0 gives g <= (g + 1)^2
    sub_add      (a - b) + b = a for complex rationals
    cauchy_bd    the statement
  Lean 4 core plus hodge/GProd, hodge/QLe, hodge/TriangWLPO. Proofs by hand.
-/
import hodge.GProd
import hodge.QLe
import hodge.TriangWLPO

namespace CauchyBd
open Open.HodgeF LibRat Open.RQ LibRing

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem nn_eq (x y : Q) (e : x = y) (h : ratPos.nn y) : ratPos.nn x := by
  rw [e]
  exact h

/-- **g >= 0 gives g <= (g + 1)^2.** -/
theorem sq_cover (g : Q) (hg : ratPos.nn g) : ratPos.nn (A (M (A g ratR.one) (A g ratR.one)) (N g)) :=
  nn_eq _ (A (A (M g g) g) ratR.one) (by lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_sq g) hg) ex_one_nn)

/-- **(a - b) + b = a.** -/
theorem sub_add (a b : GQ) : gadd (gsub a b) b = a :=
  GProd.g_ext _ _ (show A (A a.1 (N b.1)) b.1 = a.1 by lib_ring) (show A (A a.2 (N b.2)) b.2 = a.2 by lib_ring)

theorem gnorm_nn (a : GQ) : ratPos.nn (gnorm2 a) := ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)

/-- **A Cauchy sequence is eventually bounded.** -/
theorem cauchy_bd (z : CR) (hz : CauchyC z) :
    ∃ B, ratPos.nn B ∧ ∃ K, ∀ n, K ≤ n → ratPos.nn (A (M B B) (N (gnorm2 (z n)))) := by
  obtain ⟨K, hK⟩ := hz oneQ TriangWLPO.pos1
  refine ⟨A ratR.one (A (gnorm2 (z K)) ratR.one), ratPos.nn_add _ _ ex_one_nn
    (ratPos.nn_add _ _ (gnorm_nn _) ex_one_nn), K, fun n hn => ?_⟩
  have h1 : ratPos.nn (A (M ratR.one ratR.one) (N (gnorm2 (gsub (z n) (z K))))) :=
    QLe.nn_sub_of_le (hK n K hn (Nat.le_refl K))
  have t := GTri.tri_sq (gsub (z n) (z K)) (z K) ratR.one (A (gnorm2 (z K)) ratR.one) ex_one_nn
    (ratPos.nn_add _ _ (gnorm_nn _) ex_one_nn) h1 (sq_cover _ (gnorm_nn _))
  rw [sub_add] at t
  exact t

end CauchyBd

#print axioms CauchyBd.nn_eq
#print axioms CauchyBd.sq_cover
#print axioms CauchyBd.sub_add
#print axioms CauchyBd.gnorm_nn
#print axioms CauchyBd.cauchy_bd

/-
  hodge/AngMono.lean — HODGE goal HC-T1c-e5 (the lower case for sequences, a tool): the angle bound at one index
  is monotone in the angle, AngleLeN z g e ⇒ AngleLeN z g (e + η) for e, η ≥ 0 (z, g in ℂ²); hence a bound that
  holds at every index from N₀ on for a constant target gives AngleLe in the limit.
    angN_mono    AngleLeN [z₀, z₁] [g₀, g₁] e  ⇒  AngleLeN [z₀, z₁] [g₀, g₁] (e + η)
    ang_from     from N₀ on AngleLeN [z₀(n), z₁(n)] [g₀, g₁] e  ⇒  AngleLe [z₀, z₁] [cst g₀, cst g₁] e
  Lean 4 core plus hodge/AngleW, hodge/P1OctMap. Proofs by hand.
-/
import hodge.AngleW
import hodge.P1OctMap

namespace AngMono
open Open.HodgeF LibRat Open.RQ P1OctBox AngleW

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **The angle bound at one index is monotone in the angle.** -/
theorem angN_mono (z0 z1 g0 g1 : GQ) (e η : Q) (he : ratPos.nn e) (hη : ratPos.nn η)
    (h : AngleLeN [z0, z1] [g0, g1] e) : AngleLeN [z0, z1] [g0, g1] (addQ e η) := by
  have h' : ratPos.nn (A (M (M e e) (M (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1)) (A (A ratR.zero (gnorm2 g0)) (gnorm2 g1))))
      (N (A (A (A (A ratR.zero (gnorm2 (gsub (gmul z0 g0) (gmul z0 g0)))) (gnorm2 (gsub (gmul z0 g1) (gmul z1 g0))))
        (gnorm2 (gsub (gmul z1 g0) (gmul z0 g1)))) (gnorm2 (gsub (gmul z1 g1) (gmul z1 g1)))))) :=
    QLe.nn_sub_of_le h
  apply QLe.le_of_nn_sub
  show ratPos.nn (A (M (M (A e η) (A e η)) (M (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1)) (A (A ratR.zero (gnorm2 g0)) (gnorm2 g1))))
    (N (A (A (A (A ratR.zero (gnorm2 (gsub (gmul z0 g0) (gmul z0 g0)))) (gnorm2 (gsub (gmul z0 g1) (gmul z1 g0))))
      (gnorm2 (gsub (gmul z1 g0) (gmul z0 g1)))) (gnorm2 (gsub (gmul z1 g1) (gmul z1 g1))))))
  rw [mono_id]
  have hX : ratPos.nn (M (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1)) (A (A ratR.zero (gnorm2 g0)) (gnorm2 g1))) :=
    ratPos.nn_mul _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ ⟨0, rfl⟩ (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)))
        (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)))
      (ratPos.nn_add _ _ (ratPos.nn_add _ _ ⟨0, rfl⟩ (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)))
        (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)))
  exact ratPos.nn_add _ _ h'
    (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hη (ratPos.nn_add _ _ (ratPos.nn_add _ _ he he) hη)) hX)

/-- **A bound at every index from N₀ on, for a constant target, gives the bound in the limit.** -/
theorem ang_from (z0 z1 : CR) (g0 g1 : GQ) (e : Q) (he : ratPos.nn e) (N0 : Nat)
    (H : ∀ n, N0 ≤ n → AngleLeN [z0 n, z1 n] [g0, g1] e) :
    AngleLe [z0, z1] [P1OctMap.cst g0, P1OctMap.cst g1] e :=
  fun η hη => ⟨N0, fun n hn => angN_mono (z0 n) (z1 n) g0 g1 e η he (TriangPt0.nn_of_pos η hη) (H n hn)⟩

end AngMono

#print axioms AngMono.angN_mono
#print axioms AngMono.ang_from

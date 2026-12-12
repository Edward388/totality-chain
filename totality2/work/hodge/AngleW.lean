/-
  hodge/AngleW.lean — HODGE goal HC-T1c-e3a (onto, angle bound): for vectors z = (z₀, z₁) and g = (g₀, g₁) of
  Gaussian rationals with d = z − g,
    gn_mul     |ab|² = |a|²|b|²
    pext       pairs are equal when their parts are
    wedge_eq   z₀g₁ − z₁g₀ = d₀g₁ − d₁g₀
    par_le     |u − v|² ≤ 2|u|² + 2|v|²
    wedge_le   |z₀g₁ − z₁g₀|² ≤ 2(|d₀|²|g₁|² + |d₁|²|g₀|²)
    ang2       4(|d₀|²|g₁|² + |d₁|²|g₀|²) ≤ e²|z|²|g|² ⇒ AngleLeN z g e (zsq, sw, fin_id)
    ang_lim    the same bound from N₀ on ⇒ AngleLe z (constant g) e (mono_id: e ≤ e + η)
  so the wedge (the sine of the angle between the lines of z and g) is small when z is close to g.
  Lean 4 core plus hodge/OctUC1, hodge/QLe, hodge/TriangPt0. Proofs by hand.
-/
import hodge.OctUC1
import hodge.QLe
import hodge.TriangPt0

namespace AngleW
open Open.HodgeF LibRat Open.RQ P1OctBox

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "T2" => A ratR.one ratR.one

theorem gn_mul (a b : GQ) : gnorm2 (gmul a b) = M (gnorm2 a) (gnorm2 b) := by
  show A (M (A (M a.1 b.1) (N (M a.2 b.2))) (A (M a.1 b.1) (N (M a.2 b.2))))
      (M (A (M a.1 b.2) (M a.2 b.1)) (A (M a.1 b.2) (M a.2 b.1)))
    = M (A (M a.1 a.1) (M a.2 a.2)) (A (M b.1 b.1) (M b.2 b.2))
  generalize a.1 = x
  generalize a.2 = y
  generalize b.1 = u
  generalize b.2 = v
  lib_ring

theorem pext {p q : GQ} (h1 : p.1 = q.1) (h2 : p.2 = q.2) : p = q := by
  cases p with
  | mk a b =>
    cases q with
    | mk c d =>
      cases h1
      cases h2
      rfl

theorem wedge_eq (z0 z1 g0 g1 : GQ) :
    gsub (gmul z0 g1) (gmul z1 g0) = gsub (gmul (gsub z0 g0) g1) (gmul (gsub z1 g1) g0) := by
  have e1 : (gsub (gmul z0 g1) (gmul z1 g0)).1 = (gsub (gmul (gsub z0 g0) g1) (gmul (gsub z1 g1) g0)).1 := by
    show A (A (M z0.1 g1.1) (N (M z0.2 g1.2))) (N (A (M z1.1 g0.1) (N (M z1.2 g0.2))))
      = A (A (M (A z0.1 (N g0.1)) g1.1) (N (M (A z0.2 (N g0.2)) g1.2)))
          (N (A (M (A z1.1 (N g1.1)) g0.1) (N (M (A z1.2 (N g1.2)) g0.2))))
    generalize z0.1 = a
    generalize z0.2 = b
    generalize z1.1 = c
    generalize z1.2 = d
    generalize g0.1 = p
    generalize g0.2 = q
    generalize g1.1 = r
    generalize g1.2 = s
    lib_ring
  have e2 : (gsub (gmul z0 g1) (gmul z1 g0)).2 = (gsub (gmul (gsub z0 g0) g1) (gmul (gsub z1 g1) g0)).2 := by
    show A (A (M z0.1 g1.2) (M z0.2 g1.1)) (N (A (M z1.1 g0.2) (M z1.2 g0.1)))
      = A (A (M (A z0.1 (N g0.1)) g1.2) (M (A z0.2 (N g0.2)) g1.1))
          (N (A (M (A z1.1 (N g1.1)) g0.2) (M (A z1.2 (N g1.2)) g0.1)))
    generalize z0.1 = a
    generalize z0.2 = b
    generalize z1.1 = c
    generalize z1.2 = d
    generalize g0.1 = p
    generalize g0.2 = q
    generalize g1.1 = r
    generalize g1.2 = s
    lib_ring
  exact pext e1 e2

theorem par_id (u v : GQ) :
    A (M T2 (A (gnorm2 u) (gnorm2 v))) (N (gnorm2 (gsub u v))) = gnorm2 (gadd u v) := by
  show A (M T2 (A (A (M u.1 u.1) (M u.2 u.2)) (A (M v.1 v.1) (M v.2 v.2))))
      (N (A (M (A u.1 (N v.1)) (A u.1 (N v.1))) (M (A u.2 (N v.2)) (A u.2 (N v.2)))))
    = A (M (A u.1 v.1) (A u.1 v.1)) (M (A u.2 v.2) (A u.2 v.2))
  generalize u.1 = a
  generalize u.2 = b
  generalize v.1 = c
  generalize v.2 = d
  lib_ring

theorem par_le (u v : GQ) : ratPos.nn (A (M T2 (A (gnorm2 u) (gnorm2 v))) (N (gnorm2 (gsub u v)))) := by
  rw [par_id]
  exact ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)

/-- **The wedge is controlled by the distance.** -/
theorem wedge_le (z0 z1 g0 g1 : GQ) :
    ratPos.nn (A (M T2 (A (M (gnorm2 (gsub z0 g0)) (gnorm2 g1)) (M (gnorm2 (gsub z1 g1)) (gnorm2 g0))))
      (N (gnorm2 (gsub (gmul z0 g1) (gmul z1 g0))))) := by
  rw [wedge_eq, ← gn_mul, ← gn_mul]
  exact par_le _ _

theorem zsq (x : GQ) : gnorm2 (gsub x x) = ratR.zero := by
  show A (M (A x.1 (N x.1)) (A x.1 (N x.1))) (M (A x.2 (N x.2)) (A x.2 (N x.2))) = ratR.zero
  generalize x.1 = a
  generalize x.2 = b
  lib_ring

theorem sw (z0 z1 g0 g1 : GQ) :
    gnorm2 (gsub (gmul z1 g0) (gmul z0 g1)) = gnorm2 (gsub (gmul z0 g1) (gmul z1 g0)) := by
  show A (M (A (gmul z1 g0).1 (N (gmul z0 g1).1)) (A (gmul z1 g0).1 (N (gmul z0 g1).1)))
      (M (A (gmul z1 g0).2 (N (gmul z0 g1).2)) (A (gmul z1 g0).2 (N (gmul z0 g1).2)))
    = A (M (A (gmul z0 g1).1 (N (gmul z1 g0).1)) (A (gmul z0 g1).1 (N (gmul z1 g0).1)))
      (M (A (gmul z0 g1).2 (N (gmul z1 g0).2)) (A (gmul z0 g1).2 (N (gmul z1 g0).2)))
  generalize (gmul z1 g0).1 = a
  generalize (gmul z1 g0).2 = b
  generalize (gmul z0 g1).1 = c
  generalize (gmul z0 g1).2 = d
  lib_ring

theorem fin_id (E W S : Q) :
    A E (N (A (A (A (A ratR.zero ratR.zero) W) W) ratR.zero))
      = A (A E (N (M (A T2 T2) S))) (M T2 (A (M T2 S) (N W))) := by
  lib_ring

/-- **Angle bound in ℂ²**: if 4(|d₀|²|g₁|² + |d₁|²|g₀|²) ≤ e²|z|²|g|² (d = z − g) then AngleLeN z g e. -/
theorem ang2 (z0 z1 g0 g1 : GQ) (e : Q)
    (h : ratPos.nn (A (M (M e e) (M (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1)) (A (A ratR.zero (gnorm2 g0)) (gnorm2 g1))))
      (N (M (A T2 T2) (A (M (gnorm2 (gsub z0 g0)) (gnorm2 g1)) (M (gnorm2 (gsub z1 g1)) (gnorm2 g0))))))) :
    AngleLeN [z0, z1] [g0, g1] e := by
  apply QLe.le_of_nn_sub
  show ratPos.nn (A (M (M e e) (M (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1)) (A (A ratR.zero (gnorm2 g0)) (gnorm2 g1))))
    (N (A (A (A (A ratR.zero (gnorm2 (gsub (gmul z0 g0) (gmul z0 g0)))) (gnorm2 (gsub (gmul z0 g1) (gmul z1 g0))))
      (gnorm2 (gsub (gmul z1 g0) (gmul z0 g1)))) (gnorm2 (gsub (gmul z1 g1) (gmul z1 g1))))))
  rw [zsq (gmul z0 g0), zsq (gmul z1 g1), sw z0 z1 g0 g1, fin_id]
  exact ratPos.nn_add _ _ h (ratPos.nn_mul _ _ (ratPos.nn_add _ _ one_nn one_nn) (wedge_le z0 z1 g0 g1))

theorem mono_id (e η X D : Q) :
    A (M (M (A e η) (A e η)) X) (N D) = A (A (M (M e e) X) (N D)) (M (M η (A (A e e) η)) X) := by
  lib_ring

/-- **Angle bound in the limit**: if from N₀ on 4(|z₀(n) − g₀|²|g₁|² + |z₁(n) − g₁|²|g₀|²) ≤ e²|z(n)|²|g|², the
lines of z and of the constant vector g make an angle at most e. -/
theorem ang_lim (z0 z1 : CR) (g0 g1 : GQ) (e : Q) (he : ratPos.nn e) (N0 : Nat)
    (H : ∀ n, N0 ≤ n → ratPos.nn (A (M (M e e) (M (A (A ratR.zero (gnorm2 (z0 n))) (gnorm2 (z1 n)))
      (A (A ratR.zero (gnorm2 g0)) (gnorm2 g1))))
      (N (M (A T2 T2) (A (M (gnorm2 (gsub (z0 n) g0)) (gnorm2 g1)) (M (gnorm2 (gsub (z1 n) g1)) (gnorm2 g0))))))) :
    AngleLe [z0, z1] [fun _ => g0, fun _ => g1] e := by
  intro η hη
  refine ⟨N0, fun n hn => ang2 (z0 n) (z1 n) g0 g1 (addQ e η) ?_⟩
  have hη' := TriangPt0.nn_of_pos η hη
  show ratPos.nn (A (M (M (A e η) (A e η)) (M (A (A ratR.zero (gnorm2 (z0 n))) (gnorm2 (z1 n)))
      (A (A ratR.zero (gnorm2 g0)) (gnorm2 g1))))
    (N (M (A T2 T2) (A (M (gnorm2 (gsub (z0 n) g0)) (gnorm2 g1)) (M (gnorm2 (gsub (z1 n) g1)) (gnorm2 g0))))))
  rw [mono_id]
  have hX : ratPos.nn (M (A (A ratR.zero (gnorm2 (z0 n))) (gnorm2 (z1 n))) (A (A ratR.zero (gnorm2 g0)) (gnorm2 g1))) :=
    ratPos.nn_mul _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ ⟨0, rfl⟩ (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)))
        (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)))
      (ratPos.nn_add _ _ (ratPos.nn_add _ _ ⟨0, rfl⟩ (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)))
        (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)))
  exact ratPos.nn_add _ _ (H n hn)
    (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hη' (ratPos.nn_add _ _ (ratPos.nn_add _ _ he he) hη')) hX)

end AngleW

#print axioms AngleW.gn_mul
#print axioms AngleW.pext
#print axioms AngleW.wedge_eq
#print axioms AngleW.par_id
#print axioms AngleW.par_le
#print axioms AngleW.wedge_le
#print axioms AngleW.zsq
#print axioms AngleW.sw
#print axioms AngleW.fin_id
#print axioms AngleW.ang2
#print axioms AngleW.mono_id
#print axioms AngleW.ang_lim

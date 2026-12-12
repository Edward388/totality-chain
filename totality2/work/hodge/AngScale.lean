/-
  hodge/AngScale.lean — HODGE goal HC-T1c-e4c (onto, upper half, angle part): a point z(n) close to a fixed
  Gaussian-rational vector g = (a, b) makes a small angle with the line [1 : w] for w = c·b, c·a = 1, the point
  hit exactly by an upper simplex (hodge/OctUpHit). With Z = |z|², G = |g|², D = |z − g|²:
    gm_comm, gm_assoc, gm_sub, wedge_c   ring laws of ℚ(i) and z₀(cb) − z₁(ca) = c(z₀b − z₁a)
    scale_id, ang_up                     2|z₀b − z₁a|² ≤ e²ZG and c·a = 1  ⇒  AngleLeN z [1, cb] e
    near_id, ang_near                    4D ≤ e²Z  ⇒  2|z₀b − z₁a|² ≤ e²ZG          (AngleW.wedge_le)
    up_lim                               from N₀ on 4D(n) ≤ e²Z(n)  ⇒  AngleLe z [1 : cb] e
  Lean 4 core plus hodge/AngleWedge. Proofs by hand.
-/
import hodge.AngleWedge

namespace AngScale
open Open.HodgeF LibRat Open.RQ P1OctBox P1OctMap AngleW AngleWedge

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "T2" => A ratR.one ratR.one

theorem gm_comm (x y : GQ) :
    gmul x y = gmul y x := by
  have e1 : (gmul x y).1 = (gmul y x).1 := by
    show A (M (x.1) (y.1)) (N (M (x.2) (y.2))) = A (M (y.1) (x.1)) (N (M (y.2) (x.2)))
    generalize x.1 = x1
    generalize x.2 = x2
    generalize y.1 = y1
    generalize y.2 = y2
    lib_ring
  have e2 : (gmul x y).2 = (gmul y x).2 := by
    show A (M (x.1) (y.2)) (M (x.2) (y.1)) = A (M (y.1) (x.2)) (M (y.2) (x.1))
    generalize x.1 = x1
    generalize x.2 = x2
    generalize y.1 = y1
    generalize y.2 = y2
    lib_ring
  exact pext e1 e2
theorem gm_assoc (x y z : GQ) :
    gmul x (gmul y z) = gmul (gmul x y) z := by
  have e1 : (gmul x (gmul y z)).1 = (gmul (gmul x y) z).1 := by
    show A (M (x.1) (A (M (y.1) (z.1)) (N (M (y.2) (z.2))))) (N (M (x.2) (A (M (y.1) (z.2)) (M (y.2) (z.1))))) = A (M (A (M (x.1) (y.1)) (N (M (x.2) (y.2)))) (z.1)) (N (M (A (M (x.1) (y.2)) (M (x.2) (y.1))) (z.2)))
    generalize x.1 = x1
    generalize x.2 = x2
    generalize y.1 = y1
    generalize y.2 = y2
    generalize z.1 = z1
    generalize z.2 = z2
    lib_ring
  have e2 : (gmul x (gmul y z)).2 = (gmul (gmul x y) z).2 := by
    show A (M (x.1) (A (M (y.1) (z.2)) (M (y.2) (z.1)))) (M (x.2) (A (M (y.1) (z.1)) (N (M (y.2) (z.2))))) = A (M (A (M (x.1) (y.1)) (N (M (x.2) (y.2)))) (z.2)) (M (A (M (x.1) (y.2)) (M (x.2) (y.1))) (z.1))
    generalize x.1 = x1
    generalize x.2 = x2
    generalize y.1 = y1
    generalize y.2 = y2
    generalize z.1 = z1
    generalize z.2 = z2
    lib_ring
  exact pext e1 e2
theorem gm_sub (c u v : GQ) :
    gmul c (gsub u v) = gsub (gmul c u) (gmul c v) := by
  have e1 : (gmul c (gsub u v)).1 = (gsub (gmul c u) (gmul c v)).1 := by
    show A (M (c.1) (A (u.1) (N (v.1)))) (N (M (c.2) (A (u.2) (N (v.2))))) = A (A (M (c.1) (u.1)) (N (M (c.2) (u.2)))) (N (A (M (c.1) (v.1)) (N (M (c.2) (v.2)))))
    generalize c.1 = c1
    generalize c.2 = c2
    generalize u.1 = u1
    generalize u.2 = u2
    generalize v.1 = v1
    generalize v.2 = v2
    lib_ring
  have e2 : (gmul c (gsub u v)).2 = (gsub (gmul c u) (gmul c v)).2 := by
    show A (M (c.1) (A (u.2) (N (v.2)))) (M (c.2) (A (u.1) (N (v.1)))) = A (A (M (c.1) (u.2)) (M (c.2) (u.1))) (N (A (M (c.1) (v.2)) (M (c.2) (v.1))))
    generalize c.1 = c1
    generalize c.2 = c2
    generalize u.1 = u1
    generalize u.2 = u2
    generalize v.1 = v1
    generalize v.2 = v2
    lib_ring
  exact pext e1 e2

theorem wedge_c (z0 z1 a b c : GQ) :
    gsub (gmul z0 (gmul c b)) (gmul z1 (gmul c a)) = gmul c (gsub (gmul z0 b) (gmul z1 a)) := by
  rw [gm_sub, gm_assoc z0 c b, gm_assoc z1 c a, gm_assoc c z0 b, gm_assoc c z1 a, gm_comm c z0, gm_comm c z1]

theorem scale_id (e p q C r s W : Q) :
    A (M (M e e) (M (A (A ratR.zero p) q) (A (A ratR.zero (M C r)) (M C s)))) (N (A (M C W) (M C W)))
      = M C (A (M (M e e) (M (A (A ratR.zero p) q) (A (A ratR.zero r) s))) (N (A W W))) := by
  lib_ring

/-- **Scaling the target to [1 : w].** -/
theorem ang_up (z0 z1 a b c : GQ) (e : Q) (hc : gmul c a = (oneQ, zeroQ))
    (h : ratPos.nn (A (M (M e e) (M (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1)) (A (A ratR.zero (gnorm2 a)) (gnorm2 b))))
      (N (A (gnorm2 (gsub (gmul z0 b) (gmul z1 a))) (gnorm2 (gsub (gmul z0 b) (gmul z1 a))))))) :
    AngleLeN [z0, z1] [(oneQ, zeroQ), gmul c b] e := by
  apply ang_wedge
  rw [← hc, wedge_c, gn_mul c a, gn_mul c b, gn_mul c (gsub (gmul z0 b) (gmul z1 a)), scale_id]
  exact ratPos.nn_mul _ _ (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)) h

theorem near_id (e Z G0 G1 D0 D1 W : Q) :
    A (M (M e e) (M Z (A (A ratR.zero G0) G1))) (N (A W W))
      = A (A (M (A (A ratR.zero G0) G1) (A (M (M e e) Z) (N (M (A T2 T2) (A D0 D1)))))
          (M (A T2 T2) (A (M D0 G0) (M D1 G1))))
        (M T2 (A (M T2 (A (M D0 G1) (M D1 G0))) (N W))) := by
  lib_ring

/-- **Close points make a small wedge.** -/
theorem ang_near (z0 z1 a b : GQ) (e : Q)
    (h : ratPos.nn (A (M (M e e) (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1)))
      (N (M (A T2 T2) (A (gnorm2 (gsub z0 a)) (gnorm2 (gsub z1 b))))))) :
    ratPos.nn (A (M (M e e) (M (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1)) (A (A ratR.zero (gnorm2 a)) (gnorm2 b))))
      (N (A (gnorm2 (gsub (gmul z0 b) (gmul z1 a))) (gnorm2 (gsub (gmul z0 b) (gmul z1 a)))))) := by
  rw [near_id]
  have hG : ratPos.nn (A (A ratR.zero (gnorm2 a)) (gnorm2 b)) :=
    ratPos.nn_add _ _ (ratPos.nn_add _ _ ⟨0, rfl⟩ (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)))
      (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _))
  have h2 : ratPos.nn T2 := ratPos.nn_add _ _ one_nn one_nn
  have h4 : ratPos.nn (A T2 T2) := ratPos.nn_add _ _ h2 h2
  have g2 : ∀ x : GQ, ratPos.nn (gnorm2 x) := fun x => ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)
  exact ratPos.nn_add _ _
    (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hG h)
      (ratPos.nn_mul _ _ h4 (ratPos.nn_add _ _ (ratPos.nn_mul _ _ (g2 _) (g2 _)) (ratPos.nn_mul _ _ (g2 _) (g2 _)))))
    (ratPos.nn_mul _ _ h2 (wedge_le z0 z1 a b))

/-- **Upper-chart angle bound in the limit.** -/
theorem up_lim (z0 z1 : CR) (a b c : GQ) (e : Q) (he : ratPos.nn e) (hc : gmul c a = (oneQ, zeroQ)) (N0 : Nat)
    (H : ∀ n, N0 ≤ n → ratPos.nn (A (M (M e e) (A (A ratR.zero (gnorm2 (z0 n))) (gnorm2 (z1 n))))
      (N (M (A T2 T2) (A (gnorm2 (gsub (z0 n) a)) (gnorm2 (gsub (z1 n) b))))))) :
    AngleLe [z0, z1] [cst (oneQ, zeroQ), cst (gmul c b)] e := by
  intro η hη
  refine ⟨N0, fun n hn => ang_up (z0 n) (z1 n) a b c (addQ e η) hc (ang_near _ _ _ _ _ ?_)⟩
  have hη' := TriangPt0.nn_of_pos η hη
  have hZ : ratPos.nn (A (A ratR.zero (gnorm2 (z0 n))) (gnorm2 (z1 n))) :=
    ratPos.nn_add _ _ (ratPos.nn_add _ _ ⟨0, rfl⟩ (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)))
      (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _))
  show ratPos.nn (A (M (M (A e η) (A e η)) (A (A ratR.zero (gnorm2 (z0 n))) (gnorm2 (z1 n))))
    (N (M (A T2 T2) (A (gnorm2 (gsub (z0 n) a)) (gnorm2 (gsub (z1 n) b))))))
  rw [mono_id]
  exact ratPos.nn_add _ _ (H n hn)
    (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hη' (ratPos.nn_add _ _ (ratPos.nn_add _ _ he he) hη')) hZ)

end AngScale

#print axioms AngScale.gm_comm
#print axioms AngScale.gm_assoc
#print axioms AngScale.gm_sub
#print axioms AngScale.wedge_c
#print axioms AngScale.scale_id
#print axioms AngScale.ang_up
#print axioms AngScale.near_id
#print axioms AngScale.ang_near
#print axioms AngScale.up_lim

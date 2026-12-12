/-
  hodge/AngApprox.lean — HODGE goal HC-T1c-e4f (onto, lower case, angle part): a point z close to a fixed vector
  g = (g₀, g₁) makes a small angle with a target p when the wedge g ∧ p is small:
    16 |z − g|² ≤ e² |z|²   and   8 |g₀p₁ − g₁p₀|² ≤ e² |z|² |p|²   ⇒   AngleLeN z p e.
  (In the lower case p = [fn d̄ : fd] or [c d̄ : 1] and g ∧ p = g₁·X with the defect X of hodge/LoWedge, hodge/LoClamp.)
    key        2(e²ZP − 2|z∧p|²) = P(e²Z − 16D) + (e²ZP − 8|g∧p|²) + 4(|d∧p − g∧p|² + 2|d₀p₁ + d₁p₀|²)
               + 16(|d₀|²|p₀|² + |d₁|²|p₁|²)      (d = z − g; one ring identity in the twelve real parts)
    ang_approx the statement
  Lean 4 core plus hodge/AngleWedge. Proofs by hand.
-/
import hodge.AngleWedge

namespace AngApprox
open Open.HodgeF LibRat Open.RQ P1OctBox AngleW AngleWedge

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "T2" => A ratR.one ratR.one

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
/-- The ring identity behind the angle bound. -/
theorem key (e z0a z0b z1a z1b ga gb ha hb pa pb qa qb : Q) :
    M T2 (A (M (M e e) (M (A (A ratR.zero (A (M (z0a) (z0a)) (M (z0b) (z0b)))) (A (M (z1a) (z1a)) (M (z1b) (z1b)))) (A (A ratR.zero (A (M (pa) (pa)) (M (pb) (pb)))) (A (M (qa) (qa)) (M (qb) (qb)))))) (N (A (A (M (A (A (M (z0a) (qa)) (N (M (z0b) (qb)))) (N (A (M (z1a) (pa)) (N (M (z1b) (pb)))))) (A (A (M (z0a) (qa)) (N (M (z0b) (qb)))) (N (A (M (z1a) (pa)) (N (M (z1b) (pb))))))) (M (A (A (M (z0a) (qb)) (M (z0b) (qa))) (N (A (M (z1a) (pb)) (M (z1b) (pa))))) (A (A (M (z0a) (qb)) (M (z0b) (qa))) (N (A (M (z1a) (pb)) (M (z1b) (pa))))))) (A (M (A (A (M (z0a) (qa)) (N (M (z0b) (qb)))) (N (A (M (z1a) (pa)) (N (M (z1b) (pb)))))) (A (A (M (z0a) (qa)) (N (M (z0b) (qb)))) (N (A (M (z1a) (pa)) (N (M (z1b) (pb))))))) (M (A (A (M (z0a) (qb)) (M (z0b) (qa))) (N (A (M (z1a) (pb)) (M (z1b) (pa))))) (A (A (M (z0a) (qb)) (M (z0b) (qa))) (N (A (M (z1a) (pb)) (M (z1b) (pa))))))))))
      = A (A (A (M (A (A ratR.zero (A (M (pa) (pa)) (M (pb) (pb)))) (A (M (qa) (qa)) (M (qb) (qb)))) (A (M (M e e) (A (A ratR.zero (A (M (z0a) (z0a)) (M (z0b) (z0b)))) (A (M (z1a) (z1a)) (M (z1b) (z1b))))) (N (M (M (M T2 T2) (M T2 T2)) (A (A (M (A (z0a) (N (ga))) (A (z0a) (N (ga)))) (M (A (z0b) (N (gb))) (A (z0b) (N (gb))))) (A (M (A (z1a) (N (ha))) (A (z1a) (N (ha)))) (M (A (z1b) (N (hb))) (A (z1b) (N (hb)))))))))) (A (M (M e e) (M (A (A ratR.zero (A (M (z0a) (z0a)) (M (z0b) (z0b)))) (A (M (z1a) (z1a)) (M (z1b) (z1b)))) (A (A ratR.zero (A (M (pa) (pa)) (M (pb) (pb)))) (A (M (qa) (qa)) (M (qb) (qb)))))) (N (M (M T2 (M T2 T2)) (A (M (A (A (M (ga) (qa)) (N (M (gb) (qb)))) (N (A (M (ha) (pa)) (N (M (hb) (pb)))))) (A (A (M (ga) (qa)) (N (M (gb) (qb)))) (N (A (M (ha) (pa)) (N (M (hb) (pb))))))) (M (A (A (M (ga) (qb)) (M (gb) (qa))) (N (A (M (ha) (pb)) (M (hb) (pa))))) (A (A (M (ga) (qb)) (M (gb) (qa))) (N (A (M (ha) (pb)) (M (hb) (pa))))))))))) (M (M T2 T2) (A (A (M (A (A (A (M (A (z0a) (N (ga))) (qa)) (N (M (A (z0b) (N (gb))) (qb)))) (N (A (M (A (z1a) (N (ha))) (pa)) (N (M (A (z1b) (N (hb))) (pb)))))) (N (A (A (M (ga) (qa)) (N (M (gb) (qb)))) (N (A (M (ha) (pa)) (N (M (hb) (pb)))))))) (A (A (A (M (A (z0a) (N (ga))) (qa)) (N (M (A (z0b) (N (gb))) (qb)))) (N (A (M (A (z1a) (N (ha))) (pa)) (N (M (A (z1b) (N (hb))) (pb)))))) (N (A (A (M (ga) (qa)) (N (M (gb) (qb)))) (N (A (M (ha) (pa)) (N (M (hb) (pb))))))))) (M (A (A (A (M (A (z0a) (N (ga))) (qb)) (M (A (z0b) (N (gb))) (qa))) (N (A (M (A (z1a) (N (ha))) (pb)) (M (A (z1b) (N (hb))) (pa))))) (N (A (A (M (ga) (qb)) (M (gb) (qa))) (N (A (M (ha) (pb)) (M (hb) (pa))))))) (A (A (A (M (A (z0a) (N (ga))) (qb)) (M (A (z0b) (N (gb))) (qa))) (N (A (M (A (z1a) (N (ha))) (pb)) (M (A (z1b) (N (hb))) (pa))))) (N (A (A (M (ga) (qb)) (M (gb) (qa))) (N (A (M (ha) (pb)) (M (hb) (pa))))))))) (M T2 (A (M (A (A (M (A (z0a) (N (ga))) (qa)) (N (M (A (z0b) (N (gb))) (qb)))) (A (M (A (z1a) (N (ha))) (pa)) (N (M (A (z1b) (N (hb))) (pb))))) (A (A (M (A (z0a) (N (ga))) (qa)) (N (M (A (z0b) (N (gb))) (qb)))) (A (M (A (z1a) (N (ha))) (pa)) (N (M (A (z1b) (N (hb))) (pb)))))) (M (A (A (M (A (z0a) (N (ga))) (qb)) (M (A (z0b) (N (gb))) (qa))) (A (M (A (z1a) (N (ha))) (pb)) (M (A (z1b) (N (hb))) (pa)))) (A (A (M (A (z0a) (N (ga))) (qb)) (M (A (z0b) (N (gb))) (qa))) (A (M (A (z1a) (N (ha))) (pb)) (M (A (z1b) (N (hb))) (pa)))))))))) (M (M (M T2 T2) (M T2 T2)) (A (M (A (M (A (z0a) (N (ga))) (A (z0a) (N (ga)))) (M (A (z0b) (N (gb))) (A (z0b) (N (gb))))) (A (M (pa) (pa)) (M (pb) (pb)))) (M (A (M (A (z1a) (N (ha))) (A (z1a) (N (ha)))) (M (A (z1b) (N (hb))) (A (z1b) (N (hb))))) (A (M (qa) (qa)) (M (qb) (qb)))))) := by
  lib_ring

/-- 1/2. -/
def i2 : Q := normQ 1 2 (Nat.succ_le_succ (Nat.zero_le 1))

theorem inv2 : M T2 i2 = ratR.one := rfl

theorem cancel2 (x : Q) (h : ratPos.nn (M T2 x)) : ratPos.nn x := by
  have e : x = M i2 (M T2 x) := by
    have e1 : M i2 (M T2 x) = M (M T2 i2) x := by
      generalize i2 = v
      lib_ring
    rw [e1, inv2]
    lib_ring
  rw [e]
  exact ratPos.nn_mul _ _ ⟨1, rfl⟩ h

/-- **Close to g and g ∧ p small ⇒ small angle with p.** -/
theorem ang_approx (z0 z1 g0 g1 p0 p1 : GQ) (e : Q)
    (h1 : ratPos.nn (A (M (M e e) (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1)))
      (N (M (M (M T2 T2) (M T2 T2)) (A (gnorm2 (gsub z0 g0)) (gnorm2 (gsub z1 g1)))))))
    (h2 : ratPos.nn (A (M (M e e) (M (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1)) (A (A ratR.zero (gnorm2 p0)) (gnorm2 p1))))
      (N (M (M T2 (M T2 T2)) (gnorm2 (gsub (gmul g0 p1) (gmul g1 p0))))))) :
    AngleLeN [z0, z1] [p0, p1] e := by
  apply ang_wedge
  apply cancel2
  have hP : ratPos.nn (A (A ratR.zero (gnorm2 p0)) (gnorm2 p1)) :=
    ratPos.nn_add _ _ (ratPos.nn_add _ _ ⟨0, rfl⟩ (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)))
      (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _))
  have k := key e z0.1 z0.2 z1.1 z1.2 g0.1 g0.2 g1.1 g1.2 p0.1 p0.2 p1.1 p1.2
  have s1 := ratPos.nn_mul _ _ hP h1
  have s3 : ratPos.nn (M (M T2 T2) (A (gnorm2 (gsub (gsub (gmul (gsub z0 g0) p1) (gmul (gsub z1 g1) p0))
      (gsub (gmul g0 p1) (gmul g1 p0))))
      (M T2 (gnorm2 (gadd (gmul (gsub z0 g0) p1) (gmul (gsub z1 g1) p0)))))) :=
    ratPos.nn_mul _ _ ⟨4, rfl⟩
      (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _))
        (ratPos.nn_mul _ _ (ratPos.nn_add _ _ ⟨1, rfl⟩ ⟨1, rfl⟩) (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _))))
  have s4 : ratPos.nn (M (M (M T2 T2) (M T2 T2)) (A (M (gnorm2 (gsub z0 g0)) (gnorm2 p0))
      (M (gnorm2 (gsub z1 g1)) (gnorm2 p1)))) :=
    ratPos.nn_mul _ _ ⟨16, rfl⟩ (ratPos.nn_add _ _
      (ratPos.nn_mul _ _ (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)) (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)))
      (ratPos.nn_mul _ _ (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)) (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _))))
  have t := ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ s1 h2) s3) s4
  have t' : ratPos.nn (A (A (A (M (A (A ratR.zero (A (M (p0.1) (p0.1)) (M (p0.2) (p0.2)))) (A (M (p1.1) (p1.1)) (M (p1.2) (p1.2)))) (A (M (M e e) (A (A ratR.zero (A (M (z0.1) (z0.1)) (M (z0.2) (z0.2)))) (A (M (z1.1) (z1.1)) (M (z1.2) (z1.2))))) (N (M (M (M T2 T2) (M T2 T2)) (A (A (M (A (z0.1) (N (g0.1))) (A (z0.1) (N (g0.1)))) (M (A (z0.2) (N (g0.2))) (A (z0.2) (N (g0.2))))) (A (M (A (z1.1) (N (g1.1))) (A (z1.1) (N (g1.1)))) (M (A (z1.2) (N (g1.2))) (A (z1.2) (N (g1.2)))))))))) (A (M (M e e) (M (A (A ratR.zero (A (M (z0.1) (z0.1)) (M (z0.2) (z0.2)))) (A (M (z1.1) (z1.1)) (M (z1.2) (z1.2)))) (A (A ratR.zero (A (M (p0.1) (p0.1)) (M (p0.2) (p0.2)))) (A (M (p1.1) (p1.1)) (M (p1.2) (p1.2)))))) (N (M (M T2 (M T2 T2)) (A (M (A (A (M (g0.1) (p1.1)) (N (M (g0.2) (p1.2)))) (N (A (M (g1.1) (p0.1)) (N (M (g1.2) (p0.2)))))) (A (A (M (g0.1) (p1.1)) (N (M (g0.2) (p1.2)))) (N (A (M (g1.1) (p0.1)) (N (M (g1.2) (p0.2))))))) (M (A (A (M (g0.1) (p1.2)) (M (g0.2) (p1.1))) (N (A (M (g1.1) (p0.2)) (M (g1.2) (p0.1))))) (A (A (M (g0.1) (p1.2)) (M (g0.2) (p1.1))) (N (A (M (g1.1) (p0.2)) (M (g1.2) (p0.1))))))))))) (M (M T2 T2) (A (A (M (A (A (A (M (A (z0.1) (N (g0.1))) (p1.1)) (N (M (A (z0.2) (N (g0.2))) (p1.2)))) (N (A (M (A (z1.1) (N (g1.1))) (p0.1)) (N (M (A (z1.2) (N (g1.2))) (p0.2)))))) (N (A (A (M (g0.1) (p1.1)) (N (M (g0.2) (p1.2)))) (N (A (M (g1.1) (p0.1)) (N (M (g1.2) (p0.2)))))))) (A (A (A (M (A (z0.1) (N (g0.1))) (p1.1)) (N (M (A (z0.2) (N (g0.2))) (p1.2)))) (N (A (M (A (z1.1) (N (g1.1))) (p0.1)) (N (M (A (z1.2) (N (g1.2))) (p0.2)))))) (N (A (A (M (g0.1) (p1.1)) (N (M (g0.2) (p1.2)))) (N (A (M (g1.1) (p0.1)) (N (M (g1.2) (p0.2))))))))) (M (A (A (A (M (A (z0.1) (N (g0.1))) (p1.2)) (M (A (z0.2) (N (g0.2))) (p1.1))) (N (A (M (A (z1.1) (N (g1.1))) (p0.2)) (M (A (z1.2) (N (g1.2))) (p0.1))))) (N (A (A (M (g0.1) (p1.2)) (M (g0.2) (p1.1))) (N (A (M (g1.1) (p0.2)) (M (g1.2) (p0.1))))))) (A (A (A (M (A (z0.1) (N (g0.1))) (p1.2)) (M (A (z0.2) (N (g0.2))) (p1.1))) (N (A (M (A (z1.1) (N (g1.1))) (p0.2)) (M (A (z1.2) (N (g1.2))) (p0.1))))) (N (A (A (M (g0.1) (p1.2)) (M (g0.2) (p1.1))) (N (A (M (g1.1) (p0.2)) (M (g1.2) (p0.1))))))))) (M T2 (A (M (A (A (M (A (z0.1) (N (g0.1))) (p1.1)) (N (M (A (z0.2) (N (g0.2))) (p1.2)))) (A (M (A (z1.1) (N (g1.1))) (p0.1)) (N (M (A (z1.2) (N (g1.2))) (p0.2))))) (A (A (M (A (z0.1) (N (g0.1))) (p1.1)) (N (M (A (z0.2) (N (g0.2))) (p1.2)))) (A (M (A (z1.1) (N (g1.1))) (p0.1)) (N (M (A (z1.2) (N (g1.2))) (p0.2)))))) (M (A (A (M (A (z0.1) (N (g0.1))) (p1.2)) (M (A (z0.2) (N (g0.2))) (p1.1))) (A (M (A (z1.1) (N (g1.1))) (p0.2)) (M (A (z1.2) (N (g1.2))) (p0.1)))) (A (A (M (A (z0.1) (N (g0.1))) (p1.2)) (M (A (z0.2) (N (g0.2))) (p1.1))) (A (M (A (z1.1) (N (g1.1))) (p0.2)) (M (A (z1.2) (N (g1.2))) (p0.1)))))))))) (M (M (M T2 T2) (M T2 T2)) (A (M (A (M (A (z0.1) (N (g0.1))) (A (z0.1) (N (g0.1)))) (M (A (z0.2) (N (g0.2))) (A (z0.2) (N (g0.2))))) (A (M (p0.1) (p0.1)) (M (p0.2) (p0.2)))) (M (A (M (A (z1.1) (N (g1.1))) (A (z1.1) (N (g1.1)))) (M (A (z1.2) (N (g1.2))) (A (z1.2) (N (g1.2))))) (A (M (p1.1) (p1.1)) (M (p1.2) (p1.2))))))) := t
  rw [← k] at t'
  exact t'

end AngApprox

#print axioms AngApprox.key
#print axioms AngApprox.i2
#print axioms AngApprox.inv2
#print axioms AngApprox.cancel2
#print axioms AngApprox.ang_approx

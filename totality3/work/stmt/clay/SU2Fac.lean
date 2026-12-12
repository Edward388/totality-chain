/-
  stmt/clay/SU2Fac — T45C-b5d: a unit quaternion a + b i + c j + d k (as the matrix quatM a b c d) whose two complex
  coordinates z = a + i b, w = c + i d are bounded away from 0 is a finite product of exponentials exp(θ e1),
  exp(θ e2) (fac_big).  With x = |z|, y = |w| (CxNorm), unit z/|z| = (z1, z2), w/|w| = (w1, w2), a square root u of
  P = (z/|z|)(w/|w|) (cx_sqrt: HalfPt, or i · the half point of −P, the sign decided at a rational approximation)
  and v = ū z/|z|,
      diag(u, ū) · [[x, y], [−y, x]] · diag(v, v̄) = quatM (x Re(uv)) (x Im(uv)) (y Re(u v̄)) (y Im(u v̄))   (prod3)
  and u v = z/|z|, u v̄ = u² conj(z/|z|) = w/|w|; each factor is a unit point of e1 or e2 (UnitRep.rep_unit).
  Lean 4 core only, no axioms.
-/
import stmt.clay.UnitRep
import stmt.clay.CxNorm
import stmt.clay.SimpleSU2

namespace Open.YangMillsC.SU2Fac

open LibRat Open.YangMills Open.YangMillsC DetChain LibRing LibCS LibGron LibCauchy Open.YangMillsC.CSBound
  Open.YangMillsC.PowSU2 Open.YangMillsC.Bisect Open.YangMillsC.AngleR Open.YangMillsC.Normalize Open.YangMillsC.RMAlg
  Open.YangMillsC.HalfPt Open.YangMillsC.ExpPt Open.YangMillsC.ProdList Open.YangMillsC.UnitRep Open.YangMillsC.CxNorm
  Open.YangMillsC.SimpleSU2

local notation "Cl" => LibCauchy.Close LibRat.ratR LibRat.ratPos
local notation "Le" => LibGron.le LibRat.ratR LibRat.ratPos

/-! ## the generators e1 = diag(i, −i), e2 = [[0, 1], [−1, 0]] -/

theorem ent1 : Ent e1 := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem ent2 : Ent e2 := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem dl1 : dl e1 = ratR.one := rfl
theorem dl2 : dl e2 = ratR.one := rfl
theorem hd1 : Cl ratR.one (dl e1) ratR.zero := by rw [dl1]; exact ⟨sgnB_t _ rfl, sgnB_t _ rfl⟩
theorem hd2 : Cl ratR.one (dl e2) ratR.zero := by rw [dl2]; exact ⟨sgnB_t _ rfl, sgnB_t _ rfl⟩

/-! ## the product diag(u) R(x, y) diag(v) -/

set_option maxRecDepth 4000 in
/-- **the entries of diag(u, ū) [[x, y], [−y, x]] diag(v, v̄)** (exact at every index) -/
theorem prod3 (u1 u2 x y v1 v2 : RS) :
    rmEq 2 (rmMul 2 (rmPt e1 u1 u2) (rmMul 2 (rmPt e2 x y) (rmPt e1 v1 v2)))
      (quatM (fun n => ratR.mul (x n) (sub ratR (ratR.mul (u1 n) (v1 n)) (ratR.mul (u2 n) (v2 n))))
        (fun n => ratR.mul (x n) (ratR.add (ratR.mul (u1 n) (v2 n)) (ratR.mul (u2 n) (v1 n))))
        (fun n => ratR.mul (y n) (ratR.add (ratR.mul (u1 n) (v1 n)) (ratR.mul (u2 n) (v2 n))))
        (fun n => ratR.mul (y n) (sub ratR (ratR.mul (u2 n) (v1 n)) (ratR.mul (u1 n) (v2 n))))) := fun i j hi hj => by
  rcases ExpPt.lt2 hi with h1 | h1 <;> rcases ExpPt.lt2 hj with h2 | h2 <;> subst h1 <;> subst h2
  · exact ⟨eqv_ev ⟨0, fun n _ => by
        show (ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.one (u1 n)) (ratR.mul ratR.zero (u2 n))) (ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.one (x n)) (ratR.mul ratR.zero (y n))) (ratR.add (ratR.mul ratR.one (v1 n)) (ratR.mul ratR.zero (v2 n)))) (ratR.neg (ratR.mul (ratR.mul ratR.zero (y n)) (ratR.mul ratR.one (v2 n)))))) (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.zero (x n)) (ratR.mul ratR.one (y n))) (ratR.add (ratR.mul ratR.zero (v1 n)) (ratR.mul (ratR.neg ratR.zero) (v2 n)))) (ratR.neg (ratR.mul (ratR.mul ratR.zero (y n)) (ratR.mul ratR.zero (v2 n))))))) (ratR.neg (ratR.mul (ratR.mul ratR.one (u2 n)) (ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.one (x n)) (ratR.mul ratR.zero (y n))) (ratR.mul ratR.one (v2 n))) (ratR.mul (ratR.mul ratR.zero (y n)) (ratR.add (ratR.mul ratR.one (v1 n)) (ratR.mul ratR.zero (v2 n)))))) (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.zero (x n)) (ratR.mul ratR.one (y n))) (ratR.mul ratR.zero (v2 n))) (ratR.mul (ratR.mul ratR.zero (y n)) (ratR.add (ratR.mul ratR.zero (v1 n)) (ratR.mul (ratR.neg ratR.zero) (v2 n)))))))))) (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.zero (u1 n)) (ratR.mul ratR.zero (u2 n))) (ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.zero (x n)) (ratR.mul (ratR.neg ratR.one) (y n))) (ratR.add (ratR.mul ratR.one (v1 n)) (ratR.mul ratR.zero (v2 n)))) (ratR.neg (ratR.mul (ratR.mul ratR.zero (y n)) (ratR.mul ratR.one (v2 n)))))) (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.one (x n)) (ratR.mul ratR.zero (y n))) (ratR.add (ratR.mul ratR.zero (v1 n)) (ratR.mul (ratR.neg ratR.zero) (v2 n)))) (ratR.neg (ratR.mul (ratR.mul (ratR.neg ratR.zero) (y n)) (ratR.mul ratR.zero (v2 n))))))) (ratR.neg (ratR.mul (ratR.mul ratR.zero (u2 n)) (ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.zero (x n)) (ratR.mul (ratR.neg ratR.one) (y n))) (ratR.mul ratR.one (v2 n))) (ratR.mul (ratR.mul ratR.zero (y n)) (ratR.add (ratR.mul ratR.one (v1 n)) (ratR.mul ratR.zero (v2 n)))))) (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.one (x n)) (ratR.mul ratR.zero (y n))) (ratR.mul ratR.zero (v2 n))) (ratR.mul (ratR.mul (ratR.neg ratR.zero) (y n)) (ratR.add (ratR.mul ratR.zero (v1 n)) (ratR.mul (ratR.neg ratR.zero) (v2 n)))))))))) =
          (ratR.mul (x n) (sub ratR (ratR.mul (u1 n) (v1 n)) (ratR.mul (u2 n) (v2 n))))
        (try unfold sub); lib_ring⟩,
      eqv_ev ⟨0, fun n _ => by
        show (ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.one (u1 n)) (ratR.mul ratR.zero (u2 n))) (ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.one (x n)) (ratR.mul ratR.zero (y n))) (ratR.mul ratR.one (v2 n))) (ratR.mul (ratR.mul ratR.zero (y n)) (ratR.add (ratR.mul ratR.one (v1 n)) (ratR.mul ratR.zero (v2 n)))))) (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.zero (x n)) (ratR.mul ratR.one (y n))) (ratR.mul ratR.zero (v2 n))) (ratR.mul (ratR.mul ratR.zero (y n)) (ratR.add (ratR.mul ratR.zero (v1 n)) (ratR.mul (ratR.neg ratR.zero) (v2 n))))))) (ratR.mul (ratR.mul ratR.one (u2 n)) (ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.one (x n)) (ratR.mul ratR.zero (y n))) (ratR.add (ratR.mul ratR.one (v1 n)) (ratR.mul ratR.zero (v2 n)))) (ratR.neg (ratR.mul (ratR.mul ratR.zero (y n)) (ratR.mul ratR.one (v2 n)))))) (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.zero (x n)) (ratR.mul ratR.one (y n))) (ratR.add (ratR.mul ratR.zero (v1 n)) (ratR.mul (ratR.neg ratR.zero) (v2 n)))) (ratR.neg (ratR.mul (ratR.mul ratR.zero (y n)) (ratR.mul ratR.zero (v2 n))))))))) (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.zero (u1 n)) (ratR.mul ratR.zero (u2 n))) (ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.zero (x n)) (ratR.mul (ratR.neg ratR.one) (y n))) (ratR.mul ratR.one (v2 n))) (ratR.mul (ratR.mul ratR.zero (y n)) (ratR.add (ratR.mul ratR.one (v1 n)) (ratR.mul ratR.zero (v2 n)))))) (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.one (x n)) (ratR.mul ratR.zero (y n))) (ratR.mul ratR.zero (v2 n))) (ratR.mul (ratR.mul (ratR.neg ratR.zero) (y n)) (ratR.add (ratR.mul ratR.zero (v1 n)) (ratR.mul (ratR.neg ratR.zero) (v2 n))))))) (ratR.mul (ratR.mul ratR.zero (u2 n)) (ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.zero (x n)) (ratR.mul (ratR.neg ratR.one) (y n))) (ratR.add (ratR.mul ratR.one (v1 n)) (ratR.mul ratR.zero (v2 n)))) (ratR.neg (ratR.mul (ratR.mul ratR.zero (y n)) (ratR.mul ratR.one (v2 n)))))) (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.one (x n)) (ratR.mul ratR.zero (y n))) (ratR.add (ratR.mul ratR.zero (v1 n)) (ratR.mul (ratR.neg ratR.zero) (v2 n)))) (ratR.neg (ratR.mul (ratR.mul (ratR.neg ratR.zero) (y n)) (ratR.mul ratR.zero (v2 n))))))))) =
          (ratR.mul (x n) (ratR.add (ratR.mul (u1 n) (v2 n)) (ratR.mul (u2 n) (v1 n))))
        (try unfold sub); lib_ring⟩⟩
  · exact ⟨eqv_ev ⟨0, fun n _ => by
        show (ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.one (u1 n)) (ratR.mul ratR.zero (u2 n))) (ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.one (x n)) (ratR.mul ratR.zero (y n))) (ratR.add (ratR.mul ratR.zero (v1 n)) (ratR.mul ratR.zero (v2 n)))) (ratR.neg (ratR.mul (ratR.mul ratR.zero (y n)) (ratR.mul ratR.zero (v2 n)))))) (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.zero (x n)) (ratR.mul ratR.one (y n))) (ratR.add (ratR.mul ratR.one (v1 n)) (ratR.mul ratR.zero (v2 n)))) (ratR.neg (ratR.mul (ratR.mul ratR.zero (y n)) (ratR.mul (ratR.neg ratR.one) (v2 n))))))) (ratR.neg (ratR.mul (ratR.mul ratR.one (u2 n)) (ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.one (x n)) (ratR.mul ratR.zero (y n))) (ratR.mul ratR.zero (v2 n))) (ratR.mul (ratR.mul ratR.zero (y n)) (ratR.add (ratR.mul ratR.zero (v1 n)) (ratR.mul ratR.zero (v2 n)))))) (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.zero (x n)) (ratR.mul ratR.one (y n))) (ratR.mul (ratR.neg ratR.one) (v2 n))) (ratR.mul (ratR.mul ratR.zero (y n)) (ratR.add (ratR.mul ratR.one (v1 n)) (ratR.mul ratR.zero (v2 n)))))))))) (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.zero (u1 n)) (ratR.mul ratR.zero (u2 n))) (ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.zero (x n)) (ratR.mul (ratR.neg ratR.one) (y n))) (ratR.add (ratR.mul ratR.zero (v1 n)) (ratR.mul ratR.zero (v2 n)))) (ratR.neg (ratR.mul (ratR.mul ratR.zero (y n)) (ratR.mul ratR.zero (v2 n)))))) (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.one (x n)) (ratR.mul ratR.zero (y n))) (ratR.add (ratR.mul ratR.one (v1 n)) (ratR.mul ratR.zero (v2 n)))) (ratR.neg (ratR.mul (ratR.mul (ratR.neg ratR.zero) (y n)) (ratR.mul (ratR.neg ratR.one) (v2 n))))))) (ratR.neg (ratR.mul (ratR.mul ratR.zero (u2 n)) (ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.zero (x n)) (ratR.mul (ratR.neg ratR.one) (y n))) (ratR.mul ratR.zero (v2 n))) (ratR.mul (ratR.mul ratR.zero (y n)) (ratR.add (ratR.mul ratR.zero (v1 n)) (ratR.mul ratR.zero (v2 n)))))) (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.one (x n)) (ratR.mul ratR.zero (y n))) (ratR.mul (ratR.neg ratR.one) (v2 n))) (ratR.mul (ratR.mul (ratR.neg ratR.zero) (y n)) (ratR.add (ratR.mul ratR.one (v1 n)) (ratR.mul ratR.zero (v2 n)))))))))) =
          (ratR.mul (y n) (ratR.add (ratR.mul (u1 n) (v1 n)) (ratR.mul (u2 n) (v2 n))))
        (try unfold sub); lib_ring⟩,
      eqv_ev ⟨0, fun n _ => by
        show (ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.one (u1 n)) (ratR.mul ratR.zero (u2 n))) (ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.one (x n)) (ratR.mul ratR.zero (y n))) (ratR.mul ratR.zero (v2 n))) (ratR.mul (ratR.mul ratR.zero (y n)) (ratR.add (ratR.mul ratR.zero (v1 n)) (ratR.mul ratR.zero (v2 n)))))) (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.zero (x n)) (ratR.mul ratR.one (y n))) (ratR.mul (ratR.neg ratR.one) (v2 n))) (ratR.mul (ratR.mul ratR.zero (y n)) (ratR.add (ratR.mul ratR.one (v1 n)) (ratR.mul ratR.zero (v2 n))))))) (ratR.mul (ratR.mul ratR.one (u2 n)) (ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.one (x n)) (ratR.mul ratR.zero (y n))) (ratR.add (ratR.mul ratR.zero (v1 n)) (ratR.mul ratR.zero (v2 n)))) (ratR.neg (ratR.mul (ratR.mul ratR.zero (y n)) (ratR.mul ratR.zero (v2 n)))))) (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.zero (x n)) (ratR.mul ratR.one (y n))) (ratR.add (ratR.mul ratR.one (v1 n)) (ratR.mul ratR.zero (v2 n)))) (ratR.neg (ratR.mul (ratR.mul ratR.zero (y n)) (ratR.mul (ratR.neg ratR.one) (v2 n))))))))) (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.zero (u1 n)) (ratR.mul ratR.zero (u2 n))) (ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.zero (x n)) (ratR.mul (ratR.neg ratR.one) (y n))) (ratR.mul ratR.zero (v2 n))) (ratR.mul (ratR.mul ratR.zero (y n)) (ratR.add (ratR.mul ratR.zero (v1 n)) (ratR.mul ratR.zero (v2 n)))))) (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.one (x n)) (ratR.mul ratR.zero (y n))) (ratR.mul (ratR.neg ratR.one) (v2 n))) (ratR.mul (ratR.mul (ratR.neg ratR.zero) (y n)) (ratR.add (ratR.mul ratR.one (v1 n)) (ratR.mul ratR.zero (v2 n))))))) (ratR.mul (ratR.mul ratR.zero (u2 n)) (ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.zero (x n)) (ratR.mul (ratR.neg ratR.one) (y n))) (ratR.add (ratR.mul ratR.zero (v1 n)) (ratR.mul ratR.zero (v2 n)))) (ratR.neg (ratR.mul (ratR.mul ratR.zero (y n)) (ratR.mul ratR.zero (v2 n)))))) (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.one (x n)) (ratR.mul ratR.zero (y n))) (ratR.add (ratR.mul ratR.one (v1 n)) (ratR.mul ratR.zero (v2 n)))) (ratR.neg (ratR.mul (ratR.mul (ratR.neg ratR.zero) (y n)) (ratR.mul (ratR.neg ratR.one) (v2 n))))))))) =
          (ratR.mul (y n) (sub ratR (ratR.mul (u2 n) (v1 n)) (ratR.mul (u1 n) (v2 n))))
        (try unfold sub); lib_ring⟩⟩
  · exact ⟨eqv_ev ⟨0, fun n _ => by
        show (ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.zero (u1 n)) (ratR.mul (ratR.neg ratR.zero) (u2 n))) (ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.one (x n)) (ratR.mul ratR.zero (y n))) (ratR.add (ratR.mul ratR.one (v1 n)) (ratR.mul ratR.zero (v2 n)))) (ratR.neg (ratR.mul (ratR.mul ratR.zero (y n)) (ratR.mul ratR.one (v2 n)))))) (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.zero (x n)) (ratR.mul ratR.one (y n))) (ratR.add (ratR.mul ratR.zero (v1 n)) (ratR.mul (ratR.neg ratR.zero) (v2 n)))) (ratR.neg (ratR.mul (ratR.mul ratR.zero (y n)) (ratR.mul ratR.zero (v2 n))))))) (ratR.neg (ratR.mul (ratR.mul ratR.zero (u2 n)) (ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.one (x n)) (ratR.mul ratR.zero (y n))) (ratR.mul ratR.one (v2 n))) (ratR.mul (ratR.mul ratR.zero (y n)) (ratR.add (ratR.mul ratR.one (v1 n)) (ratR.mul ratR.zero (v2 n)))))) (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.zero (x n)) (ratR.mul ratR.one (y n))) (ratR.mul ratR.zero (v2 n))) (ratR.mul (ratR.mul ratR.zero (y n)) (ratR.add (ratR.mul ratR.zero (v1 n)) (ratR.mul (ratR.neg ratR.zero) (v2 n)))))))))) (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.one (u1 n)) (ratR.mul ratR.zero (u2 n))) (ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.zero (x n)) (ratR.mul (ratR.neg ratR.one) (y n))) (ratR.add (ratR.mul ratR.one (v1 n)) (ratR.mul ratR.zero (v2 n)))) (ratR.neg (ratR.mul (ratR.mul ratR.zero (y n)) (ratR.mul ratR.one (v2 n)))))) (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.one (x n)) (ratR.mul ratR.zero (y n))) (ratR.add (ratR.mul ratR.zero (v1 n)) (ratR.mul (ratR.neg ratR.zero) (v2 n)))) (ratR.neg (ratR.mul (ratR.mul (ratR.neg ratR.zero) (y n)) (ratR.mul ratR.zero (v2 n))))))) (ratR.neg (ratR.mul (ratR.mul (ratR.neg ratR.one) (u2 n)) (ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.zero (x n)) (ratR.mul (ratR.neg ratR.one) (y n))) (ratR.mul ratR.one (v2 n))) (ratR.mul (ratR.mul ratR.zero (y n)) (ratR.add (ratR.mul ratR.one (v1 n)) (ratR.mul ratR.zero (v2 n)))))) (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.one (x n)) (ratR.mul ratR.zero (y n))) (ratR.mul ratR.zero (v2 n))) (ratR.mul (ratR.mul (ratR.neg ratR.zero) (y n)) (ratR.add (ratR.mul ratR.zero (v1 n)) (ratR.mul (ratR.neg ratR.zero) (v2 n)))))))))) =
          (ratR.neg (ratR.mul (y n) (ratR.add (ratR.mul (u1 n) (v1 n)) (ratR.mul (u2 n) (v2 n)))))
        (try unfold sub); lib_ring⟩,
      eqv_ev ⟨0, fun n _ => by
        show (ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.zero (u1 n)) (ratR.mul (ratR.neg ratR.zero) (u2 n))) (ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.one (x n)) (ratR.mul ratR.zero (y n))) (ratR.mul ratR.one (v2 n))) (ratR.mul (ratR.mul ratR.zero (y n)) (ratR.add (ratR.mul ratR.one (v1 n)) (ratR.mul ratR.zero (v2 n)))))) (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.zero (x n)) (ratR.mul ratR.one (y n))) (ratR.mul ratR.zero (v2 n))) (ratR.mul (ratR.mul ratR.zero (y n)) (ratR.add (ratR.mul ratR.zero (v1 n)) (ratR.mul (ratR.neg ratR.zero) (v2 n))))))) (ratR.mul (ratR.mul ratR.zero (u2 n)) (ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.one (x n)) (ratR.mul ratR.zero (y n))) (ratR.add (ratR.mul ratR.one (v1 n)) (ratR.mul ratR.zero (v2 n)))) (ratR.neg (ratR.mul (ratR.mul ratR.zero (y n)) (ratR.mul ratR.one (v2 n)))))) (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.zero (x n)) (ratR.mul ratR.one (y n))) (ratR.add (ratR.mul ratR.zero (v1 n)) (ratR.mul (ratR.neg ratR.zero) (v2 n)))) (ratR.neg (ratR.mul (ratR.mul ratR.zero (y n)) (ratR.mul ratR.zero (v2 n))))))))) (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.one (u1 n)) (ratR.mul ratR.zero (u2 n))) (ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.zero (x n)) (ratR.mul (ratR.neg ratR.one) (y n))) (ratR.mul ratR.one (v2 n))) (ratR.mul (ratR.mul ratR.zero (y n)) (ratR.add (ratR.mul ratR.one (v1 n)) (ratR.mul ratR.zero (v2 n)))))) (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.one (x n)) (ratR.mul ratR.zero (y n))) (ratR.mul ratR.zero (v2 n))) (ratR.mul (ratR.mul (ratR.neg ratR.zero) (y n)) (ratR.add (ratR.mul ratR.zero (v1 n)) (ratR.mul (ratR.neg ratR.zero) (v2 n))))))) (ratR.mul (ratR.mul (ratR.neg ratR.one) (u2 n)) (ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.zero (x n)) (ratR.mul (ratR.neg ratR.one) (y n))) (ratR.add (ratR.mul ratR.one (v1 n)) (ratR.mul ratR.zero (v2 n)))) (ratR.neg (ratR.mul (ratR.mul ratR.zero (y n)) (ratR.mul ratR.one (v2 n)))))) (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.one (x n)) (ratR.mul ratR.zero (y n))) (ratR.add (ratR.mul ratR.zero (v1 n)) (ratR.mul (ratR.neg ratR.zero) (v2 n)))) (ratR.neg (ratR.mul (ratR.mul (ratR.neg ratR.zero) (y n)) (ratR.mul ratR.zero (v2 n))))))))) =
          (ratR.mul (y n) (sub ratR (ratR.mul (u2 n) (v1 n)) (ratR.mul (u1 n) (v2 n))))
        (try unfold sub); lib_ring⟩⟩
  · exact ⟨eqv_ev ⟨0, fun n _ => by
        show (ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.zero (u1 n)) (ratR.mul (ratR.neg ratR.zero) (u2 n))) (ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.one (x n)) (ratR.mul ratR.zero (y n))) (ratR.add (ratR.mul ratR.zero (v1 n)) (ratR.mul ratR.zero (v2 n)))) (ratR.neg (ratR.mul (ratR.mul ratR.zero (y n)) (ratR.mul ratR.zero (v2 n)))))) (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.zero (x n)) (ratR.mul ratR.one (y n))) (ratR.add (ratR.mul ratR.one (v1 n)) (ratR.mul ratR.zero (v2 n)))) (ratR.neg (ratR.mul (ratR.mul ratR.zero (y n)) (ratR.mul (ratR.neg ratR.one) (v2 n))))))) (ratR.neg (ratR.mul (ratR.mul ratR.zero (u2 n)) (ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.one (x n)) (ratR.mul ratR.zero (y n))) (ratR.mul ratR.zero (v2 n))) (ratR.mul (ratR.mul ratR.zero (y n)) (ratR.add (ratR.mul ratR.zero (v1 n)) (ratR.mul ratR.zero (v2 n)))))) (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.zero (x n)) (ratR.mul ratR.one (y n))) (ratR.mul (ratR.neg ratR.one) (v2 n))) (ratR.mul (ratR.mul ratR.zero (y n)) (ratR.add (ratR.mul ratR.one (v1 n)) (ratR.mul ratR.zero (v2 n)))))))))) (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.one (u1 n)) (ratR.mul ratR.zero (u2 n))) (ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.zero (x n)) (ratR.mul (ratR.neg ratR.one) (y n))) (ratR.add (ratR.mul ratR.zero (v1 n)) (ratR.mul ratR.zero (v2 n)))) (ratR.neg (ratR.mul (ratR.mul ratR.zero (y n)) (ratR.mul ratR.zero (v2 n)))))) (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.one (x n)) (ratR.mul ratR.zero (y n))) (ratR.add (ratR.mul ratR.one (v1 n)) (ratR.mul ratR.zero (v2 n)))) (ratR.neg (ratR.mul (ratR.mul (ratR.neg ratR.zero) (y n)) (ratR.mul (ratR.neg ratR.one) (v2 n))))))) (ratR.neg (ratR.mul (ratR.mul (ratR.neg ratR.one) (u2 n)) (ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.zero (x n)) (ratR.mul (ratR.neg ratR.one) (y n))) (ratR.mul ratR.zero (v2 n))) (ratR.mul (ratR.mul ratR.zero (y n)) (ratR.add (ratR.mul ratR.zero (v1 n)) (ratR.mul ratR.zero (v2 n)))))) (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.one (x n)) (ratR.mul ratR.zero (y n))) (ratR.mul (ratR.neg ratR.one) (v2 n))) (ratR.mul (ratR.mul (ratR.neg ratR.zero) (y n)) (ratR.add (ratR.mul ratR.one (v1 n)) (ratR.mul ratR.zero (v2 n)))))))))) =
          (ratR.mul (x n) (sub ratR (ratR.mul (u1 n) (v1 n)) (ratR.mul (u2 n) (v2 n))))
        (try unfold sub); lib_ring⟩,
      eqv_ev ⟨0, fun n _ => by
        show (ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.zero (u1 n)) (ratR.mul (ratR.neg ratR.zero) (u2 n))) (ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.one (x n)) (ratR.mul ratR.zero (y n))) (ratR.mul ratR.zero (v2 n))) (ratR.mul (ratR.mul ratR.zero (y n)) (ratR.add (ratR.mul ratR.zero (v1 n)) (ratR.mul ratR.zero (v2 n)))))) (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.zero (x n)) (ratR.mul ratR.one (y n))) (ratR.mul (ratR.neg ratR.one) (v2 n))) (ratR.mul (ratR.mul ratR.zero (y n)) (ratR.add (ratR.mul ratR.one (v1 n)) (ratR.mul ratR.zero (v2 n))))))) (ratR.mul (ratR.mul ratR.zero (u2 n)) (ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.one (x n)) (ratR.mul ratR.zero (y n))) (ratR.add (ratR.mul ratR.zero (v1 n)) (ratR.mul ratR.zero (v2 n)))) (ratR.neg (ratR.mul (ratR.mul ratR.zero (y n)) (ratR.mul ratR.zero (v2 n)))))) (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.zero (x n)) (ratR.mul ratR.one (y n))) (ratR.add (ratR.mul ratR.one (v1 n)) (ratR.mul ratR.zero (v2 n)))) (ratR.neg (ratR.mul (ratR.mul ratR.zero (y n)) (ratR.mul (ratR.neg ratR.one) (v2 n))))))))) (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.one (u1 n)) (ratR.mul ratR.zero (u2 n))) (ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.zero (x n)) (ratR.mul (ratR.neg ratR.one) (y n))) (ratR.mul ratR.zero (v2 n))) (ratR.mul (ratR.mul ratR.zero (y n)) (ratR.add (ratR.mul ratR.zero (v1 n)) (ratR.mul ratR.zero (v2 n)))))) (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.one (x n)) (ratR.mul ratR.zero (y n))) (ratR.mul (ratR.neg ratR.one) (v2 n))) (ratR.mul (ratR.mul (ratR.neg ratR.zero) (y n)) (ratR.add (ratR.mul ratR.one (v1 n)) (ratR.mul ratR.zero (v2 n))))))) (ratR.mul (ratR.mul (ratR.neg ratR.one) (u2 n)) (ratR.add (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.zero (x n)) (ratR.mul (ratR.neg ratR.one) (y n))) (ratR.add (ratR.mul ratR.zero (v1 n)) (ratR.mul ratR.zero (v2 n)))) (ratR.neg (ratR.mul (ratR.mul ratR.zero (y n)) (ratR.mul ratR.zero (v2 n)))))) (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.one (x n)) (ratR.mul ratR.zero (y n))) (ratR.add (ratR.mul ratR.one (v1 n)) (ratR.mul ratR.zero (v2 n)))) (ratR.neg (ratR.mul (ratR.mul (ratR.neg ratR.zero) (y n)) (ratR.mul (ratR.neg ratR.one) (v2 n))))))))) =
          (ratR.neg (ratR.mul (x n) (ratR.add (ratR.mul (u1 n) (v2 n)) (ratR.mul (u2 n) (v1 n)))))
        (try unfold sub); lib_ring⟩⟩

/-! ## algebra of unit complex numbers -/

/-- quatM respects equality of reals -/
theorem quat_congr {a b c d a' b' c' d' : RS} (ea : REq a a') (eb : REq b b') (ec : REq c c') (ed : REq d d') :
    rmEq 2 (quatM a b c d) (quatM a' b' c' d') := fun i j hi hj => by
  rcases ExpPt.lt2 hi with h1 | h1 <;> rcases ExpPt.lt2 hj with h2 | h2 <;> subst h1 <;> subst h2
  · exact ⟨ea, eb⟩
  · exact ⟨ec, ed⟩
  · exact ⟨eN ec, ed⟩
  · exact ⟨ea, eN eb⟩

def nsq (z1 z2 : RS) (n : Nat) : Q := ratR.add (ratR.mul (z1 n) (z1 n)) (ratR.mul (z2 n) (z2 n))

theorem nsq_c {z1 z2 : RS} (h1 : RCauchy z1) (h2 : RCauchy z2) : RCauchy (nsq z1 z2) := cA (cM h1 h1) (cM h2 h2)

/-- a product of moduli: q ≈ |z|² |w|² with both unit gives q ≈ 1 -/
theorem unit_of {q : RS} {z1 z2 w1 w2 : RS} (h1 : RCauchy z1) (h2 : RCauchy z2) (uz : UnitP z1 z2) (uw : UnitP w1 w2)
    (hq : ∀ n, q n = ratR.mul (nsq z1 z2 n) (nsq w1 w2 n)) : REq q (fun _ => ratR.one) :=
  eqv_trans ratR ratPos ratOF (eqv_ev ⟨0, fun n _ => hq n⟩)
    (eqv_trans ratR ratPos ratOF (eM (nsq_c h1 h2) (cK ratR.one) uz uw)
      (eqv_ev ⟨0, fun n _ => by show ratR.mul ratR.one ratR.one = ratR.one; lib_ring⟩))

/-- **a square root of a unit complex number** -/
theorem cx_sqrt (P1 P2 : RS) (h1 : RCauchy P1) (h2 : RCauchy P2) (hu : UnitP P1 P2) :
    ∃ u1 u2 : RS, RCauchy u1 ∧ RCauchy u2 ∧ UnitP u1 u2 ∧
      REq (fun n => sub ratR (ratR.mul (u1 n) (u1 n)) (ratR.mul (u2 n) (u2 n))) P1 ∧
      REq (fun n => ratR.mul (LibCauchy.two ratR) (ratR.mul (u1 n) (u2 n))) P2 := by
  have hm : PosE ratR ratPos hf := ⟨nn_hf, fun h => absurd (congrArg Q.num h) (by decide)⟩
  have kK : ratPos.nn (sub ratR (sub ratR ratR.one hf) (ratR.mul hf (ratR.mul hf hf))) := sgnB_t _ rfl
  obtain ⟨N, hN⟩ := h1 _ p8
  cases hsg : sgnB (P1 N) with
  | true =>
    have q := sgnB_t _ hsg
    have hlow : ∃ N, ∀ n, N ≤ n → Le hf (ratR.add ratR.one (P1 n)) := ⟨N, fun n hn => by
      have a : ratPos.nn (sub ratR (ratR.mul hf (ratR.mul hf hf)) (sub ratR (P1 N) (P1 n))) := (hN N n (Nat.le_refl N) hn).1
      show ratPos.nn (sub ratR (ratR.add ratR.one (P1 n)) hf)
      rw [show sub ratR (ratR.add ratR.one (P1 n)) hf = ratR.add (ratR.add
          (sub ratR (ratR.mul hf (ratR.mul hf hf)) (sub ratR (P1 N) (P1 n))) (P1 N))
          (sub ratR (sub ratR ratR.one hf) (ratR.mul hf (ratR.mul hf hf))) by unfold sub; lib_ring]
      exact ratPos.nn_add _ _ (ratPos.nn_add _ _ a q) kK⟩
    obtain ⟨_, c', s', _, hc', hs', hu', _, hcc, hss, _, _, _⟩ := half_pt P1 P2 h1 h2 hu hm hlow
    exact ⟨c', s', hc', hs', hu', hcc, hss⟩
  | false =>
    have q := sgnB_f _ hsg
    have hn1 : RCauchy (fun n => ratR.neg (P1 n)) := cN h1
    have hn2 : RCauchy (fun n => ratR.neg (P2 n)) := cN h2
    have hun : UnitP (fun n => ratR.neg (P1 n)) (fun n => ratR.neg (P2 n)) :=
      eqv_trans ratR ratPos ratOF (eqv_ev ⟨0, fun n _ => by
        show ratR.add (ratR.mul (ratR.neg (P1 n)) (ratR.neg (P1 n))) (ratR.mul (ratR.neg (P2 n)) (ratR.neg (P2 n))) =
          ratR.add (ratR.mul (P1 n) (P1 n)) (ratR.mul (P2 n) (P2 n))
        lib_ring⟩) hu
    have hlow : ∃ N, ∀ n, N ≤ n → Le hf (ratR.add ratR.one (ratR.neg (P1 n))) := ⟨N, fun n hn => by
      have a : ratPos.nn (sub ratR (ratR.mul hf (ratR.mul hf hf)) (sub ratR (P1 n) (P1 N))) := (hN N n (Nat.le_refl N) hn).2
      show ratPos.nn (sub ratR (ratR.add ratR.one (ratR.neg (P1 n))) hf)
      rw [show sub ratR (ratR.add ratR.one (ratR.neg (P1 n))) hf = ratR.add (ratR.add
          (sub ratR (ratR.mul hf (ratR.mul hf hf)) (sub ratR (P1 n) (P1 N))) (ratR.neg (P1 N)))
          (sub ratR (sub ratR ratR.one hf) (ratR.mul hf (ratR.mul hf hf))) by unfold sub; lib_ring]
      exact ratPos.nn_add _ _ (ratPos.nn_add _ _ a q) kK⟩
    obtain ⟨_, c', s', _, hc', hs', hu', _, hcc, hss, _, _, _⟩ := half_pt _ _ hn1 hn2 hun hm hlow
    refine ⟨fun n => ratR.neg (s' n), c', cN hs', hc', ?_, ?_, ?_⟩
    · exact eqv_trans ratR ratPos ratOF (eqv_ev ⟨0, fun n _ => by
        show ratR.add (ratR.mul (ratR.neg (s' n)) (ratR.neg (s' n))) (ratR.mul (c' n) (c' n)) =
          ratR.add (ratR.mul (c' n) (c' n)) (ratR.mul (s' n) (s' n))
        lib_ring⟩) hu'
    · exact eqv_trans ratR ratPos ratOF (eqv_ev ⟨0, fun n _ => by
        show sub ratR (ratR.mul (ratR.neg (s' n)) (ratR.neg (s' n))) (ratR.mul (c' n) (c' n)) =
          ratR.neg (sub ratR (ratR.mul (c' n) (c' n)) (ratR.mul (s' n) (s' n)))
        unfold sub; lib_ring⟩) (eqv_trans ratR ratPos ratOF (eN hcc) (eqv_ev ⟨0, fun n _ => by
          show ratR.neg (ratR.neg (P1 n)) = P1 n; lib_ring⟩))
    · exact eqv_trans ratR ratPos ratOF (eqv_ev ⟨0, fun n _ => by
        show ratR.mul (LibCauchy.two ratR) (ratR.mul (ratR.neg (s' n)) (c' n)) =
          ratR.neg (ratR.mul (LibCauchy.two ratR) (ratR.mul (c' n) (s' n)))
        lib_ring⟩) (eqv_trans ratR ratPos ratOF (eN hss) (eqv_ev ⟨0, fun n _ => by
          show ratR.neg (ratR.neg (P2 n)) = P2 n; lib_ring⟩))

/-! ## the factorization -/

theorem mem3 {l1 l2 l3 : List (RS × LM)} {rX : RS × LM} (h : rX ∈ l1 ++ (l2 ++ l3)) : rX ∈ l1 ∨ rX ∈ l2 ∨ rX ∈ l3 :=
  (mem_app h).elim Or.inl (fun h' => Or.inr (mem_app h'))

/-- **T45C-b5d: a unit quaternion with |z|², |w|² ≥ m² is a product of exponentials of e1 and e2** -/
theorem fac_big (a b c d : RS) (ha : RCauchy a) (hb : RCauchy b) (hc : RCauchy c) (hd : RCauchy d)
    (h4 : REq (fun n => ratR.add (ratR.add (ratR.mul (a n) (a n)) (ratR.mul (b n) (b n)))
      (ratR.add (ratR.mul (c n) (c n)) (ratR.mul (d n) (d n)))) (fun _ => ratR.one))
    {m : Q} (hm : PosE ratR ratPos m)
    (hz : ∃ N, ∀ n, N ≤ n → Le (ratR.mul m m) (ratR.add (ratR.mul (a n) (a n)) (ratR.mul (b n) (b n))))
    (hw : ∃ N, ∀ n, N ≤ n → Le (ratR.mul m m) (ratR.add (ratR.mul (c n) (c n)) (ratR.mul (d n) (d n)))) :
    ∃ l : List (RS × LM), FacC l ∧ (∀ rX, rX ∈ l → RCauchy rX.1 ∧ (rX.2 = e1 ∨ rX.2 = e2)) ∧
      rmEq 2 (rmProdExp 2 l) (quatM a b c d) := by
  obtain ⟨x, z1, z2, hx, hz1, hz2, uz, ex1, ex2, _⟩ := cx_normalize a b ha hb hm hz
  obtain ⟨y, w1, w2, hy, hw1, hw2, uw, ey1, ey2, _⟩ := cx_normalize c d hc hd hm hw
  -- P = z w
  have hP1 : RCauchy (fun n => sub ratR (ratR.mul (z1 n) (w1 n)) (ratR.mul (z2 n) (w2 n))) := cS' (cM hz1 hw1) (cM hz2 hw2)
  have hP2 : RCauchy (fun n => ratR.add (ratR.mul (z1 n) (w2 n)) (ratR.mul (z2 n) (w1 n))) := cA (cM hz1 hw2) (cM hz2 hw1)
  have uP : UnitP (fun n => sub ratR (ratR.mul (z1 n) (w1 n)) (ratR.mul (z2 n) (w2 n)))
      (fun n => ratR.add (ratR.mul (z1 n) (w2 n)) (ratR.mul (z2 n) (w1 n))) :=
    unit_of hz1 hz2 uz uw (fun n => by (try dsimp only); unfold nsq; (try unfold sub); lib_ring)
  obtain ⟨u1, u2, hu1, hu2, uu, D1, D2⟩ := cx_sqrt _ _ hP1 hP2 uP
  -- v = ū z
  have hv1 : RCauchy (fun n => ratR.add (ratR.mul (u1 n) (z1 n)) (ratR.mul (u2 n) (z2 n))) := cA (cM hu1 hz1) (cM hu2 hz2)
  have hv2 : RCauchy (fun n => sub ratR (ratR.mul (u1 n) (z2 n)) (ratR.mul (u2 n) (z1 n))) := cS' (cM hu1 hz2) (cM hu2 hz1)
  have uv : UnitP (fun n => ratR.add (ratR.mul (u1 n) (z1 n)) (ratR.mul (u2 n) (z2 n)))
      (fun n => sub ratR (ratR.mul (u1 n) (z2 n)) (ratR.mul (u2 n) (z1 n))) :=
    unit_of hu1 hu2 uu uz (fun n => by (try dsimp only); unfold nsq; (try unfold sub); lib_ring)
  -- x² + y² = 1
  have sq : ∀ {s t : RS}, RCauchy s → RCauchy t → REq s t →
      REq (fun n => sub ratR (ratR.mul (s n) (s n)) (ratR.mul (t n) (t n))) z0 := fun hs ht e => zsub (eM hs ht e e)
  have uxy : UnitP x y := by
    apply of_zsub
    refine eqv_trans ratR ratPos ratOF (eqv_ev ⟨0, fun n _ => ?_⟩)
      (zadd (zadd (zadd (zadd (zadd (zadd
        (sq (cM hx hz1) ha ex1) (sq (cM hx hz2) hb ex2)) (sq (cM hy hw1) hc ey1)) (sq (cM hy hw2) hd ey2))
        (zneg (zmul (cM hx hx) (zsub uz)))) (zneg (zmul (cM hy hy) (zsub uw)))) (zsub h4))
    (try dsimp only); unfold sub; lib_ring
  -- the three factors
  obtain ⟨lu, fu, au, qu⟩ := rep_unit e1 ent1 dl1 hd1 u1 u2 hu1 hu2 uu
  obtain ⟨lR, fR, aR, qR⟩ := rep_unit e2 ent2 dl2 hd2 x y hx hy uxy
  obtain ⟨lv, fv, av, qv⟩ := rep_unit e1 ent1 dl1 hd1 _ _ hv1 hv2 uv
  refine ⟨lu ++ (lR ++ lv), fac_app fu (fac_app fR fv), fun rX hm => ?_, ?_⟩
  · rcases mem3 hm with h | h | h
    · exact ⟨(au rX h).1, Or.inl (au rX h).2⟩
    · exact ⟨(aR rX h).1, Or.inr (aR rX h).2⟩
    · exact ⟨(av rX h).1, Or.inl (av rX h).2⟩
  have step2 := rmEq_trans (prod_app lv fv lR fR) (rmMul_congr (prod_cauchy lR fR) (pt_cauchy e1 hv1 hv2) qR qv)
  refine rmEq_trans (prod_app (lR ++ lv) (fac_app fR fv) lu fu) (rmEq_trans
    (rmMul_congr (prod_cauchy lu fu) (rmMul_cauchy (pt_cauchy e2 hx hy) (pt_cauchy e1 hv1 hv2)) qu step2)
    (rmEq_trans (prod3 _ _ _ _ _ _) (quat_congr ?_ ?_ ?_ ?_)))
  · exact of_zsub (eqv_trans ratR ratPos ratOF (eqv_ev ⟨0, fun n _ => by (try dsimp only); (try unfold nsq); (try unfold sub); lib_ring⟩)
      (zadd (zmul (cM hx hz1) (zsub uu)) (zsub ex1)))
  · exact of_zsub (eqv_trans ratR ratPos ratOF (eqv_ev ⟨0, fun n _ => by (try dsimp only); (try unfold nsq); (try unfold sub); lib_ring⟩)
      (zadd (zmul (cM hx hz2) (zsub uu)) (zsub ex2)))
  · exact of_zsub (eqv_trans ratR ratPos ratOF (eqv_ev ⟨0, fun n _ => by
        (try dsimp only); (try unfold sub); (try unfold LibCauchy.two); lib_ring⟩)
      (zadd (zadd (zadd (zmul (cM hy hz1) (zsub D1)) (zmul (cM hy hz2) (zsub D2))) (zmul (cM hy hw1) (zsub uz)))
        (zsub ey1)))
  · exact of_zsub (eqv_trans ratR ratPos ratOF (eqv_ev ⟨0, fun n _ => by
        (try dsimp only); (try unfold sub); (try unfold LibCauchy.two); lib_ring⟩)
      (zadd (zadd (zadd (zmul (cM hy hz1) (zsub D2)) (zneg (zmul (cM hy hz2) (zsub D1)))) (zmul (cM hy hw2) (zsub uz)))
        (zsub ey2)))

end Open.YangMillsC.SU2Fac

#print axioms Open.YangMillsC.SU2Fac.ent1
#print axioms Open.YangMillsC.SU2Fac.ent2
#print axioms Open.YangMillsC.SU2Fac.dl1
#print axioms Open.YangMillsC.SU2Fac.dl2
#print axioms Open.YangMillsC.SU2Fac.hd1
#print axioms Open.YangMillsC.SU2Fac.hd2
#print axioms Open.YangMillsC.SU2Fac.prod3
#print axioms Open.YangMillsC.SU2Fac.quat_congr
#print axioms Open.YangMillsC.SU2Fac.nsq_c
#print axioms Open.YangMillsC.SU2Fac.unit_of
#print axioms Open.YangMillsC.SU2Fac.cx_sqrt
#print axioms Open.YangMillsC.SU2Fac.mem3
#print axioms Open.YangMillsC.SU2Fac.fac_big

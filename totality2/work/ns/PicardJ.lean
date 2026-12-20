/-
  ns/PicardJ.lean — T37 goal G795cnB-S6d3 (choosing the Picard depth): for eps > 0 some J has 2^J eps >= 2 B
  (hodge/KPick.k_pick2, the Archimedean property of the rationals), so the run of ns/PicardRun needs no depth
  hypothesis:
      X_0 + T eps <= B, 192 B <= nu, nu > 0, eps > 0   ==>   some J has X_t <= X_0 + t eps for every t <= T.
  With B = X_0 + T eps the first hypothesis holds trivially (run_small).
    tw_pw      2^J of ns/HalveSeq equals 2^J of hodge/Bisect
    j_pick     some J has 2^J eps - 2 B >= 0
    run_all    the run bound with the depth chosen
    run_small  the same with B = X_0 + T eps
  Lean 4 core plus ns/PicardRun, hodge/KPick. Proofs by hand.
-/
import ns.PicardRun
import hodge.KPick

namespace PicardJ
open Open.RQ LibRat LibRing GalerkinQ FlatV BdLip CxBd VAbs WienerImp PicardBall PicardNext PicardIter PicardSize PicardRun

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **The two powers of two agree.** -/
theorem tw_pw : ∀ j, HalveSeq.tw j = Bisect.pw j
  | 0 => rfl
  | j + 1 => by
    show A (HalveSeq.tw j) (HalveSeq.tw j) = M (A ratR.one ratR.one) (Bisect.pw j)
    rw [tw_pw j]
    generalize Bisect.pw j = w
    lib_ring

/-- **Some J has 2^J eps >= 2 B.** -/
theorem j_pick (eps B : Q) (he : ratPos.nn eps) (hz : eps ≠ zeroQ) :
    ∃ J, ratPos.nn (A (M (HalveSeq.tw J) eps) (N (A B B))) := by
  obtain ⟨k, h⟩ := KPick.k_pick2 eps (A B B) he hz
  refine ⟨k, ?_⟩
  have e : A (M (HalveSeq.tw k) eps) (N (A B B)) = A (M eps (Bisect.pw k)) (N (A B B)) := by
    rw [tw_pw k]
    generalize Bisect.pw k = w
    lib_ring
  rw [e]
  exact h

/-- **The run bound with the Picard depth chosen.** -/
theorem run_all (R : Nat) (h nu eps B : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (hz : nu ≠ zeroQ)
    (he : ratPos.nn eps) (hez : eps ≠ zeroQ) (T : Nat) (a0 : K3 → V)
    (hB : ratPos.nn (A B (N (A (wX R a0) (M (castN ratR T) eps)))))
    (hBnu : ratPos.nn (A nu (N (M c48 (A (A B B) (A B B)))))) :
    ∃ J, ∀ t, t ≤ T → ratPos.nn (A (A (wX R a0) (M (castN ratR t) eps)) (N (wX R (aRun R h nu J a0 t)))) := by
  obtain ⟨J, hJ⟩ := j_pick eps B he hez
  exact ⟨J, run_ok R h nu eps B hh hnu hz he J T a0 hB hBnu hJ⟩

/-- **The run bound with B = X_0 + T eps.** -/
theorem run_small (R : Nat) (h nu eps : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (hz : nu ≠ zeroQ)
    (he : ratPos.nn eps) (hez : eps ≠ zeroQ) (T : Nat) (a0 : K3 → V)
    (hBnu : ratPos.nn (A nu (N (M c48 (A (A (A (wX R a0) (M (castN ratR T) eps)) (A (wX R a0) (M (castN ratR T) eps)))
      (A (A (wX R a0) (M (castN ratR T) eps)) (A (wX R a0) (M (castN ratR T) eps)))))))) :
    ∃ J, ∀ t, t ≤ T → ratPos.nn (A (A (wX R a0) (M (castN ratR t) eps)) (N (wX R (aRun R h nu J a0 t)))) := by
  have hB : ratPos.nn (A (A (wX R a0) (M (castN ratR T) eps)) (N (A (wX R a0) (M (castN ratR T) eps)))) :=
    ShiftSum.nn_eq _ ratR.zero (by
      generalize A (wX R a0) (M (castN ratR T) eps) = Bv
      lib_ring) ratPos.nn_zero
  exact run_all R h nu eps (A (wX R a0) (M (castN ratR T) eps)) hh hnu hz he hez T a0 hB hBnu

end PicardJ

#print axioms PicardJ.tw_pw
#print axioms PicardJ.j_pick
#print axioms PicardJ.run_all
#print axioms PicardJ.run_small

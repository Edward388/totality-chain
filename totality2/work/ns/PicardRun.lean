/-
  ns/PicardRun.lean — T37 goal G795cnB-S6d2 (the run assembled from Picard iterates): fix J and let
      a_0 = a0,   a_{t+1} = b_J(a_t)        (the J-th Picard iterate of hodge/ns PicardNext from the state a_t).
  If X_0 + T eps <= B, 192 B <= nu (as nu - 48 (4 B) >= 0), 2 B <= 2^J eps and nu > 0, then every state of the run
  up to time T satisfies
      X_t <= X_0 + t eps.
  Each step uses ns/PicardSize.resid_le (the residual r_t has 2^J |r_t| <= 2 X_t), so |r_t| <= eps, and
  ns/WienerImpRes.res_step (X_{t+1} <= X_t + |r_t|).
    tw_ge, tw_ne   2^J >= 1 and 2^J /= 0
    cmul_le        t eps <= (t + k) eps
    aRun           the run
    run_step       X_{t+1} <= X_t + eps while X_t <= B
    run_ok         the statement
  Lean 4 core plus ns/PicardSize and hodge/NegKernel (le_ex). Proofs by hand.
-/
import ns.PicardSize
import hodge.NegKernel

namespace PicardRun
open Open.RQ LibRat LibRing GalerkinQ FlatV BdLip CxBd VAbs WienerImp PicardBall PicardNext PicardIter PicardSize

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **2^j >= 1.** -/
theorem tw_ge : ∀ j, ratPos.nn (A (HalveSeq.tw j) (N ratR.one))
  | 0 => ShiftSum.nn_eq _ ratR.zero (by
      show A ratR.one (N ratR.one) = ratR.zero
      lib_ring) ratPos.nn_zero
  | j + 1 => ShiftSum.nn_eq _ (A (A (HalveSeq.tw j) (N ratR.one)) (HalveSeq.tw j)) (by
      show A (A (HalveSeq.tw j) (HalveSeq.tw j)) (N ratR.one) = _
      generalize HalveSeq.tw j = w
      lib_ring) (ratPos.nn_add _ _ (tw_ge j) (HalveSeq.tw_nn j))

/-- **2^j /= 0.** -/
theorem tw_ne (j : Nat) : HalveSeq.tw j ≠ zeroQ := by
  have e : HalveSeq.tw j = A ratR.one (A (HalveSeq.tw j) (N ratR.one)) := by
    generalize HalveSeq.tw j = w
    lib_ring
  intro hz
  apply one_add_ne _ (tw_ge j)
  rw [← e]
  exact hz

/-- **t eps <= (t + k) eps.** -/
theorem cmul_le (eps : Q) (he : ratPos.nn eps) (t : Nat) :
    ∀ k, ratPos.nn (A (M (castN ratR (t + k)) eps) (N (M (castN ratR t) eps)))
  | 0 => ShiftSum.nn_eq _ ratR.zero (by
      show A (M (castN ratR t) eps) (N (M (castN ratR t) eps)) = ratR.zero
      generalize castN ratR t = c
      lib_ring) ratPos.nn_zero
  | k + 1 => ShiftSum.nn_eq _ (A (A (M (castN ratR (t + k)) eps) (N (M (castN ratR t) eps))) eps) (by
      show A (M (A ratR.one (castN ratR (t + k))) eps) (N (M (castN ratR t) eps)) = _
      generalize castN ratR (t + k) = c
      generalize castN ratR t = d
      lib_ring) (ratPos.nn_add _ _ (cmul_le eps he t k) he)

/-- The run: a_0 = a0, a_{t+1} = the J-th Picard iterate from a_t. -/
def aRun (R : Nat) (h nu : Q) (J : Nat) (a0 : K3 → V) : Nat → K3 → V
  | 0 => a0
  | t + 1 => picIt R h nu (aRun R h nu J a0 t) J

/-- **One step: X' <= X + eps while X <= B.** -/
theorem run_step (R : Nat) (h nu eps B : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (hz : nu ≠ zeroQ)
    (J : Nat) (a : K3 → V)
    (hXB : ratPos.nn (A B (N (wX R a))))
    (hBnu : ratPos.nn (A nu (N (M c48 (A (A B B) (A B B))))))
    (hJ : ratPos.nn (A (M (HalveSeq.tw J) eps) (N (A B B)))) :
    ratPos.nn (A (A (wX R a) eps) (N (wX R (picIt R h nu a J)))) := by
  have hC : ratPos.nn c48 := c48_nn'
  have hX : ratPos.nn (A nu (N (M c48 (A (A (wX R a) (wX R a)) (A (wX R a) (wX R a)))))) :=
    ShiftSum.nn_eq _ (A (A nu (N (M c48 (A (A B B) (A B B))))) (M c48 (A (A (A B (N (wX R a))) (A B (N (wX R a))))
        (A (A B (N (wX R a))) (A B (N (wX R a))))))) (by
      generalize wX R a = X
      generalize c48 = C
      lib_ring)
      (ratPos.nn_add _ _ hBnu (ratPos.nn_mul _ _ hC
        (ratPos.nn_add _ _ (ratPos.nn_add _ _ hXB hXB) (ratPos.nn_add _ _ hXB hXB))))
  have rl := resid_le R h nu hh hnu a hz hX J
  have rs := resid R h nu hh hnu a hX J
  have hr : ratPos.nn (A eps (N (WienerRun.wn R (fun k => vsc (A ratR.one (M (M h nu) (k2 k))) (eD R h nu a J k))))) := by
    apply nn_cancel (HalveSeq.tw J) _ (HalveSeq.tw_nn J) (tw_ne J)
    exact ShiftSum.nn_eq _ (A (A (A (M (HalveSeq.tw J) eps) (N (A B B))) (A (A B (N (wX R a))) (A B (N (wX R a)))))
        (A (A (wX R a) (wX R a)) (N (M (HalveSeq.tw J) (WienerRun.wn R (fun k => vsc (A ratR.one (M (M h nu) (k2 k))) (eD R h nu a J k))))))) (by
        generalize WienerRun.wn R (fun k => vsc (A ratR.one (M (M h nu) (k2 k))) (eD R h nu a J k)) = W
        generalize wX R a = X
        generalize HalveSeq.tw J = T
        lib_ring)
      (ratPos.nn_add _ _ (ratPos.nn_add _ _ hJ (ratPos.nn_add _ _ hXB hXB)) rl)
  have st := WienerImpRes.res_step R h nu hh hnu a (fun k => vsc (A ratR.one (M (M h nu) (k2 k))) (eD R h nu a J k))
    (picIt R h nu a J) (it_supp R h nu a J) rs.1 (small_it R h nu hh hnu a hX J)
  exact ShiftSum.nn_eq _ (A (A (A (wX R a) (WienerRun.wn R (fun k => vsc (A ratR.one (M (M h nu) (k2 k))) (eD R h nu a J k))))
        (N (wX R (picIt R h nu a J))))
      (A eps (N (WienerRun.wn R (fun k => vsc (A ratR.one (M (M h nu) (k2 k))) (eD R h nu a J k)))))) (by
      generalize WienerRun.wn R (fun k => vsc (A ratR.one (M (M h nu) (k2 k))) (eD R h nu a J k)) = W
      generalize wX R (picIt R h nu a J) = X1
      generalize wX R a = X
      lib_ring)
    (ratPos.nn_add _ _ st hr)

/-- **X_t <= X_0 + t eps for every t <= T.** -/
theorem run_ok (R : Nat) (h nu eps B : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (hz : nu ≠ zeroQ)
    (he : ratPos.nn eps) (J T : Nat) (a0 : K3 → V)
    (hB : ratPos.nn (A B (N (A (wX R a0) (M (castN ratR T) eps)))))
    (hBnu : ratPos.nn (A nu (N (M c48 (A (A B B) (A B B))))))
    (hJ : ratPos.nn (A (M (HalveSeq.tw J) eps) (N (A B B)))) :
    ∀ t, t ≤ T → ratPos.nn (A (A (wX R a0) (M (castN ratR t) eps)) (N (wX R (aRun R h nu J a0 t))))
  | 0, _ => ShiftSum.nn_eq _ ratR.zero (by
      show A (A (wX R a0) (M ratR.zero eps)) (N (wX R a0)) = ratR.zero
      generalize wX R a0 = X
      lib_ring) ratPos.nn_zero
  | t + 1, ht => by
    have ht' : t ≤ T := Nat.le_of_succ_le ht
    have ih := run_ok R h nu eps B hh hnu hz he J T a0 hB hBnu hJ t ht'
    have ⟨j, hj⟩ := NegKernel.le_ex ht'
    have c := cmul_le eps he t j
    rw [← hj] at c
    have hXB : ratPos.nn (A B (N (wX R (aRun R h nu J a0 t)))) :=
      ShiftSum.nn_eq _ (A (A (A B (N (A (wX R a0) (M (castN ratR T) eps))))
          (A (M (castN ratR T) eps) (N (M (castN ratR t) eps))))
          (A (A (wX R a0) (M (castN ratR t) eps)) (N (wX R (aRun R h nu J a0 t))))) (by
        generalize wX R (aRun R h nu J a0 t) = Xt
        generalize wX R a0 = X0
        generalize castN ratR T = cT
        generalize castN ratR t = ct
        lib_ring)
        (ratPos.nn_add _ _ (ratPos.nn_add _ _ hB c) ih)
    have st := run_step R h nu eps B hh hnu hz J (aRun R h nu J a0 t) hXB hBnu hJ
    exact ShiftSum.nn_eq _ (A (A (A (wX R a0) (M (castN ratR t) eps)) (N (wX R (aRun R h nu J a0 t))))
        (A (A (wX R (aRun R h nu J a0 t)) eps) (N (wX R (picIt R h nu (aRun R h nu J a0 t) J))))) (by
      show A (A (wX R a0) (M (A ratR.one (castN ratR t)) eps)) (N (wX R (picIt R h nu (aRun R h nu J a0 t) J))) = _
      generalize wX R (picIt R h nu (aRun R h nu J a0 t) J) = X1
      generalize wX R (aRun R h nu J a0 t) = Xt
      generalize wX R a0 = X0
      generalize castN ratR t = ct
      lib_ring)
      (ratPos.nn_add _ _ ih st)

end PicardRun

#print axioms PicardRun.tw_ge
#print axioms PicardRun.tw_ne
#print axioms PicardRun.cmul_le
#print axioms PicardRun.run_step
#print axioms PicardRun.run_ok

/-
  ns/MidRunY.lean — T37 goal G795cnR3-S3d-11 (the s-weighted size along the midpoint run of small data, uniform in the
  box): the s-weighted form of ns/MidRunW, with s(k) = |k1| + |k2| + |k3|. With the weights w_k = min(t_k, 1),
      (nu/2) h S_s(a) <= 288 B ZY(a)   when X_a <= B                                        (s0_bound)
  so one step of small data grows ZY = Y + h (nu/2) T by at most h^2 once 2^J (nu/2) h^2 >= 288 B BY (grow_y), and
  along the run a_{t+1} = midIt a_t (J + 1) of ns/MidRun
      ZY(a_t) <= ZY(a_0) + t h^2   for t <= T                                               (run_y)
  for data small for B = Z_0 + T h^2 (48 * 4 B <= nu/2 and 2 * 288 * 2 B <= nu/2), with one J for both bounds
  (run_small_y). Y = sum s |a_k| bounds the Wiener norm of the gradient, uniformly in the box R.
    tq, wmin, w0, w1, wt, wc   the weights
    ZY_nn, s0_bound, grow_y, run_y, run_small_y
  Lean 4 core plus ns/MidOneY, ns/MidRun, ns/BoxClamp, ns/GridMap. Proofs by hand.
-/
import ns.MidOneY
import ns.MidRun
import ns.BoxClamp
import ns.GridMap

namespace MidRunY
open Open.RQ LibRat LibRing GalerkinQ FlatV BdLip CxBd VAbs WienerImp WienerImpStep PicardBall MidNext MidBall MidIter MidRun QBle

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-! ## The weights -/

def tq (h nu : Q) (k : K3) : Q := M (M h nu) (M GalerkinCN.halfQ (k2 k))

/-- w_k = min(t_k, 1). -/
def wmin (h nu : Q) (k : K3) : Q := cond (bleQ (tq h nu k) ratR.one) (tq h nu k) ratR.one

theorem tq_nn (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (k : K3) : ratPos.nn (tq h nu k) :=
  ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hh hnu) (ratPos.nn_mul _ _ hf_nn (GridCoer.k2_nn k))

theorem w0 (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (k : K3) : ratPos.nn (wmin h nu k) := by
  unfold wmin
  cases hb : bleQ (tq h nu k) ratR.one with
  | true => exact tq_nn h nu hh hnu k
  | false => exact ex_one_nn

theorem w1 (h nu : Q) (k : K3) : ratPos.nn (A ratR.one (N (wmin h nu k))) := by
  unfold wmin
  cases hb : bleQ (tq h nu k) ratR.one with
  | true => exact BoxClamp.le_of_ble _ _ hb
  | false =>
    exact ShiftSum.nn_eq _ ratR.zero (by show A ratR.one (N ratR.one) = ratR.zero; lib_ring) ratPos.nn_zero

theorem wt (h nu : Q) (k : K3) :
    ratPos.nn (A (M (M h nu) (M GalerkinCN.halfQ (k2 k))) (N (wmin h nu k))) := by
  show ratPos.nn (A (tq h nu k) (N (wmin h nu k)))
  unfold wmin
  cases hb : bleQ (tq h nu k) ratR.one with
  | true =>
    exact ShiftSum.nn_eq _ ratR.zero (by
      show A (tq h nu k) (N (tq h nu k)) = ratR.zero
      generalize tq h nu k = t
      lib_ring) ratPos.nn_zero
  | false => exact BoxClamp.ge_of_nble _ _ hb

theorem wc (h nu : Q) (k : K3) :
    ratPos.nn (A (M (wmin h nu k) (cM h nu k)) (N (M (M h nu) (M GalerkinCN.halfQ (k2 k))))) := by
  show ratPos.nn (A (M (wmin h nu k) (A ratR.one (tq h nu k))) (N (tq h nu k)))
  unfold wmin
  cases hb : bleQ (tq h nu k) ratR.one with
  | true =>
    exact ShiftSum.nn_eq _ (M (tq h nu k) (tq h nu k)) (by
      show A (M (tq h nu k) (A ratR.one (tq h nu k))) (N (tq h nu k)) = M (tq h nu k) (tq h nu k)
      generalize tq h nu k = t
      lib_ring) (ratPos.nn_sq _)
  | false =>
    exact ShiftSum.nn_eq _ ratR.one (by
      show A (M ratR.one (A ratR.one (tq h nu k))) (N (tq h nu k)) = ratR.one
      generalize tq h nu k = t
      lib_ring) ex_one_nn

/-- ZY is nonnegative. -/
theorem ZY_nn (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (u : K3 → V) : ratPos.nn (MidOneY.ZY R h nu u) :=
  ratPos.nn_add _ _ (MidKeepY.wY_nn R u) (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hh (ratPos.nn_mul _ _ hnu hf_nn)) (MidKeepY.wT_nn R u))

/-! ## One step -/

set_option maxHeartbeats 0 in
/-- **The start of a step: (nu/2) h S_w(a) <= 192 K ZW(a) when X_a <= K.** -/
theorem s0_bound (R : Nat) (h nu K : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (a : K3 → V)
    (ha : ∀ q, inBox R q = false → a q = vz) (hK : ratPos.nn K) (hX : ratPos.nn (A K (N (wX R a)))) :
    ratPos.nn (A (M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M K (MidOneY.ZY R h nu a))) (N (M (M nu GalerkinCN.halfQ) (M h (lsumK (fun k => M (SW1.sw k) (vabs (nonlin R (GalerkinCN.mid a a) k))) (box R)))))) := by
  have e : wX R (GalerkinCN.mid a a) = wX R a := MidSBd.wX_mid R a
  have sb := MidStepY.s_bound R K hK a a ha ha (by rw [e]; exact hX)
  have wm := MidKeepY.tT_mid R a a
  have hn2 : ratPos.nn (M nu GalerkinCN.halfQ) := ratPos.nn_mul _ _ hnu hf_nn
  have hsum : ratPos.nn (A (A (M (M h (M nu GalerkinCN.halfQ)) (A (M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M K (MidKeepY.wT R (GalerkinCN.mid a a)))) (N (lsumK (fun k => M (SW1.sw k) (vabs (nonlin R (GalerkinCN.mid a a) k))) (box R))))) (M (M (M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) K) (M h (M nu GalerkinCN.halfQ))) (A (M GalerkinCN.halfQ (A (MidKeepY.wT R a) (MidKeepY.wT R a))) (N (MidKeepY.wT R (GalerkinCN.mid a a)))))) (M (M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) K) (lsumK (fun q => M (SW1.sw q) (vabs (a q))) (box R)))) :=
    ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hh hn2) sb)
      (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ MidStepY.kc_nn hK) (ratPos.nn_mul _ _ hh hn2)) wm))
      (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ MidStepY.kc_nn hK) (MidKeepY.wY_nn R a))
  show ratPos.nn (A (M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M K (A (lsumK (fun q => M (SW1.sw q) (vabs (a q))) (box R)) (M (M h (M nu GalerkinCN.halfQ)) (MidKeepY.wT R a))))) (N (M (M nu GalerkinCN.halfQ) (M h (lsumK (fun k => M (SW1.sw k) (vabs (nonlin R (GalerkinCN.mid a a) k))) (box R))))))
  have k : (A (M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M K (A (lsumK (fun q => M (SW1.sw q) (vabs (a q))) (box R)) (M (M h (M nu GalerkinCN.halfQ)) (MidKeepY.wT R a))))) (N (M (M nu GalerkinCN.halfQ) (M h (lsumK (fun k => M (SW1.sw k) (vabs (nonlin R (GalerkinCN.mid a a) k))) (box R)))))) = A (A (A (M (M h (M nu GalerkinCN.halfQ)) (A (M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M K (MidKeepY.wT R (GalerkinCN.mid a a)))) (N (lsumK (fun k => M (SW1.sw k) (vabs (nonlin R (GalerkinCN.mid a a) k))) (box R))))) (M (M (M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) K) (M h (M nu GalerkinCN.halfQ))) (A (M GalerkinCN.halfQ (A (MidKeepY.wT R a) (MidKeepY.wT R a))) (N (MidKeepY.wT R (GalerkinCN.mid a a)))))) (M (M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) K) (lsumK (fun q => M (SW1.sw q) (vabs (a q))) (box R)))) (N (M (M (M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) K) (M h (M nu GalerkinCN.halfQ))) (M (MidKeepY.wT R a) (A (A GalerkinCN.halfQ GalerkinCN.halfQ) (N ratR.one))))) := by
    generalize (lsumK (fun k => M (SW1.sw k) (vabs (nonlin R (GalerkinCN.mid a a) k))) (box R)) = S
    generalize (MidKeepY.wT R (GalerkinCN.mid a a)) = Wm
    generalize (MidKeepY.wT R a) = Wa
    generalize (lsumK (fun q => M (SW1.sw q) (vabs (a q))) (box R)) = Da
    generalize GalerkinCN.halfQ = f
    generalize (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) = c
    lib_ring
  rw [k, MidChain.half_two]
  exact ShiftSum.nn_eq _ (A (A (M (M h (M nu GalerkinCN.halfQ)) (A (M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M K (MidKeepY.wT R (GalerkinCN.mid a a)))) (N (lsumK (fun k => M (SW1.sw k) (vabs (nonlin R (GalerkinCN.mid a a) k))) (box R))))) (M (M (M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) K) (M h (M nu GalerkinCN.halfQ))) (A (M GalerkinCN.halfQ (A (MidKeepY.wT R a) (MidKeepY.wT R a))) (N (MidKeepY.wT R (GalerkinCN.mid a a)))))) (M (M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) K) (lsumK (fun q => M (SW1.sw q) (vabs (a q))) (box R)))) (by
    generalize (lsumK (fun k => M (SW1.sw k) (vabs (nonlin R (GalerkinCN.mid a a) k))) (box R)) = S
    generalize (MidKeepY.wT R (GalerkinCN.mid a a)) = Wm
    generalize (MidKeepY.wT R a) = Wa
    generalize (lsumK (fun q => M (SW1.sw q) (vabs (a q))) (box R)) = Da
    generalize GalerkinCN.halfQ = f
    generalize (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) = c
    lib_ring) hsum

set_option maxHeartbeats 0 in
/-- **One step of small data grows ZW by at most h^2.** -/
theorem grow_y (R : Nat) (h nu B BW : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (hz : (M nu GalerkinCN.halfQ) ≠ zeroQ)
    (J : Nat) (a : K3 → V) (ha : ∀ q, inBox R q = false → a q = vz)
    (hZB : ratPos.nn (A B (N (Zm R h nu a))))
    (hBnu : ratPos.nn (A (M nu GalerkinCN.halfQ) (N (M c48 (A (A B B) (A B B))))))
    (hBW : ratPos.nn (A (M nu GalerkinCN.halfQ) (N (M (A (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one)))))) (A B B)))))
    (hZW : ratPos.nn (A BW (N (MidOneY.ZY R h nu a))))
    (hJ : ratPos.nn (A (M (HalveSeq.tw J) (M (M nu GalerkinCN.halfQ) (M h h))) (N (M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M B BW))))) :
    ratPos.nn (A (A (MidOneY.ZY R h nu a) (M h h)) (N (MidOneY.ZY R h nu (midIt R h nu a (J + 1))))) := by
  have hC : ratPos.nn c48 := c48_nn'
  have hZ := Zm_nn R h nu hh hnu a
  have hn2 : ratPos.nn (M nu GalerkinCN.halfQ) := ratPos.nn_mul _ _ hnu hf_nn
  have hBn : ratPos.nn B := ShiftSum.nn_eq _ (A (A B (N (Zm R h nu a))) (Zm R h nu a)) (by
      generalize (Zm R h nu a) = Z
      lib_ring) (ratPos.nn_add _ _ hZB hZ)
  have hsmall : ratPos.nn (A (M nu GalerkinCN.halfQ) (N (M c48
      (A (A (Zm R h nu a) (Zm R h nu a)) (A (Zm R h nu a) (Zm R h nu a)))))) :=
    ShiftSum.nn_eq _ (A (A (M nu GalerkinCN.halfQ) (N (M c48 (A (A B B) (A B B)))))
        (M c48 (A (A (A B (N (Zm R h nu a))) (A B (N (Zm R h nu a))))
          (A (A B (N (Zm R h nu a))) (A B (N (Zm R h nu a))))))) (by
      generalize (Zm R h nu a) = Z
      generalize c48 = C
      generalize (M nu GalerkinCN.halfQ) = n2
      lib_ring)
      (ratPos.nn_add _ _ hBnu (ratPos.nn_mul _ _ hC
        (ratPos.nn_add _ _ (ratPos.nn_add _ _ hZB hZB) (ratPos.nn_add _ _ hZB hZB))))
  have hsmallW : ratPos.nn (A (M nu GalerkinCN.halfQ) (N (M (A (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one)))))) (A (Zm R h nu a) (Zm R h nu a))))) :=
    ShiftSum.nn_eq _ (A (A (M nu GalerkinCN.halfQ) (N (M (A (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one)))))) (A B B))))
        (M (A (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one)))))) (A (A B (N (Zm R h nu a))) (A B (N (Zm R h nu a)))))) (by
      generalize (Zm R h nu a) = Z
      generalize (M nu GalerkinCN.halfQ) = n2
      generalize (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) = c
      lib_ring)
      (ratPos.nn_add _ _ hBW (ratPos.nn_mul _ _ (ratPos.nn_add _ _ MidStepY.kc_nn MidStepY.kc_nn)
        (ratPos.nn_add _ _ hZB hZB)))
  have hX : ratPos.nn (A B (N (wX R a))) :=
    ShiftSum.nn_eq _ (A (A B (N (Zm R h nu a))) (M (M h (M nu GalerkinCN.halfQ)) (wD R a))) (by
      show A B (N (wX R a)) = A (A B (N (A (wX R a) (M (M h (M nu GalerkinCN.halfQ)) (wD R a)))))
        (M (M h (M nu GalerkinCN.halfQ)) (wD R a))
      generalize wX R a = X
      generalize wD R a = D
      generalize M (M h (M nu GalerkinCN.halfQ)) = c
      lib_ring) (ratPos.nn_add _ _ hZB (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hh hn2) (MidKeep.wD_nn R a)))
  have s0 := s0_bound R h nu B hh hnu a ha hBn hX
  have one := MidOneY.mid_one_y R h nu hh hnu hz a ha (wmin h nu) (w0 h nu hh hnu) (w1 h nu) (wt h nu) (wc h nu)
    hsmall hsmallW J
  have h1 : ratPos.nn (M (M nu GalerkinCN.halfQ) (M (HalveSeq.tw J) (A (A (MidOneY.ZY R h nu a) (M h h)) (N (MidOneY.ZY R h nu (midIt R h nu a (J + 1))))))) :=
    ShiftSum.nn_eq _ (A (A (A (M (M nu GalerkinCN.halfQ) (A (A (M (HalveSeq.tw J) (MidOneY.ZY R h nu a)) (M h (lsumK (fun k => M (SW1.sw k) (vabs (nonlin R (GalerkinCN.mid a a) k))) (box R))))
        (N (M (HalveSeq.tw J) (MidOneY.ZY R h nu (midIt R h nu a (J + 1))))))) (A (M (HalveSeq.tw J) (M (M nu GalerkinCN.halfQ) (M h h))) (N (M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M B BW)))))
        (M (M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) B) (A BW (N (MidOneY.ZY R h nu a)))))
        (A (M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M B (MidOneY.ZY R h nu a))) (N (M (M nu GalerkinCN.halfQ) (M h (lsumK (fun k => M (SW1.sw k) (vabs (nonlin R (GalerkinCN.mid a a) k))) (box R))))))) (by
      generalize (lsumK (fun k => M (SW1.sw k) (vabs (nonlin R (GalerkinCN.mid a a) k))) (box R)) = S
      generalize (MidOneY.ZY R h nu (midIt R h nu a (J + 1))) = Z'
      generalize (MidOneY.ZY R h nu a) = Z
      generalize HalveSeq.tw J = T
      generalize (M nu GalerkinCN.halfQ) = n2
      generalize (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) = c
      lib_ring)
      (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hn2 one) hJ)
        (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ MidStepY.kc_nn hBn) hZW)) s0)
  have h2 := PicardSize.nn_cancel _ _ hn2 hz h1
  exact PicardSize.nn_cancel _ _ (HalveSeq.tw_nn J) (PicardRun.tw_ne J) h2

/-! ## The run -/

set_option maxHeartbeats 0 in
/-- **ZW(a_t) <= ZW(a_0) + t h^2 for every t <= T.** -/
theorem run_y (R : Nat) (h nu B BW : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (hz : (M nu GalerkinCN.halfQ) ≠ zeroQ)
    (J T : Nat) (a0 : K3 → V) (ha0 : ∀ q, inBox R q = false → a0 q = vz)
    (hB : ratPos.nn (A B (N (A (Zm R h nu a0) (M (castN ratR T) (M h h))))))
    (hBnu : ratPos.nn (A (M nu GalerkinCN.halfQ) (N (M c48 (A (A B B) (A B B))))))
    (hJ : ratPos.nn (A (M (HalveSeq.tw J) (M (M nu GalerkinCN.halfQ) (M h h)))
      (N (A (M c48 (M B B)) (M c48 (M B B))))))
    (hBW : ratPos.nn (A (M nu GalerkinCN.halfQ) (N (M (A (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one)))))) (A B B)))))
    (hBWb : ratPos.nn (A BW (N (A (MidOneY.ZY R h nu a0) (M (castN ratR T) (M h h))))))
    (hJW : ratPos.nn (A (M (HalveSeq.tw J) (M (M nu GalerkinCN.halfQ) (M h h))) (N (M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M B BW))))) :
    ∀ t, t ≤ T → ratPos.nn (A (A (MidOneY.ZY R h nu a0) (M (castN ratR t) (M h h))) (N (MidOneY.ZY R h nu (midRun R h nu J a0 t))))
  | 0, _ => ShiftSum.nn_eq _ ratR.zero (by
      show A (A (MidOneY.ZY R h nu a0) (M ratR.zero (M h h))) (N (MidOneY.ZY R h nu a0)) = ratR.zero
      generalize (MidOneY.ZY R h nu a0) = Z
      lib_ring) ratPos.nn_zero
  | t + 1, ht => by
    have ht' : t ≤ T := Nat.le_of_succ_le ht
    have ih := run_y R h nu B BW hh hnu hz J T a0 ha0 hB hBnu hJ hBW hBWb hJW t ht'
    have zm := run_mid R h nu B hh hnu hz J T a0 ha0 hB hBnu hJ t ht'
    have ⟨j, hj⟩ := NegKernel.le_ex ht'
    have c := PicardRun.cmul_le (M h h) (ratPos.nn_mul _ _ hh hh) t j
    rw [← hj] at c
    have hZB : ratPos.nn (A B (N (Zm R h nu (midRun R h nu J a0 t)))) :=
      ShiftSum.nn_eq _ (A (A (A B (N (A (Zm R h nu a0) (M (castN ratR T) (M h h)))))
          (A (M (castN ratR T) (M h h)) (N (M (castN ratR t) (M h h)))))
          (A (A (Zm R h nu a0) (M (castN ratR t) (M h h))) (N (Zm R h nu (midRun R h nu J a0 t))))) (by
        generalize (Zm R h nu (midRun R h nu J a0 t)) = Zt
        generalize (Zm R h nu a0) = Z0
        generalize castN ratR T = cT
        generalize castN ratR t = ct
        lib_ring)
        (ratPos.nn_add _ _ (ratPos.nn_add _ _ hB c) zm)
    have hZW : ratPos.nn (A BW (N (MidOneY.ZY R h nu (midRun R h nu J a0 t)))) :=
      ShiftSum.nn_eq _ (A (A (A BW (N (A (MidOneY.ZY R h nu a0) (M (castN ratR T) (M h h)))))
          (A (M (castN ratR T) (M h h)) (N (M (castN ratR t) (M h h)))))
          (A (A (MidOneY.ZY R h nu a0) (M (castN ratR t) (M h h))) (N (MidOneY.ZY R h nu (midRun R h nu J a0 t))))) (by
        generalize (MidOneY.ZY R h nu (midRun R h nu J a0 t)) = Zt
        generalize (MidOneY.ZY R h nu a0) = Z0
        generalize castN ratR T = cT
        generalize castN ratR t = ct
        lib_ring)
        (ratPos.nn_add _ _ (ratPos.nn_add _ _ hBWb c) ih)
    have st := grow_y R h nu B BW hh hnu hz J (midRun R h nu J a0 t) (run_supp R h nu J a0 ha0 t) hZB hBnu hBW hZW hJW
    exact ShiftSum.nn_eq _ (A (A (A (MidOneY.ZY R h nu a0) (M (castN ratR t) (M h h))) (N (MidOneY.ZY R h nu (midRun R h nu J a0 t))))
        (A (A (MidOneY.ZY R h nu (midRun R h nu J a0 t)) (M h h))
          (N (MidOneY.ZY R h nu (midIt R h nu (midRun R h nu J a0 t) (J + 1)))))) (by
      show A (A (MidOneY.ZY R h nu a0) (M (A ratR.one (castN ratR t)) (M h h)))
        (N (MidOneY.ZY R h nu (midIt R h nu (midRun R h nu J a0 t) (J + 1)))) = _
      generalize (MidOneY.ZY R h nu (midIt R h nu (midRun R h nu J a0 t) (J + 1))) = Z1
      generalize (MidOneY.ZY R h nu (midRun R h nu J a0 t)) = Zt
      generalize (MidOneY.ZY R h nu a0) = Z0
      generalize castN ratR t = ct
      lib_ring)
      (ratPos.nn_add _ _ ih st)

set_option maxHeartbeats 0 in
/-- **Small data: one inner depth J bounds both X + h(nu/2)D and D + h(nu/2)W along the run, uniformly in R.** -/
theorem run_small_y (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (hz : (M nu GalerkinCN.halfQ) ≠ zeroQ)
    (hhz : h ≠ zeroQ) (T : Nat) (a0 : K3 → V) (ha0 : ∀ q, inBox R q = false → a0 q = vz)
    (hBnu : ratPos.nn (A (M nu GalerkinCN.halfQ) (N (M c48
      (A (A (A (Zm R h nu a0) (M (castN ratR T) (M h h))) (A (Zm R h nu a0) (M (castN ratR T) (M h h))))
        (A (A (Zm R h nu a0) (M (castN ratR T) (M h h))) (A (Zm R h nu a0) (M (castN ratR T) (M h h)))))))))
    (hBW : ratPos.nn (A (M nu GalerkinCN.halfQ) (N (M (A (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))))
      (A (A (Zm R h nu a0) (M (castN ratR T) (M h h))) (A (Zm R h nu a0) (M (castN ratR T) (M h h)))))))) :
    ∃ J, ∀ t, t ≤ T →
      ratPos.nn (A (A (Zm R h nu a0) (M (castN ratR t) (M h h))) (N (Zm R h nu (midRun R h nu J a0 t)))) ∧
      ratPos.nn (A (A (MidOneY.ZY R h nu a0) (M (castN ratR t) (M h h))) (N (MidOneY.ZY R h nu (midRun R h nu J a0 t)))) := by
  have hq : ratPos.nn (M (M nu GalerkinCN.halfQ) (M h h)) :=
    ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hnu hf_nn) (ratPos.nn_mul _ _ hh hh)
  have hqz : M (M nu GalerkinCN.halfQ) (M h h) ≠ zeroQ := MidGrow.mul_nz _ _ hz (MidGrow.mul_nz _ _ hhz hhz)
  have hBn : ratPos.nn (A (Zm R h nu a0) (M (castN ratR T) (M h h))) :=
    ratPos.nn_add _ _ (Zm_nn R h nu hh hnu a0) (ratPos.nn_mul _ _ (GridMap.castN_nn T) (ratPos.nn_mul _ _ hh hh))
  have hBWn : ratPos.nn (A (MidOneY.ZY R h nu a0) (M (castN ratR T) (M h h))) :=
    ratPos.nn_add _ _ (ZY_nn R h nu hh hnu a0) (ratPos.nn_mul _ _ (GridMap.castN_nn T) (ratPos.nn_mul _ _ hh hh))
  generalize eB : A (Zm R h nu a0) (M (castN ratR T) (M h h)) = B at hBnu hBW hBn
  generalize eBW : A (MidOneY.ZY R h nu a0) (M (castN ratR T) (M h h)) = BW at hBWn
  obtain ⟨J, hJ0⟩ := PicardJ.j_pick (M (M nu GalerkinCN.halfQ) (M h h)) (A (M c48 (M B B)) (M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M B BW))) hq hqz
  have hc1 : ratPos.nn (M c48 (M B B)) := ratPos.nn_mul _ _ c48_nn' (ratPos.nn_mul _ _ hBn hBn)
  have hc2 : ratPos.nn (M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M B BW)) := ratPos.nn_mul _ _ MidStepY.kc_nn (ratPos.nn_mul _ _ hBn hBWn)
  have hJ : ratPos.nn (A (M (HalveSeq.tw J) (M (M nu GalerkinCN.halfQ) (M h h))) (N (A (M c48 (M B B)) (M c48 (M B B))))) :=
    ShiftSum.nn_eq _ (A (A (M (HalveSeq.tw J) (M (M nu GalerkinCN.halfQ) (M h h)))
        (N (A (A (M c48 (M B B)) (M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M B BW))) (A (M c48 (M B B)) (M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M B BW))))))
        (A (M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M B BW)) (M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M B BW)))) (by
      generalize M c48 (M B B) = c1
      generalize M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M B BW) = c2
      generalize M (HalveSeq.tw J) (M (M nu GalerkinCN.halfQ) (M h h)) = q
      lib_ring) (ratPos.nn_add _ _ hJ0 (ratPos.nn_add _ _ hc2 hc2))
  have hJW : ratPos.nn (A (M (HalveSeq.tw J) (M (M nu GalerkinCN.halfQ) (M h h))) (N (M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M B BW)))) :=
    ShiftSum.nn_eq _ (A (A (M (HalveSeq.tw J) (M (M nu GalerkinCN.halfQ) (M h h)))
        (N (A (A (M c48 (M B B)) (M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M B BW))) (A (M c48 (M B B)) (M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M B BW))))))
        (A (A (M c48 (M B B)) (M c48 (M B B))) (M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M B BW)))) (by
      generalize M c48 (M B B) = c1
      generalize M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M B BW) = c2
      generalize M (HalveSeq.tw J) (M (M nu GalerkinCN.halfQ) (M h h)) = q
      lib_ring) (ratPos.nn_add _ _ hJ0 (ratPos.nn_add _ _ (ratPos.nn_add _ _ hc1 hc1) hc2))
  have hB : ratPos.nn (A B (N (A (Zm R h nu a0) (M (castN ratR T) (M h h))))) := by
    rw [eB]
    exact ShiftSum.nn_eq _ ratR.zero (by generalize B = b; lib_ring) ratPos.nn_zero
  have hBWb : ratPos.nn (A BW (N (A (MidOneY.ZY R h nu a0) (M (castN ratR T) (M h h))))) := by
    rw [eBW]
    exact ShiftSum.nn_eq _ ratR.zero (by generalize BW = b; lib_ring) ratPos.nn_zero
  exact ⟨J, fun t ht => ⟨run_mid R h nu B hh hnu hz J T a0 ha0 hB hBnu hJ t ht,
    run_y R h nu B BW hh hnu hz J T a0 ha0 hB hBnu hJ hBW hBWb hJW t ht⟩⟩

end MidRunY

#print axioms MidRunY.tq
#print axioms MidRunY.tq_nn
#print axioms MidRunY.ZY_nn
#print axioms MidRunY.wmin
#print axioms MidRunY.w0
#print axioms MidRunY.w1
#print axioms MidRunY.wt
#print axioms MidRunY.wc
#print axioms MidRunY.s0_bound
#print axioms MidRunY.grow_y
#print axioms MidRunY.run_y
#print axioms MidRunY.run_small_y

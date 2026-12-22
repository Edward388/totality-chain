/-
  ns/MidHigh.lean — T37 goal G795cnB-S6e4b (the high modes of the next midpoint are small): with
  c_k = 1 + t_k, d_k = 1 - t_k, t_k = h (nu/2) |k|^2 (ns/MidNext) and b' = midNext a b, the midpoint m' = mid a b'
  satisfies c_k m'_k = a_k + (h/2) N(mid a b)_k (since c_k + d_k = 2), so c_k |m'_k| <= |a_k| + (h/2) |N_k|; for
  weights 0 <= w_k <= 1 with t_k <= w_k c_k (for instance w_k = min(t_k, 1)) this gives t_k |m'_k| <= w_k |a_k|
  + (h/2) |N_k|, and summed over the box
      h (nu/2) D_m' <= W + (h/2) S_N        (W = sum_box w_k |a_k|, S_N = sum_box |N(mid a b)_k|),
  with no bound on h |k|^2, so uniformly in the box size R.
    sc_mid       one coordinate of c m' = a + (h/2) N
    vec_mid      the vector form
    high_mode    one mode
    high_sum     the summed inequality
  Lean 4 core plus ns/MidBall, ns/CNZero. Proofs by hand.
-/
import ns.MidBall
import ns.CNZero

namespace MidHigh
open Open.RQ LibRat LibRing GalerkinQ FlatV BdLip CxBd VAbs WienerImp WienerImpStep PicardBall MidNext MidBall

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **One coordinate: c (1/2)(x + y) = x + (h/2) n when c y = d x + h n and (c + d)/2 = 1.** -/
theorem sc_mid (c d h x y n : Q) (hcd : M (A c d) GalerkinCN.halfQ = ratR.one) (e : M c y = A (M d x) (M h n)) :
    M c (M GalerkinCN.halfQ (A x y)) = A x (M (M h GalerkinCN.halfQ) n) :=
  calc M c (M GalerkinCN.halfQ (A x y)) = A (M (M c GalerkinCN.halfQ) x) (M GalerkinCN.halfQ (M c y)) := by lib_ring
    _ = A (M (M c GalerkinCN.halfQ) x) (M GalerkinCN.halfQ (A (M d x) (M h n))) := by rw [e]
    _ = A (M (M (A c d) GalerkinCN.halfQ) x) (M (M h GalerkinCN.halfQ) n) := by lib_ring
    _ = A (M ratR.one x) (M (M h GalerkinCN.halfQ) n) := by rw [hcd]
    _ = A x (M (M h GalerkinCN.halfQ) n) := by lib_ring

/-- **The vector form: c mid(x, y) = x + (h/2) n when c y = d x + h n.** -/
theorem vec_mid (c d h : Q) (x y n : V) (hcd : M (A c d) GalerkinCN.halfQ = ratR.one)
    (e : vsc c y = vadd (vsc d x) (vsc h n)) :
    vsc c (vsc GalerkinCN.halfQ (vadd x y)) = vadd x (vsc (M h GalerkinCN.halfQ) n) :=
  CNZero.v_ext _ _
    (sc_mid c d h _ _ _ hcd (congrArg (fun v : V => v.x.re) e))
    (sc_mid c d h _ _ _ hcd (congrArg (fun v : V => v.x.im) e))
    (sc_mid c d h _ _ _ hcd (congrArg (fun v : V => v.y.re) e))
    (sc_mid c d h _ _ _ hcd (congrArg (fun v : V => v.y.im) e))
    (sc_mid c d h _ _ _ hcd (congrArg (fun v : V => v.z.re) e))
    (sc_mid c d h _ _ _ hcd (congrArg (fun v : V => v.z.im) e))

/-- **(c_k + d_k)/2 = 1.** -/
theorem cd_half (h nu : Q) (k : K3) : M (A (cM h nu k) (dM h nu k)) GalerkinCN.halfQ = ratR.one := by
  have e : A (cM h nu k) (dM h nu k) = GalerkinQ.qI 2 := by
    rw [CNZero.two_eq]
    unfold cM dM
    generalize M (M h nu) (M GalerkinCN.halfQ (k2 k)) = t
    lib_ring
  rw [e]
  exact CNZero.two_half

/-- **One mode: h (nu/2) |k|^2 |m'_k| <= w_k |a_k| + (h/2) |N_k|.** -/
theorem high_mode (R : Nat) (h nu w : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (a b : K3 → V) (k : K3)
    (hk : k ∈ box R) (hw0 : ratPos.nn w) (hw1 : ratPos.nn (A ratR.one (N w)))
    (hwc : ratPos.nn (A (M w (cM h nu k)) (N (M (M h nu) (M GalerkinCN.halfQ (k2 k)))))) :
    ratPos.nn (A (A (M w (vabs (a k))) (M (M h GalerkinCN.halfQ) (vabs (nonlin R (GalerkinCN.mid a b) k))))
      (N (M (M h (M nu GalerkinCN.halfQ)) (M (k2 k) (vabs (GalerkinCN.mid a (midNext R h nu a b) k)))))) := by
  have e := vec_mid (cM h nu k) (dM h nu k) h (a k) (midNext R h nu a b k) (nonlin R (GalerkinCN.mid a b) k)
    (cd_half h nu k) (mid_rel R h nu hh hnu a b k hk)
  have r := rel_step (cM h nu k) (M h GalerkinCN.halfQ) (ratPos.nn_add _ _ ex_one_nn (t_nn h nu hh hnu k))
    (ratPos.nn_mul _ _ hh hf_nn) (GalerkinCN.mid a (midNext R h nu a b) k) (a k) (nonlin R (GalerkinCN.mid a b) k) e
  have p1 := ratPos.nn_mul _ _ hw0 r
  have p2 := ratPos.nn_mul _ _ hwc (vabs_nn (GalerkinCN.mid a (midNext R h nu a b) k))
  have p3 := ratPos.nn_mul _ _ hw1 (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hh hf_nn) (vabs_nn (nonlin R (GalerkinCN.mid a b) k)))
  exact nn_eq _ _ (by
      generalize vabs (GalerkinCN.mid a (midNext R h nu a b) k) = m
      generalize vabs (nonlin R (GalerkinCN.mid a b) k) = s
      generalize vabs (a k) = x
      unfold cM
      generalize k2 k = q
      generalize GalerkinCN.halfQ = f
      lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ p1 p2) p3)

/-- **Summed over the box: h (nu/2) D_m' <= W + (h/2) S_N.** -/
theorem high_sum (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (a b : K3 → V) (w : K3 → Q)
    (hw0 : ∀ k, ratPos.nn (w k)) (hw1 : ∀ k, ratPos.nn (A ratR.one (N (w k))))
    (hwc : ∀ k, ratPos.nn (A (M (w k) (cM h nu k)) (N (M (M h nu) (M GalerkinCN.halfQ (k2 k)))))) :
    ratPos.nn (A (A (lsumK (fun k => M (w k) (vabs (a k))) (box R))
        (M (M h GalerkinCN.halfQ) (lsumK (fun k => vabs (nonlin R (GalerkinCN.mid a b) k)) (box R))))
      (N (M (M h (M nu GalerkinCN.halfQ)) (wD R (GalerkinCN.mid a (midNext R h nu a b)))))) := by
  have hstep : ∀ k, k ∈ box R → ratPos.nn (A (A (M (w k) (vabs (a k)))
      (M (M h GalerkinCN.halfQ) (vabs (nonlin R (GalerkinCN.mid a b) k))))
      (M (N (M h (M nu GalerkinCN.halfQ))) (M (k2 k) (vabs (GalerkinCN.mid a (midNext R h nu a b) k))))) :=
    fun k hk => nn_eq _ _ (by
      generalize M (k2 k) (vabs (GalerkinCN.mid a (midNext R h nu a b) k)) = u
      lib_ring)
    (high_mode R h nu (w k) hh hnu a b k hk (hw0 k) (hw1 k) (hwc k))
  have hs := lsum_nn_mem _ (box R) hstep
  rw [LsumPerm.lsum_add (fun k => A (M (w k) (vabs (a k)))
      (M (M h GalerkinCN.halfQ) (vabs (nonlin R (GalerkinCN.mid a b) k))))
    (fun k => M (N (M h (M nu GalerkinCN.halfQ))) (M (k2 k) (vabs (GalerkinCN.mid a (midNext R h nu a b) k)))) (box R)] at hs
  rw [LsumPerm.lsum_add (fun k => M (w k) (vabs (a k)))
    (fun k => M (M h GalerkinCN.halfQ) (vabs (nonlin R (GalerkinCN.mid a b) k))) (box R)] at hs
  rw [CNStepRes.lsum_sc (M h GalerkinCN.halfQ) (fun k => vabs (nonlin R (GalerkinCN.mid a b) k)) (box R)] at hs
  rw [CNStepRes.lsum_sc (N (M h (M nu GalerkinCN.halfQ)))
    (fun k => M (k2 k) (vabs (GalerkinCN.mid a (midNext R h nu a b) k))) (box R)] at hs
  exact nn_eq _ _ (by
      unfold wD
      generalize lsumK (fun k => M (w k) (vabs (a k))) (box R) = W
      generalize lsumK (fun k => vabs (nonlin R (GalerkinCN.mid a b) k)) (box R) = S
      generalize lsumK (fun k => M (k2 k) (vabs (GalerkinCN.mid a (midNext R h nu a b) k))) (box R) = D
      lib_ring) hs

end MidHigh

#print axioms MidHigh.sc_mid
#print axioms MidHigh.vec_mid
#print axioms MidHigh.cd_half
#print axioms MidHigh.high_mode
#print axioms MidHigh.high_sum

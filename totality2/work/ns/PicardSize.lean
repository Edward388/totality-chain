/-
  ns/PicardSize.lean — T37 goal G795cnB-S6d1 (the residual of the J-th Picard iterate is at most 2X / 2^J): the
  first difference is b_0 - b_1 = -b_1 (b_0 = 0), whose weighted size is that of b_1, at most 2X by
  ns/PicardIter.ball; with ns/PicardIter.resid and nu /= 0 (cancelled) this gives
      2^J sum_box |r_J| <= 2 X                                     (resid_le),
  for the residual r_J = c (b_J - b_{J+1}) of the J-th iterate.
    nn_cancel     nu y >= 0 and nu > 0 give y >= 0
    abs_nz, vabs_negz   |0 - x| = |x|, componentwise and for mode vectors
    z_first       Z(b_0 - b_1) = Z(b_1)
    resid_le      the statement
  Lean 4 core plus ns/PicardIter, hodge/LoSym. Proofs by hand.
-/
import ns.PicardIter
import hodge.LoSym

namespace PicardSize
open Open.RQ LibRat LibRing GalerkinQ FlatV BdLip CxBd VAbs WienerImp PicardBall PicardNext PicardIter

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **nu y >= 0 with nu >= 0, nu /= 0 gives y >= 0.** -/
theorem nn_cancel (nu y : Q) (hnu : ratPos.nn nu) (hz : nu ≠ zeroQ) (h : ratPos.nn (M nu y)) : ratPos.nn y := by
  have hi : M nu (invQ nu) = ratR.one := mul_invQ nu hz
  have e : y = M (invQ nu) (M nu y) := by
    calc y = M ratR.one y := by lib_ring
      _ = M (M nu (invQ nu)) y := by rw [hi]
      _ = M (invQ nu) (M nu y) := by lib_ring
  rw [e]
  exact ratPos.nn_mul _ _ (ScaleBack.nn_inv' nu hnu) h

theorem abs_nz (x : Q) : absQ (A ratR.zero (M (N ratR.one) x)) = absQ x := by
  have e : A ratR.zero (M (N ratR.one) x) = N x := by lib_ring
  rw [e]
  exact LoSym.abs_neg x

/-- **|0 - v| = |v| for mode vectors.** -/
theorem vabs_negz (v : V) : vabs (vadd vz (vneg v)) = vabs v := by
  show A (A (A (A (A (absQ (A ratR.zero (M (N ratR.one) v.x.re))) (absQ (A ratR.zero (M (N ratR.one) v.x.im)))) (absQ (A ratR.zero (M (N ratR.one) v.y.re)))) (absQ (A ratR.zero (M (N ratR.one) v.y.im)))) (absQ (A ratR.zero (M (N ratR.one) v.z.re)))) (absQ (A ratR.zero (M (N ratR.one) v.z.im))) = A (A (A (A (A (absQ (v.x.re)) (absQ (v.x.im))) (absQ (v.y.re))) (absQ (v.y.im))) (absQ (v.z.re))) (absQ (v.z.im))
  rw [abs_nz v.x.re, abs_nz v.x.im, abs_nz v.y.re, abs_nz v.y.im, abs_nz v.z.re, abs_nz v.z.im]

/-- **Z(b_0 - b_1) = Z(b_1).** -/
theorem z_first (R : Nat) (h nu : Q) (a : K3 → V) :
    Zw R h nu (eD R h nu a 0) = Zw R h nu (picIt R h nu a 1) := by
  have e1 : wX R (eD R h nu a 0) = wX R (picIt R h nu a 1) :=
    lsum_congr _ _ (fun q => vabs_negz (picIt R h nu a 1 q)) (box R)
  have e2 : wD R (eD R h nu a 0) = wD R (picIt R h nu a 1) :=
    lsum_congr _ _ (fun q => congrArg (fun x => M (k2 q) x) (vabs_negz (picIt R h nu a 1 q))) (box R)
  show A (wX R (eD R h nu a 0)) (M (M h nu) (wD R (eD R h nu a 0)))
    = A (wX R (picIt R h nu a 1)) (M (M h nu) (wD R (picIt R h nu a 1)))
  rw [e1, e2]

/-- **2^J sum_box |r_J| <= 2 X.** -/
theorem resid_le (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (a : K3 → V) (hz : nu ≠ zeroQ) (hX : ratPos.nn (A nu (N (M c48 (A (A (wX R a) (wX R a)) (A (wX R a) (wX R a))))))) (J : Nat) :
    ratPos.nn (A (A (wX R a) (wX R a)) (N (M (HalveSeq.tw J) (WienerRun.wn R (fun k => vsc (A ratR.one (M (M h nu) (k2 k))) (PicardIter.eD R h nu a J k)))))) := by
  have t := (resid R h nu hh hnu a hX J).2
  rw [z_first R h nu a] at t
  have b1 := ball R h nu hh hnu a hX 1
  have s := ratPos.nn_add _ _ t (ratPos.nn_mul _ _ hnu b1)
  apply nn_cancel nu _ hnu hz
  exact ShiftSum.nn_eq _ _ (by
      show M nu (A (A (wX R a) (wX R a)) (N (M (HalveSeq.tw J) (WienerRun.wn R (fun k => vsc (A ratR.one (M (M h nu) (k2 k))) (PicardIter.eD R h nu a J k))))))
        = A (A (M nu (Zw R h nu (picIt R h nu a 1)))
            (N (M (HalveSeq.tw J) (M nu (WienerRun.wn R (fun k => vsc (A ratR.one (M (M h nu) (k2 k))) (PicardIter.eD R h nu a J k)))))))
          (M nu (A (A (wX R a) (wX R a)) (N (Zw R h nu (picIt R h nu a 1)))))
      generalize WienerRun.wn R (fun k => vsc (A ratR.one (M (M h nu) (k2 k))) (PicardIter.eD R h nu a J k)) = W
      generalize Zw R h nu (picIt R h nu a 1) = Z
      generalize wX R a = X
      generalize HalveSeq.tw J = T
      lib_ring) s

end PicardSize

#print axioms PicardSize.nn_cancel
#print axioms PicardSize.abs_nz
#print axioms PicardSize.vabs_negz
#print axioms PicardSize.z_first
#print axioms PicardSize.resid_le

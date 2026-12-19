/-
  ns/PicardBall.lean — T37 goal G795cnB-S6a (one Picard step of the implicit scheme keeps a small ball): if
      (1 + h nu |k|^2) a'_k = a_k + h N(b)_k        for k in the box   (N = GalerkinQ.nonlin R)
  with b supported in the box, h, nu >= 0 and 96 X_b <= nu, then with X = sum_box |a_k|, D = sum_box |k|^2 |.|,
      2 (X' + h nu D') <= 2 X + h nu D_b.
  So the weighted size Z = X + h nu D satisfies Z' <= X + Z_b / 2, and the ball Z <= 2 X is kept by the Picard map
  b -> a' when 192 X <= nu (pic_keep).
    half_le      halving
    pic_step     the one-step inequality
    pic_keep     the ball Z <= 2 X is kept
  Lean 4 core plus ns/WienerImpStep. Proofs by hand.
-/
import ns.WienerImpStep

namespace PicardBall
open LibRat LibRing GalerkinQ FlatV BdLip CxBd ShiftSum VAbs WienerImp WienerImpStep

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- The Wiener size X of a state on the box. -/
def wX (R : Nat) (u : K3 → V) : Q := lsumK (fun q => vabs (u q)) (box R)

/-- The dissipation size D = sum_box |k|^2 |u_k|. -/
def wD (R : Nat) (u : K3 → V) : Q := lsumK (fun q => M (k2 q) (vabs (u q))) (box R)

/-- **nn (y + y) gives nn y** (halving by BdLip.half_two). -/
theorem half_le (y : Q) (h : ratPos.nn (A y y)) : ratPos.nn y := by
  have e : y = M GalerkinCN.halfQ (M (A ratR.one ratR.one) y) := (BdLip.half_two y).symm
  have e2 : M (A ratR.one ratR.one) y = A y y := by lib_ring
  rw [e, e2]
  exact ratPos.nn_mul _ _ BdLip.half_nn h

/-- **One Picard step: 2 (X' + h nu D') <= 2 X + h nu D_b when 96 X_b <= nu.** -/
theorem pic_step (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (a b a' : K3 → V)
    (hsb : ∀ q, inBox R q = false → vabs (b q) = ratR.zero)
    (hrel : ∀ k, k ∈ box R →
      vsc (A ratR.one (M (M h nu) (k2 k))) (a' k) = vadd (a k) (vsc h (nonlin R b k)))
    (hsmall : ratPos.nn (A nu (N (M c48 (A (wX R b) (wX R b)))))) :
    ratPos.nn (A (A (A (wX R a) (wX R a)) (M (M h nu) (wD R b)))
      (N (A (A (wX R a') (wX R a')) (A (M (M h nu) (wD R a')) (M (M h nu) (wD R a')))))) := by
  have hstep : ∀ k, k ∈ box R → ratPos.nn (A (A (vabs (a k)) (M h (vabs (nonlin R b k))))
      (N (M (A ratR.one (M (M h nu) (k2 k))) (vabs (a' k))))) := fun k hk =>
    rel_step _ h (ratPos.nn_add _ _ ex_one_nn (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hh hnu) (GridCoer.k2_nn k)))
      hh (a' k) (a k) (nonlin R b k) (hrel k hk)
  have hs := lsum_nn_mem _ (box R) hstep
  rw [WienerStep.lsum_lin (fun q => vabs (a q)) (fun q => vabs (a' q)) k2 (fun k => vabs (nonlin R b k)) h
    (M h nu) (box R)] at hs
  have hN := nonlin_sum R b hsb
  have hD : ratPos.nn (wD R b) :=
    lsum_nn _ (fun q => ratPos.nn_mul _ _ (GridCoer.k2_nn q) (vabs_nn _)) (box R)
  have t := ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ hs hs)
      (ratPos.nn_mul _ _ (ratPos.nn_add _ _ hh hh) hN))
    (ratPos.nn_mul _ _ hh (ratPos.nn_mul _ _ hD hsmall))
  exact ShiftSum.nn_eq _ _
    (by
      show _ = A (A (A (A (A (lsumK (fun q => vabs (a q)) (box R)) (M h (lsumK (fun k => vabs (nonlin R b k)) (box R))))
          (N (A (lsumK (fun q => vabs (a' q)) (box R)) (M (M h nu) (lsumK (fun k => M (k2 k) (vabs (a' k))) (box R))))))
          (A (A (lsumK (fun q => vabs (a q)) (box R)) (M h (lsumK (fun k => vabs (nonlin R b k)) (box R))))
          (N (A (lsumK (fun q => vabs (a' q)) (box R)) (M (M h nu) (lsumK (fun k => M (k2 k) (vabs (a' k))) (box R)))))))
          (M (A h h) (A (M c48 (M (lsumK (fun q => vabs (b q)) (box R)) (lsumK (fun q => M (k2 q) (vabs (b q))) (box R))))
            (N (lsumK (fun k => vabs (nonlin R b k)) (box R))))))
          (M h (M (wD R b) (A nu (N (M c48 (A (wX R b) (wX R b)))))))
      unfold wX wD
      generalize lsumK (fun q => vabs (a q)) (box R) = X
      generalize lsumK (fun q => vabs (a' q)) (box R) = X'
      generalize lsumK (fun k => vabs (nonlin R b k)) (box R) = S
      generalize lsumK (fun q => M (k2 q) (vabs (a' q))) (box R) = D'
      generalize lsumK (fun q => vabs (b q)) (box R) = Xb
      generalize lsumK (fun q => M (k2 q) (vabs (b q))) (box R) = Db
      generalize c48 = C
      lib_ring)
    t

/-- **The ball Z <= 2 X is kept**: if X_b + h nu D_b <= 2 X and 192 X <= nu (as 48 (4 X) <= nu), then
    X' + h nu D' <= 2 X (and so 96 X' <= nu again). -/
theorem pic_keep (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (a b a' : K3 → V)
    (hsb : ∀ q, inBox R q = false → vabs (b q) = ratR.zero)
    (hrel : ∀ k, k ∈ box R →
      vsc (A ratR.one (M (M h nu) (k2 k))) (a' k) = vadd (a k) (vsc h (nonlin R b k)))
    (hX : ratPos.nn (A nu (N (M c48 (A (A (wX R a) (wX R a)) (A (wX R a) (wX R a)))))))
    (hb : ratPos.nn (A (A (wX R a) (wX R a)) (N (A (wX R b) (M (M h nu) (wD R b)))))) :
    ratPos.nn (A (A (wX R a) (wX R a)) (N (A (wX R a') (M (M h nu) (wD R a'))))) := by
  have hD : ratPos.nn (wD R b) :=
    lsum_nn _ (fun q => ratPos.nn_mul _ _ (GridCoer.k2_nn q) (vabs_nn _)) (box R)
  have hhD : ratPos.nn (M (M h nu) (wD R b)) := ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hh hnu) hD
  -- X_b <= 2 X, so 48 (2 X_b) <= 48 (4 X) <= nu
  have hXb : ratPos.nn (A (A (wX R a) (wX R a)) (N (wX R b))) :=
    ShiftSum.nn_eq _ (A (A (A (wX R a) (wX R a)) (N (A (wX R b) (M (M h nu) (wD R b))))) (M (M h nu) (wD R b)))
      (by
        generalize wX R a = X
        generalize wX R b = Xb
        generalize M (M h nu) (wD R b) = E
        lib_ring)
      (ratPos.nn_add _ _ hb hhD)
  have hsmall : ratPos.nn (A nu (N (M c48 (A (wX R b) (wX R b))))) :=
    ShiftSum.nn_eq _ (A (A nu (N (M c48 (A (A (wX R a) (wX R a)) (A (wX R a) (wX R a))))))
        (M c48 (A (A (A (wX R a) (wX R a)) (N (wX R b))) (A (A (wX R a) (wX R a)) (N (wX R b))))))
      (by
        generalize wX R a = X
        generalize wX R b = Xb
        generalize c48 = C
        lib_ring)
      (ratPos.nn_add _ _ hX (ratPos.nn_mul _ _ (c48_nn' : ratPos.nn c48) (ratPos.nn_add _ _ hXb hXb)))
  have st := pic_step R h nu hh hnu a b a' hsb hrel hsmall
  -- 2 (X' + E') <= 2 X + E_b <= 2 X + (2 X - X_b) ... use E_b <= 2 X - X_b <= 2 X
  have hXbn : ratPos.nn (wX R b) := lsum_nn _ (fun q => vabs_nn _) (box R)
  exact half_le _ (ShiftSum.nn_eq _ (A (A (A (A (wX R a) (wX R a)) (M (M h nu) (wD R b)))
        (N (A (A (wX R a') (wX R a')) (A (M (M h nu) (wD R a')) (M (M h nu) (wD R a'))))))
      (A (A (A (wX R a) (wX R a)) (N (A (wX R b) (M (M h nu) (wD R b))))) (wX R b)))
    (by
      generalize wX R a = X
      generalize wX R b = Xb
      generalize wX R a' = X'
      generalize M (M h nu) (wD R b) = Eb
      generalize M (M h nu) (wD R a') = E'
      lib_ring)
    (ratPos.nn_add _ _ st (ratPos.nn_add _ _ hb hXbn)))

end PicardBall

#print axioms PicardBall.half_le
#print axioms PicardBall.wX
#print axioms PicardBall.wD
#print axioms PicardBall.pic_step
#print axioms PicardBall.pic_keep

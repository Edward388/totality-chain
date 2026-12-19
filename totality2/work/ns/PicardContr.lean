/-
  ns/PicardContr.lean — T37 goal G795cnB-S6b2 (the Picard iteration of the implicit step contracts): if the
  difference e of two Picard iterates solves, on the box,
      (1 + h nu |k|^2) e_k = h (B(d, b')_k + B(b, d)_k)          (d = b' - b, B = ns/NonlinB.nonlinB)
  then with X = sum_box |.|, D = sum_box |k|^2 |.| (ns/PicardBall.wX, wD)
      X_e + h nu D_e <= 48 h (X_d D_b' + X_b D_d)                                  (pc_step)
  and inside the ball of ns/PicardBall (X_b <= 2 X, h nu D_b' <= 2 X, 192 X <= nu)
      2 nu (X_e + h nu D_e) <= nu (X_d + h nu D_d)                                  (pc_contr),
  so the weighted size Z = X + h nu D of the differences halves at every iteration (for nu > 0).
    pc_mode      one mode: c |x| <= h (|B1| + |B2|) when c x = h (B1 + B2)
    pc_step      the summed inequality
    pc_contr     the contraction
  Lean 4 core plus ns/PicardBall, ns/NonlinBSum. Proofs by hand.
-/
import ns.PicardBall
import ns.NonlinBSum

namespace PicardContr
open LibRat LibRing GalerkinQ FlatV BdLip CxBd ShiftSum VAbs WienerImp PicardBall

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **One mode: c |x| <= h (|B1| + |B2|) when c x = h (B1 + B2).** -/
theorem pc_mode (c h : Q) (hc : ratPos.nn c) (hh : ratPos.nn h) (x B1 B2 : V)
    (e : vsc c x = vsc h (vadd B1 B2)) :
    ratPos.nn (A (M h (A (vabs B1) (vabs B2))) (N (M c (vabs x)))) := by
  have g1 := vabs_sc_ge c x hc
  rw [e] at g1
  have g3 := vabs_sc_le h (vadd B1 B2) hh
  have g2 := ratPos.nn_mul _ _ hh (vabs_add B1 B2)
  exact ShiftSum.nn_eq _ (A (A (A (vabs (vsc h (vadd B1 B2))) (N (M c (vabs x))))
      (A (M h (vabs (vadd B1 B2))) (N (vabs (vsc h (vadd B1 B2)))))) (M h (A (A (vabs B1) (vabs B2)) (N (vabs (vadd B1 B2)))))) (by
      generalize vabs (vsc h (vadd B1 B2)) = p
      generalize vabs (vadd B1 B2) = q
      generalize vabs B1 = r
      generalize vabs B2 = s
      generalize vabs x = t
      lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ g1 g3) g2)

/-- **X_e + h nu D_e <= 48 h (X_d D_b' + X_b D_d).** -/
theorem pc_step (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (e d b b' : K3 → V)
    (hsd : ∀ q, inBox R q = false → vabs (d q) = ratR.zero)
    (hsb' : ∀ q, inBox R q = false → vabs (b' q) = ratR.zero)
    (hrel : ∀ k, k ∈ box R → vsc (A ratR.one (M (M h nu) (k2 k))) (e k)
      = vsc h (vadd (NonlinB.nonlinB R d b' k) (NonlinB.nonlinB R b d k))) :
    ratPos.nn (A (M h (M c48 (A (M (wX R d) (wD R b')) (M (wX R b) (wD R d)))))
      (N (A (wX R e) (M (M h nu) (wD R e))))) := by
  have hm : ∀ k, k ∈ box R → ratPos.nn (A (M h (A (vabs (NonlinB.nonlinB R d b' k)) (vabs (NonlinB.nonlinB R b d k))))
      (N (A (vabs (e k)) (M (M h nu) (M (k2 k) (vabs (e k))))))) := by
    intro k hk
    have t := pc_mode (A ratR.one (M (M h nu) (k2 k))) h
      (ratPos.nn_add _ _ ex_one_nn (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hh hnu) (GridCoer.k2_nn k))) hh
      (e k) _ _ (hrel k hk)
    exact ShiftSum.nn_eq _ _ (by
      generalize vabs (NonlinB.nonlinB R d b' k) = p
      generalize vabs (NonlinB.nonlinB R b d k) = q
      generalize vabs (e k) = x
      generalize k2 k = w
      lib_ring) t
  have s := lsum_le_mem _ _ (box R) hm
  have e1 : lsumK (fun k => M h (A (vabs (NonlinB.nonlinB R d b' k)) (vabs (NonlinB.nonlinB R b d k)))) (box R)
      = M h (A (lsumK (fun k => vabs (NonlinB.nonlinB R d b' k)) (box R))
          (lsumK (fun k => vabs (NonlinB.nonlinB R b d k)) (box R))) := by
    rw [ShiftSum.lsum_mul h (fun k => A (vabs (NonlinB.nonlinB R d b' k)) (vabs (NonlinB.nonlinB R b d k))),
      LsumPerm.lsum_add (fun k => vabs (NonlinB.nonlinB R d b' k)) (fun k => vabs (NonlinB.nonlinB R b d k))]
  have e2 : lsumK (fun k => A (vabs (e k)) (M (M h nu) (M (k2 k) (vabs (e k))))) (box R)
      = A (wX R e) (M (M h nu) (wD R e)) := by
    rw [LsumPerm.lsum_add (fun k => vabs (e k)) (fun k => M (M h nu) (M (k2 k) (vabs (e k)))),
      ShiftSum.lsum_mul (M h nu) (fun k => M (k2 k) (vabs (e k)))]
    all_goals rfl
  rw [e1, e2] at s
  have n1 := NonlinBSum.nonlinB_sum R d b' hsb'
  have n2 := NonlinBSum.nonlinB_sum R b d hsd
  exact ShiftSum.nn_eq _ (A (A (A (M h (A (lsumK (fun k => vabs (NonlinB.nonlinB R d b' k)) (box R))
      (lsumK (fun k => vabs (NonlinB.nonlinB R b d k)) (box R)))) (N (A (wX R e) (M (M h nu) (wD R e))))) (M h (A (A (M c48 (M (wX R d) (wD R b')))
      (N (lsumK (fun k => vabs (NonlinB.nonlinB R d b' k)) (box R))))
      (A (M c48 (M (wX R b) (wD R d))) (N (lsumK (fun k => vabs (NonlinB.nonlinB R b d k)) (box R))))))) ratR.zero)
    (by
      unfold wX wD
      generalize lsumK (fun k => vabs (NonlinB.nonlinB R d b' k)) (box R) = S1
      generalize lsumK (fun k => vabs (NonlinB.nonlinB R b d k)) (box R) = S2
      generalize lsumK (fun q => vabs (e q)) (box R) = Xe
      generalize lsumK (fun q => M (k2 q) (vabs (e q))) (box R) = De
      generalize lsumK (fun q => vabs (d q)) (box R) = Xd
      generalize lsumK (fun q => M (k2 q) (vabs (d q))) (box R) = Dd
      generalize lsumK (fun q => vabs (b q)) (box R) = Xb
      generalize lsumK (fun q => M (k2 q) (vabs (b' q))) (box R) = Db'
      generalize c48 = C
      lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ s (ratPos.nn_mul _ _ hh (ratPos.nn_add _ _ n1 n2))) ratPos.nn_zero)

/-- **The contraction: 2 nu (X_e + h nu D_e) <= nu (X_d + h nu D_d) in the ball.** -/
theorem pc_contr (R : Nat) (h nu X : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (e d b b' : K3 → V)
    (hsd : ∀ q, inBox R q = false → vabs (d q) = ratR.zero)
    (hsb' : ∀ q, inBox R q = false → vabs (b' q) = ratR.zero)
    (hrel : ∀ k, k ∈ box R → vsc (A ratR.one (M (M h nu) (k2 k))) (e k)
      = vsc h (vadd (NonlinB.nonlinB R d b' k) (NonlinB.nonlinB R b d k)))
    (hX : ratPos.nn (A nu (N (M c48 (A (A X X) (A X X))))))
    (hb : ratPos.nn (A (A X X) (N (wX R b))))
    (hb' : ratPos.nn (A (A X X) (N (M (M h nu) (wD R b'))))) :
    ratPos.nn (A (M nu (A (wX R d) (M (M h nu) (wD R d))))
      (N (M (A nu nu) (A (wX R e) (M (M h nu) (wD R e)))))) := by
  have st := pc_step R h nu hh hnu e d b b' hsd hsb' hrel
  have hXd : ratPos.nn (wX R d) := lsum_nn _ (fun q => vabs_nn _) (box R)
  have hDd : ratPos.nn (wD R d) := lsum_nn _ (fun q => ratPos.nn_mul _ _ (GridCoer.k2_nn q) (vabs_nn _)) (box R)
  have hhD : ratPos.nn (M (M h nu) (wD R d)) := ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hh hnu) hDd
  have hC : ratPos.nn c48 := c48_nn'
  -- nu * (step) + c48 * 2 * Xd * hb' + c48 * 2 * (h nu Dd) * hb + Xd * hX + (h nu Dd) * hX
  have t := ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _
      (ratPos.nn_mul _ _ (ratPos.nn_add _ _ hnu hnu) st)
      (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hC (ratPos.nn_add _ _ hXd hXd)) hb'))
      (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hC (ratPos.nn_add _ _ hhD hhD)) hb))
      (ratPos.nn_mul _ _ hXd hX)) (ratPos.nn_mul _ _ hhD hX)
  exact ShiftSum.nn_eq _ _ (by
      generalize wX R e = Xe
      generalize wD R e = De
      generalize wX R d = Xd
      generalize wD R d = Dd
      generalize wX R b = Xb
      generalize wD R b' = Db'
      generalize c48 = C
      lib_ring) t

end PicardContr

#print axioms PicardContr.pc_mode
#print axioms PicardContr.pc_step
#print axioms PicardContr.pc_contr

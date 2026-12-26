/-
  ns/MidAbsorbW.lean — T37 goal G795cnR3-S2i (the damping absorbs the weighted nonlinear term once X is small): with
  mu = nu f (f = 1/2), the damped weighted step (ns/MidDampW.mid_sum_w2)
      D_m + h mu W_m + 2 O <= D_a + h mu W_a + h S,
  the weighted high-mode bound (ns/MidHighW.high_sum_w)  h mu W_d <= O + h f S,  and a nonlinear bound
  S <= K X W_d with K X <= mu give h S <= 2 O, hence
      D_m + h mu W_m <= D_a + h mu W_a                                   (absorb)
  with no condition on h or on the box size. The proof combines the three inequalities with the weights
  h mu, K X and mu - K X into mu (O - h S + h f S) >= 0, uses 2 f = 1, and cancels nu > 0.
    absorb
  Lean 4 core plus ns/PicardSize, ns/MidHigh. Proofs by hand.
-/
import ns.PicardSize
import ns.MidHigh

namespace MidAbsorbW
open Open.RQ LibRat LibRing GalerkinQ FlatV BdLip CxBd VAbs WienerImp WienerImpStep PicardBall MidNext MidBall

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **The weighted ball does not grow when K X <= nu/2.** -/
theorem absorb (Da Wa Dm Wm O S Wd X Kc h nu f : Q) (hf : ratPos.nn f) (hf2 : M (A ratR.one ratR.one) f = ratR.one)
    (hh : ratPos.nn h) (hnu : ratPos.nn nu) (hz : nu ≠ zeroQ) (hX : ratPos.nn X) (hK : ratPos.nn Kc)
    (hO : ratPos.nn O) (hS : ratPos.nn S)
    (h1 : ratPos.nn (A (A (A Da (M (M h (M nu f)) Wa)) (M h S)) (N (A (A Dm (M (M h (M nu f)) Wm)) (A O O)))))
    (h2 : ratPos.nn (A (A O (M (M h f) S)) (N (M (M h (M nu f)) Wd))))
    (h3 : ratPos.nn (A (M Kc (M X Wd)) (N S)))
    (hsm : ratPos.nn (A (M nu f) (N (M Kc X)))) :
    ratPos.nn (A (A Da (M (M h (M nu f)) Wa)) (N (A Dm (M (M h (M nu f)) Wm)))) := by
  have p1 : ratPos.nn (M (M h (M nu f)) (A (M Kc (M X Wd)) (N S))) := ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hh (ratPos.nn_mul _ _ hnu hf)) h3
  have p2 : ratPos.nn (M (M Kc X) (A (A O (M (M h f) S)) (N (M (M h (M nu f)) Wd)))) := ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hK hX) h2
  have p3 : ratPos.nn (M (A (M nu f) (N (M Kc X))) (A O (M (M h f) S))) :=
    ratPos.nn_mul _ _ hsm (ratPos.nn_add _ _ hO (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hh hf) hS))
  have hT : ratPos.nn (A (A (M (M h (M nu f)) (A (M Kc (M X Wd)) (N S))) (M (M Kc X) (A (A O (M (M h f) S)) (N (M (M h (M nu f)) Wd))))) (M (A (M nu f) (N (M Kc X))) (A O (M (M h f) S)))) := ratPos.nn_add _ _ (ratPos.nn_add _ _ p1 p2) p3
  have hY : ratPos.nn (M nu (A (A O O) (N (M h S)))) := by
    have k : M nu (A (A O O) (N (M h S))) = A (A (A (A (A (A (M (M h (M nu f)) (A (M Kc (M X Wd)) (N S))) (M (M Kc X) (A (A O (M (M h f) S)) (N (M (M h (M nu f)) Wd))))) (M (A (M nu f) (N (M Kc X))) (A O (M (M h f) S)))) (A (A (M (M h (M nu f)) (A (M Kc (M X Wd)) (N S))) (M (M Kc X) (A (A O (M (M h f) S)) (N (M (M h (M nu f)) Wd))))) (M (A (M nu f) (N (M Kc X))) (A O (M (M h f) S))))) (A (A (A (M (M h (M nu f)) (A (M Kc (M X Wd)) (N S))) (M (M Kc X) (A (A O (M (M h f) S)) (N (M (M h (M nu f)) Wd))))) (M (A (M nu f) (N (M Kc X))) (A O (M (M h f) S)))) (A (A (M (M h (M nu f)) (A (M Kc (M X Wd)) (N S))) (M (M Kc X) (A (A O (M (M h f) S)) (N (M (M h (M nu f)) Wd))))) (M (A (M nu f) (N (M Kc X))) (A O (M (M h f) S))))))
        (N (M (A nu nu) (M (A (M (A ratR.one ratR.one) f) (N ratR.one)) O)))) (N (M nu (M (M (A (M (A ratR.one ratR.one) f) (N ratR.one)) (A (M (A ratR.one ratR.one) f) (N ratR.one))) (M h S)))) := by
      lib_ring
    rw [k, hf2]
    exact nn_eq _ (A (A (A (A (M (M h (M nu f)) (A (M Kc (M X Wd)) (N S))) (M (M Kc X) (A (A O (M (M h f) S)) (N (M (M h (M nu f)) Wd))))) (M (A (M nu f) (N (M Kc X))) (A O (M (M h f) S)))) (A (A (M (M h (M nu f)) (A (M Kc (M X Wd)) (N S))) (M (M Kc X) (A (A O (M (M h f) S)) (N (M (M h (M nu f)) Wd))))) (M (A (M nu f) (N (M Kc X))) (A O (M (M h f) S))))) (A (A (A (M (M h (M nu f)) (A (M Kc (M X Wd)) (N S))) (M (M Kc X) (A (A O (M (M h f) S)) (N (M (M h (M nu f)) Wd))))) (M (A (M nu f) (N (M Kc X))) (A O (M (M h f) S)))) (A (A (M (M h (M nu f)) (A (M Kc (M X Wd)) (N S))) (M (M Kc X) (A (A O (M (M h f) S)) (N (M (M h (M nu f)) Wd))))) (M (A (M nu f) (N (M Kc X))) (A O (M (M h f) S)))))) (by lib_ring)
      (ratPos.nn_add _ _ (ratPos.nn_add _ _ hT hT) (ratPos.nn_add _ _ hT hT))
  have hYn := PicardSize.nn_cancel nu _ hnu hz hY
  exact nn_eq _ _ (by lib_ring) (ratPos.nn_add _ _ h1 hYn)

end MidAbsorbW

#print axioms MidAbsorbW.absorb

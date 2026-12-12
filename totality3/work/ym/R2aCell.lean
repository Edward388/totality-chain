/-
  ym/R2aCell — T45, G56e-4b5 [T1] (R2a-5): soundness of one generated cell certificate.
  A cell certificate is a RingD identity (the costly 3-variable atoms VA, VB outermost, so their powers are formed once)
      (C+1)·u^N·D^d·Φ  =  toE3(VA, VB, X2, W2, X1, W1, d, n2, n1, T)
  in var 0 = u, var 1 = x, var 2 = Q (= q^{2m}, v = 1 − Q), D = 600·x·u + 20000·x² + 9·u⁴, with a tensor T of
  nonnegative entries.  If the six atoms are ≥ 0 at (u, x, Q), u > 0 and x ≥ 0, then Φ(u, x, Q) ≥ 0:
      cell_nn
  Lean 4 core only, no axioms.
-/
import ym.R2aPos
import ym.RingD
import ym.PolyMono2
import ym.PHead

namespace R2aCell

open YMChain LinkIntegral SU2Char

/-- D = 600·x·u + 20000·x² + 9·u⁴ (var 0 = u, var 1 = x) -/
def DE : LibRing.E :=
  .add (.add (.mul (.const 600) (.mul (.var 1) (.var 0))) (.mul (.const 20000) (.mul (.var 1) (.var 1))))
    (.mul (.const 9) (.mul (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 0))))

/-- VA = 9u²(1 − Q) − 54xu + 200x² -/
def VAE : LibRing.E :=
  .add (.add (.mul (.const 9) (.mul (.mul (.var 0) (.var 0)) (.add .one (.neg (.var 2)))))
    (.neg (.mul (.const 54) (.mul (.var 1) (.var 0))))) (.mul (.const 200) (.mul (.var 1) (.var 1)))

/-- VB = 2000xu + 3u⁴ − 300u²(1 − Q) -/
def VBE : LibRing.E :=
  .add (.add (.mul (.const 2000) (.mul (.var 1) (.var 0))) (.mul (.const 3) (.mul (.mul (.var 0) (.var 0))
    (.mul (.var 0) (.var 0))))) (.neg (.mul (.const 300) (.mul (.mul (.var 0) (.var 0)) (.add .one (.neg (.var 2))))))

/-- the certificate left side (C+1)·u^N·D^d·Φ -/
def lhs (C N d : Nat) (Φ : LibRing.E) : LibRing.E :=
  .mul (.mul (.mul (.const (Int.ofNat (C + 1))) (.pow (.var 0) N)) (.pow DE d)) Φ

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem cell_nn (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (u x Q : R) (hu : YMChain.Pos K O u)
    (hx : O.le K.zero x) (C N d n1 n2 : Nat) (Φ X1 W1 X2 W2 : LibRing.E) (T : List (List (List (Nat × Nat))))
    (hc : RingD.check (lhs C N d Φ) (RingD.toE3 VAE VBE X2 W2 X1 W1 d n2 n1 T) = true)
    (hT : PolyMono2.nn3 T = true)
    (hX1 : O.le K.zero (LibRing.eval K (LibRing.asg K [u, x, Q]) X1))
    (hW1 : O.le K.zero (LibRing.eval K (LibRing.asg K [u, x, Q]) W1))
    (hX2 : O.le K.zero (LibRing.eval K (LibRing.asg K [u, x, Q]) X2))
    (hW2 : O.le K.zero (LibRing.eval K (LibRing.asg K [u, x, Q]) W2))
    (hVA : O.le K.zero (LibRing.eval K (LibRing.asg K [u, x, Q]) VAE))
    (hVB : O.le K.zero (LibRing.eval K (LibRing.asg K [u, x, Q]) VBE)) :
    O.le K.zero (LibRing.eval K (LibRing.asg K [u, x, Q]) Φ) := by
  have e := RingD.sound K (LibRing.asg K [u, x, Q]) _ _ hc
  rw [RingD.eval_toE3] at e
  have nn := PolyMono2.nest_nn K O h1 _ _ _ _ _ _ hVA hVB hX2 hW2 hX1 hW1 d n2 n1 T hT
  rw [← e] at nn
  have nn2 : O.le K.zero (K.mul (K.mul (K.mul (cN K (C + 1)) (LibRing.pw K u N)) (LibRing.pw K (R2aPos.D K u x) d))
      (LibRing.eval K (LibRing.asg K [u, x, Q]) Φ)) := nn
  rw [PHead.pw_pwR K u N, PHead.pw_pwR K (R2aPos.D K u x) d] at nn2
  exact R2aPos.nn_link K O h1 h10 u x _ hu hx C N d nn2

end R2aCell

#print axioms R2aCell.cell_nn

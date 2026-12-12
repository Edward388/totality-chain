/-
  ym/VRcCell — T45, G56e-4b5f (a): VRcLink.cert for a general cell  l ≤ D·Z ≤ l + d + 1  (scale D = s + 1):
      check1 l (d+1) n (dense (scale (s+1) ms)) = true  ⇒  0 ≤ val Z 1 ms.
  Lean 4 core only, no axioms.
-/
import ym.VRcLink

namespace VRcCell

open DetChain PolyBox VSparse SU2Char VRcLink

variable {R : Type} (K : CRing R) (O : YMChain.ORing K)

theorem cert2 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Z : R) (s l d n : Nat)
    (ms : List (Nat × Nat × (Nat × Nat))) (hdeg : degOK n ms = true)
    (hc : VBox1.check1 l (d + 1) n (dense (scale (s + 1) ms)) = true)
    (hlo : O.le (cN K l) (K.mul (cN K (s + 1)) Z)) (hhi : O.le (K.mul (cN K (s + 1)) Z) (cN K (l + (d + 1)))) :
    O.le K.zero (val K Z K.one ms) := by
  have hb := VBox1.box1_nn K O h1 (K.mul (cN K (s + 1)) Z) K.one
    (K.add (K.mul (cN K (s + 1)) Z) (K.neg (cN K l)))
    (K.add (cN K (l + (d + 1))) (K.neg (K.mul (cN K (s + 1)) Z))) l (d + 1) n
    (by generalize K.mul (cN K (s + 1)) Z = X; generalize cN K l = c; lib_ring)
    (by rw [cN_add K l (d + 1)]; generalize K.mul (cN K (s + 1)) Z = X
        generalize cN K l = c; generalize cN K (d + 1) = c'; lib_ring)
    (B2Box.sub_nn K O _ _ hlo) (B2Box.sub_nn K O _ _ hhi) _ hc
  rw [ev_dense K _ _ n _ (by rw [deg_scale]; exact hdeg), val_scale K _ n Z ms hdeg, ← K.mul_assoc] at hb
  have hP := B2Box.pos_mul K O _ _ (B2Box.pos_pw K O h1 h10 _ (B2Box.pos_succ K O h1 h10 d) n)
    (B2Box.pos_pw K O h1 h10 _ (B2Box.pos_succ K O h1 h10 s) n)
  exact B2Box.nn_cancel K O _ _ hP hb

end VRcCell

#print axioms VRcCell.cert2

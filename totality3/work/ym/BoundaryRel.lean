/-
  ym/BoundaryRel — T45, G67: one diagonal below the shift-invariant region.
  For X = x0 :: Y with |Y| ≤ t + 2:   c_{t+2}(X) = c_t(Y) + 2 x0 y_{t+1}.
  (TailSq.cgc_cons twice, MidSq.sq_cons2, TopShift.cgc_top on the tail of Y.) On the boundary diagonal
  (|X| = t + 3, n = t + 2 = |X| − 1) this writes (A) for X through the index one below the boundary of Y,
  perturbed by 2 x0 x_top. Lean 4 core only, no axioms.
-/
import ym.MidSq
import ym.TopShift

namespace BoundaryRel

open YMChain SU2Haar SU2Char Fusion MigdalCone HeatPair

variable {R : Type} (K : DetChain.CRing R)

theorem cgc_step2 (x0 : R) (Y : List R) (t : Nat) (hY : Y.length ≤ t + 2) :
    cgc K (x0 :: Y) (x0 :: Y) (t + 2)
      = K.add (cgc K Y Y t) (K.add (K.mul x0 (co K Y (t + 1))) (K.mul x0 (co K Y (t + 1)))) := by
  rw [TailSq.cgc_cons K x0 Y (t + 2), MidSq.sq_cons2 K x0 Y t]
  cases Y with
  | nil =>
    show K.add K.zero (K.add (K.add (K.mul x0 K.zero) (K.mul x0 K.zero)) K.zero)
      = K.add K.zero (K.add (K.mul x0 K.zero) (K.mul x0 K.zero))
    lib_ring
  | cons y0 Z =>
    have hZ : Z.length ≤ t + 1 := Nat.le_of_succ_le_succ hY
    have c1 : cgc K (y0 :: Z) (y0 :: Z) (t + 2) = cgc K Z Z t := TopShift.cgc_top K [y0] Z t hZ
    rw [c1, TailSq.cgc_cons K y0 Z t]
    lib_ring

end BoundaryRel

#print axioms BoundaryRel.cgc_step2

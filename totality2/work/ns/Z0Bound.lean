/-
  ns/Z0Bound.lean — T37 goal G795cnR3-S2n (the sizes the small-data run chain needs, for the truncated datum, uniformly
  in the truncation): with the list sizes
      X0 L = sum_{(k, v) in L} |v|,   D0 L = sum |k|^2 |v|,   T0 L = sum s(k) |k|^2 |v|   (and Y0 L = sum s(k) |v|),
  every box size R gives  X(trunc_R fieldOf L) <= X0 L, D(...) <= D0 L, T(...) <= T0 L (x0_bound, d0_bound, t0_bound, from
  ns/Y0Bound.w0_bound with the weights 1, |k|^2, s(k)|k|^2), hence for h, nu >= 0
      Zm(trunc_R fieldOf L) <= X0 L + h (nu/2) D0 L,     ZY(trunc_R fieldOf L) <= Y0 L + h (nu/2) T0 L
  (zm_bound, zy_bound): the bounds that ns/MidRunYJ.run_all_y needs at the start, independent of R.
  Lean 4 core plus ns/Y0Bound, ns/MidRunYJ. Proofs by hand.
-/
import ns.Y0Bound
import ns.MidRunYJ

namespace Z0Bound
open LibRat LibRing GalerkinQ FlatV BoxDelta VAbs

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

def X0 (L : List (K3 × V)) : Q := lsumG (fun e => M ratR.one (vabs e.2)) L
def D0 (L : List (K3 × V)) : Q := lsumG (fun e => M (k2 e.1) (vabs e.2)) L
def T0 (L : List (K3 × V)) : Q := lsumG (fun e => M (M (SW1.sw e.1) (k2 e.1)) (vabs e.2)) L

/-- **X(trunc_R fieldOf L) <= X0 L.** -/
theorem x0_bound (R : Nat) (L : List (K3 × V)) :
    ratPos.nn (A (X0 L) (N (PicardBall.wX R (GalerkinCN.trunc R (fieldOf L))))) := by
  have h := Y0Bound.w0_bound (fun _ => ratR.one) (fun _ => E0Bound.nn_one) R L
  rw [lsum_congr (fun k => M ratR.one (vabs (GalerkinCN.trunc R (fieldOf L) k))) (fun k => vabs (GalerkinCN.trunc R (fieldOf L) k))
    (fun k => by generalize vabs (GalerkinCN.trunc R (fieldOf L) k) = x; lib_ring) (box R)] at h
  exact h

/-- **D(trunc_R fieldOf L) <= D0 L.** -/
theorem d0_bound (R : Nat) (L : List (K3 × V)) :
    ratPos.nn (A (D0 L) (N (PicardBall.wD R (GalerkinCN.trunc R (fieldOf L))))) :=
  Y0Bound.w0_bound k2 GridCoer.k2_nn R L

/-- **T(trunc_R fieldOf L) <= T0 L.** -/
theorem t0_bound (R : Nat) (L : List (K3 × V)) :
    ratPos.nn (A (T0 L) (N (MidKeepY.wT R (GalerkinCN.trunc R (fieldOf L))))) := by
  have h := Y0Bound.w0_bound (fun k => M (SW1.sw k) (k2 k)) (fun k => ratPos.nn_mul _ _ (SW1.sw_nn k) (GridCoer.k2_nn k)) R L
  rw [lsum_congr (fun k => M (M (SW1.sw k) (k2 k)) (vabs (GalerkinCN.trunc R (fieldOf L) k)))
    (fun k => M (SW1.sw k) (M (k2 k) (vabs (GalerkinCN.trunc R (fieldOf L) k))))
    (fun k => by
      generalize SW1.sw k = s
      generalize k2 k = w
      generalize vabs (GalerkinCN.trunc R (fieldOf L) k) = x
      lib_ring) (box R)] at h
  exact h

/-- **Zm(trunc_R fieldOf L) <= X0 L + h (nu/2) D0 L.** -/
theorem zm_bound (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (L : List (K3 × V)) :
    ratPos.nn (A (A (X0 L) (M (M h (M nu GalerkinCN.halfQ)) (D0 L))) (N (MidIter.Zm R h nu (GalerkinCN.trunc R (fieldOf L))))) := by
  have hx := x0_bound R L
  have hd := d0_bound R L
  have hc : ratPos.nn (M h (M nu GalerkinCN.halfQ)) := ratPos.nn_mul _ _ hh (ratPos.nn_mul _ _ hnu MidNext.hf_nn)
  show ratPos.nn (A (A (X0 L) (M (M h (M nu GalerkinCN.halfQ)) (D0 L)))
    (N (A (PicardBall.wX R (GalerkinCN.trunc R (fieldOf L))) (M (M h (M nu GalerkinCN.halfQ)) (PicardBall.wD R (GalerkinCN.trunc R (fieldOf L)))))))
  revert hx hd hc
  generalize X0 L = X
  generalize D0 L = D
  generalize PicardBall.wX R (GalerkinCN.trunc R (fieldOf L)) = x
  generalize PicardBall.wD R (GalerkinCN.trunc R (fieldOf L)) = d
  generalize M h (M nu GalerkinCN.halfQ) = c
  intro hx hd hc
  exact PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ hx (ratPos.nn_mul _ _ hc hd))

/-- **ZY(trunc_R fieldOf L) <= Y0 L + h (nu/2) T0 L.** -/
theorem zy_bound (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (L : List (K3 × V)) :
    ratPos.nn (A (A (Y0Bound.Y0 L) (M (M h (M nu GalerkinCN.halfQ)) (T0 L))) (N (MidOneY.ZY R h nu (GalerkinCN.trunc R (fieldOf L))))) := by
  have hy := Y0Bound.y0_bound R L
  have ht := t0_bound R L
  have hc : ratPos.nn (M h (M nu GalerkinCN.halfQ)) := ratPos.nn_mul _ _ hh (ratPos.nn_mul _ _ hnu MidNext.hf_nn)
  show ratPos.nn (A (A (Y0Bound.Y0 L) (M (M h (M nu GalerkinCN.halfQ)) (T0 L)))
    (N (A (MidY.Yv R (GalerkinCN.trunc R (fieldOf L))) (M (M h (M nu GalerkinCN.halfQ)) (MidKeepY.wT R (GalerkinCN.trunc R (fieldOf L)))))))
  revert hy ht hc
  generalize Y0Bound.Y0 L = Y
  generalize T0 L = T
  generalize MidY.Yv R (GalerkinCN.trunc R (fieldOf L)) = y
  generalize MidKeepY.wT R (GalerkinCN.trunc R (fieldOf L)) = t
  generalize M h (M nu GalerkinCN.halfQ) = c
  intro hy ht hc
  exact PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ hy (ratPos.nn_mul _ _ hc ht))

end Z0Bound

#print axioms Z0Bound.X0
#print axioms Z0Bound.D0
#print axioms Z0Bound.T0
#print axioms Z0Bound.x0_bound
#print axioms Z0Bound.d0_bound
#print axioms Z0Bound.t0_bound
#print axioms Z0Bound.zm_bound
#print axioms Z0Bound.zy_bound

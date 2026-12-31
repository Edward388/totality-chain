/-
  ym/ShiftCut — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-6a): a small field moved by a small displacement is a
  small field for the doubled threshold.
  E(x) = |P| − Σ_p re x_p is the energy of the plaquettes P, the links are moved by g with 1 − re g ≤ t², |vector part of g|² ≤ t².
    up_le       Σ_p re x_p ≤ |P|
    en_move     **E(x g) ≤ 2 E(x) + 20 |P| t²**, whatever the configuration x
    small_move  **if z is not cut off at d, 20 b |P| t² ≤ 1 and 2 (d + 1) + 2 ≤ d' + 1, then z g is not cut off at d'** (ym/SliceCut)
  The factor 2 comes from the second difference of ym/PlaqMove: the first order term is dropped with the opposite displacement.  So a
  path of small fields moved as in ym/PathShift stays in a set of small fields, of another threshold.  Rational numbers.
  Lean 4 core only, no axioms.
-/
import ym.SliceCut
import ym.TrunStep
import ym.PolyLoss

namespace ShiftCut

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (of_cert to_sub nn_add)
open TwistGap SheetSum GaussSum CellLoss PlaqMove FlatStep SliceGp
open SU2Char (cN)

theorem pl_le1 (y : Nat → H4 Q) (uy : ∀ l, qn ratR (y l) = ratR.one) (p : Nat × Nat × Nat × Nat) : ratO.le (pl ratR y p) ratR.one := by
  have uq : ∀ z : H4 Q, qn ratR z = ratR.one → qn ratR (qc ratR z) = ratR.one := fun z h => (RectStokes.qn_qc ratR z).trans h
  have um := RectStokes.un_mul ratR
  have w := (TrunStep.wb _ (um _ _ (um _ _ (um _ _ (uy p.1) (uy p.2.1)) (uq _ (uy p.2.2.1))) (uq _ (uy p.2.2.2)))).2
  exact of_cert ratR ratO _ _ _ w rfl

theorem up_le (P : List (Nat × Nat × Nat × Nat)) (y : Nat → H4 Q) (uy : ∀ l, qn ratR (y l) = ratR.one) :
    ratO.le (sm ratR (pl ratR y) P) (ratR.mul (cN ratR P.length) ratR.one) := by
  have m := sm_mo ratR ratO (pl ratR y) (fun _ => ratR.one) P (fun p _ => pl_le1 y uy p)
  rw [FlatStep.sm_ct] at m
  exact m

/-- **the energy of a moved configuration** -/
theorem en_move (t : Q) (t0 : ratO.le ratR.zero t) (P : List (Nat × Nat × Nat × Nat)) (x g : Nat → H4 Q) (ux : ∀ l, qn ratR (x l) = ratR.one) (dg : ∀ l, Dp ratR ratO t (g l)) :
    ratO.le (ratR.add (cN ratR P.length) (ratR.neg (sm ratR (pl ratR (mv ratR x g)) P)))
      (ratR.add (ratR.add (ratR.add (cN ratR P.length) (ratR.neg (sm ratR (pl ratR x) P))) (ratR.add (cN ratR P.length) (ratR.neg (sm ratR (pl ratR x) P))))
        (ratR.mul (cN ratR P.length) (ratR.mul (cN ratR 20) (ratR.mul t t)))) := by
  have uq : ∀ z : H4 Q, qn ratR z = ratR.one → qn ratR (qc ratR z) = ratR.one := fun z h => (RectStokes.qn_qc ratR z).trans h
  have m : ratO.le (ratR.add (ratR.add (sm ratR (pl ratR x) P) (sm ratR (pl ratR x) P)) (ratR.neg (ratR.mul (cN ratR P.length) (ratR.mul (cN ratR 20) (ratR.mul t t)))))
      (ratR.add (sm ratR (pl ratR (mv ratR x g)) P) (sm ratR (pl ratR (mv ratR x (inv ratR g))) P)) := up_move ratR ratO PolyLoss.rtQ one_nn t t0 P x g ux dg
  have u := up_le P (mv ratR x (inv ratR g)) (fun l => RectStokes.un_mul ratR _ _ (ux l) (uq _ (dg l).un))
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ m) (to_sub ratR ratO _ _ u)) ?_
  generalize sm ratR (pl ratR (mv ratR x (inv ratR g))) P = B
  generalize sm ratR (pl ratR (mv ratR x g)) P = A
  generalize sm ratR (pl ratR x) P = C
  generalize cN ratR P.length = n
  generalize ratR.mul (cN ratR 20) (ratR.mul t t) = c
  lib_ring

section
variable (n : Nat) (b : Q) (P : List (Nat × Nat × Nat × Nat)) (b0 : ratO.le ratR.zero b) (d d' : Nat) (t : Q) (t0 : ratO.le ratR.zero t)

include b0 t0 in
/-- **a small field moved by a small displacement** -/
theorem small_move (z g : Cf ratR n) (dg : ∀ l, Dp ratR ratO t (vl ratR n g l)) (hz : SliceCut.big n b P d z = false)
    (hb : ratO.le (ratR.mul b (ratR.mul (cN ratR P.length) (ratR.mul (cN ratR 20) (ratR.mul t t)))) ratR.one)
    (hd : ratO.le (ratR.add (ratR.add (cN ratR (d + 1)) (cN ratR (d + 1))) (ratR.add ratR.one ratR.one)) (cN ratR (d' + 1))) :
    SliceCut.big n b P d' ((cfG ratR n).mu z g) = false := by
  cases e : SliceCut.big n b P d' ((cfG ratR n).mu z g) with
  | false => rfl
  | true =>
    have h1 : ratO.le ratR.zero (ratR.add (ratR.mul b (ratR.add (cN ratR P.length) (ratR.neg (sm ratR (pl ratR (vl ratR n ((cfG ratR n).mu z g))) P)))) (ratR.neg (cN ratR (d' + 1)))) := TrunStep.of_nn _ (LibIVTRoot.sgnQ_t _ e)
    have h2 : ratO.le ratR.zero (ratR.neg (ratR.add (ratR.mul b (ratR.add (cN ratR P.length) (ratR.neg (sm ratR (pl ratR (vl ratR n z)) P)))) (ratR.neg (cN ratR (d + 1))))) := TrunStep.of_nn _ (LibIVTRoot.sgnQ_f _ hz)
    have em := en_move t t0 P (vl ratR n z) (vl ratR n g) (vl_un ratR n z) dg
    have cg : ratO.le (sm ratR (pl ratR (mv ratR (vl ratR n z) (vl ratR n g))) P) (sm ratR (pl ratR (vl ratR n ((cfG ratR n).mu z g))) P) := sm_mo ratR ratO _ _ P (fun p _ => R2aAbs.leq ratR ratO _ _ (by
      unfold FlatStep.pl FlatStep.mv
      rw [vl_mu, vl_mu, vl_mu, vl_mu]))
    have k : ratO.le ratR.one ratR.zero := of_cert ratR ratO _ _ _
      (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ h1 (nn_add ratR ratO _ _ h2 h2))
        (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ b0 (to_sub ratR ratO _ _ em)) (ratO.mul_nonneg _ _ b0 (to_sub ratR ratO _ _ cg))))
        (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ hb) (to_sub ratR ratO _ _ hd))) (by
      generalize (sm ratR (pl ratR (vl ratR n ((cfG ratR n).mu z g))) P) = S'
      generalize (sm ratR (pl ratR (mv ratR (vl ratR n z) (vl ratR n g))) P) = M
      generalize (sm ratR (pl ratR (vl ratR n z)) P) = S
      generalize (cN ratR P.length) = n0
      generalize (ratR.mul (cN ratR 20) (ratR.mul t t)) = c
      generalize cN ratR (d' + 1) = n'
      generalize cN ratR (d + 1) = n1
      lib_ring)
    exact (HaarGenS.one_ne (ratO.le_antisymm _ _ k one_nn)).elim
end

end ShiftCut

#print axioms ShiftCut.up_le
#print axioms ShiftCut.en_move
#print axioms ShiftCut.small_move

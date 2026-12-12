/-
  stmt/clay/InGSU2 — T45C-b6: every real unit quaternion a + b i + c j + d k (Cauchy coordinates with
  a^2 + b^2 + c^2 + d^2 -> 1; the link variables of T45) is a point of SU(2) in the form of stmt/clay/GaugeGrp
  (quat_inG : InG SU2 (quatM a b c d)).  Each of the ten equations of SU(2) at the quaternion matrix is
  kappa (a^2 + b^2 + c^2 + d^2 - 1) with kappa = 1 or 0 (MPNorm kernel checks, one per equation; tan_su2.py).
  Lean 4 core only, no axioms.
-/
import stmt.clay.SmoothFin

namespace Open.YangMillsC.InGSU2

open LibRat Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.CoefT Open.YangMillsC.TanSU2
  Open.YangMillsC.BilSU2 Open.YangMillsC.SmoothSU2 Open.YangMillsC.SmoothFin LibRing

/-- the coordinates a, b, c, d at step n as variables 0, 1, 2, 3 -/
def th (a b c d : RS) (n : Nat) (v : Nat) : Q :=
  cond (Nat.beq v 0) (a n) (cond (Nat.beq v 1) (b n) (cond (Nat.beq v 2) (c n) (d n)))

/-- the eight matrix coordinates of the quaternion matrix as polynomials in a, b, c, d -/
def qpar (v : Nat) : MP :=
  cond (Nat.beq v 0) [(oneQ, [0])] (cond (Nat.beq v 1) [(oneQ, [1])] (cond (Nat.beq v 2) [(oneQ, [2])]
    (cond (Nat.beq v 3) [(oneQ, [3])] (cond (Nat.beq v 4) [(negQ oneQ, [2])] (cond (Nat.beq v 5) [(oneQ, [3])]
    (cond (Nat.beq v 6) [(oneQ, [0])] (cond (Nat.beq v 7) [(negQ oneQ, [1])] [])))))))

theorem pt_par (a b c d : RS) (n v : Nat) (hv : Nat.blt v 8 = true) :
    ptAt 2 (quatM a b c d) n v = evP (th a b c d n) (qpar v) := by
  cases v with
  | zero => show evP (fun _ => zeroQ) (mpC (a n)) = evP (th a b c d n) [(oneQ, [0])]
            rw [evP_C, ev1]; show _ = ratR.mul ratR.one (a n); lib_ring
  | succ v =>
  cases v with
  | zero => show evP (fun _ => zeroQ) (mpC (b n)) = evP (th a b c d n) [(oneQ, [1])]
            rw [evP_C, ev1]; show _ = ratR.mul ratR.one (b n); lib_ring
  | succ v =>
  cases v with
  | zero => show evP (fun _ => zeroQ) (mpC (c n)) = evP (th a b c d n) [(oneQ, [2])]
            rw [evP_C, ev1]; show _ = ratR.mul ratR.one (c n); lib_ring
  | succ v =>
  cases v with
  | zero => show evP (fun _ => zeroQ) (mpC (d n)) = evP (th a b c d n) [(oneQ, [3])]
            rw [evP_C, ev1]; show _ = ratR.mul ratR.one (d n); lib_ring
  | succ v =>
  cases v with
  | zero => show evP (fun _ => zeroQ) (mpC (negQ (c n))) = evP (th a b c d n) [(negQ oneQ, [2])]
            rw [evP_C, ev1]; show ratR.neg (c n) = ratR.mul (ratR.neg ratR.one) (c n); lib_ring
  | succ v =>
  cases v with
  | zero => show evP (fun _ => zeroQ) (mpC (d n)) = evP (th a b c d n) [(oneQ, [3])]
            rw [evP_C, ev1]; show _ = ratR.mul ratR.one (d n); lib_ring
  | succ v =>
  cases v with
  | zero => show evP (fun _ => zeroQ) (mpC (a n)) = evP (th a b c d n) [(oneQ, [0])]
            rw [evP_C, ev1]; show _ = ratR.mul ratR.one (a n); lib_ring
  | succ v =>
  cases v with
  | zero => show evP (fun _ => zeroQ) (mpC (negQ (b n))) = evP (th a b c d n) [(negQ oneQ, [1])]
            rw [evP_C, ev1]; show ratR.neg (b n) = ratR.mul (ratR.neg ratR.one) (b n); lib_ring
  | succ v => exact Bool.noConfusion (show false = true from hv)

/-- a^2 + b^2 + c^2 + d^2 - 1 -/
def NP : MP := [(oneQ, [0, 0]), (oneQ, [1, 1]), (oneQ, [2, 2]), (oneQ, [3, 3]), (negQ oneQ, [])]

/-- the defect of the hypothesis of SU2Witness at step n -/
def nq (a b c d : RS) (n : Nat) : Q :=
  qsub (addQ (addQ (mulQ (a n) (a n)) (mulQ (b n) (b n))) (addQ (mulQ (c n) (c n)) (mulQ (d n) (d n)))) oneQ

theorem np_ev (a b c d : RS) (n : Nat) : evP (th a b c d n) NP = nq a b c d n := by
  show ratR.add (ratR.mul ratR.one (ratR.mul (a n) (ratR.mul (a n) ratR.one)))
    (ratR.add (ratR.mul ratR.one (ratR.mul (b n) (ratR.mul (b n) ratR.one)))
    (ratR.add (ratR.mul ratR.one (ratR.mul (c n) (ratR.mul (c n) ratR.one)))
    (ratR.add (ratR.mul ratR.one (ratR.mul (d n) (ratR.mul (d n) ratR.one)))
    (ratR.add (ratR.mul (ratR.neg ratR.one) ratR.one) ratR.zero)))) =
    ratR.add (ratR.add (ratR.add (ratR.mul (a n) (a n)) (ratR.mul (b n) (b n)))
      (ratR.add (ratR.mul (c n) (c n)) (ratR.mul (d n) (d n)))) (ratR.neg ratR.one)
  lib_ring

/-- one equation: its value at the quaternion matrix is kappa times the defect -/
theorem val_k (a b c d : RS) (n k : Nat) (κ : Q)
    (hb : allBelowB 8 (nthL SU2.all k) = true)
    (hc : Norm.check (subst qpar (nthL SU2.all k)) (mpScale κ [] NP) = true) :
    evP (ptAt 2 (quatM a b c d) n) (nthL SU2.all k) = ratR.mul κ (nq a b c d n) := by
  rw [evP_congrB _ _ (fun v hv => pt_par a b c d n v hv) _ (allBelowB_ok 8 _ hb), ← evP_subst,
    Norm.sound _ _ hc, evP_scale, np_ev]
  show ratR.mul (ratR.mul κ ratR.one) _ = _
  lib_ring

theorem rabs_one (s t : RS) (h : ∀ n, s n = ratR.mul oneQ (t n)) (H : RAbsLe t zeroQ) : RAbsLe s zeroQ := by
  intro e he
  obtain ⟨N, hN⟩ := H e he
  refine ⟨N, fun n hn => ?_⟩
  have e1 : s n = t n := (h n).trans (show ratR.mul ratR.one (t n) = t n by lib_ring)
  rw [e1]; exact hN n hn

theorem rabs_zero (s t : RS) (h : ∀ n, s n = ratR.mul zeroQ (t n)) : RAbsLe s zeroQ := by
  intro e he
  refine ⟨0, fun n _ => ?_⟩
  have e0 : s n = ratR.zero := (h n).trans (show ratR.mul ratR.zero (t n) = ratR.zero by lib_ring)
  have h0 : ratR.add ratR.zero e = e := by lib_ring
  have nnE : ratPos.nn (ratR.add ratR.zero e) := by rw [h0]; exact he.1
  rw [e0]
  exact LibCauchy.close_refl ratR ratPos nnE _

/-- the ten equations -/
theorem eqs_k (a b c d : RS) (H : RAbsLe (nq a b c d) zeroQ) : ∀ k, Nat.blt k 10 = true →
    RAbsLe (fun n => evP (ptAt 2 (quatM a b c d) n) (nthL SU2.all k)) zeroQ
  | 0 => fun _ => rabs_one _ _ (fun n => val_k a b c d n 0 oneQ (by decide +kernel) (by decide +kernel)) H
  | 1 => fun _ => rabs_zero _ _ (fun n => val_k a b c d n 1 zeroQ (by decide +kernel) (by decide +kernel))
  | 2 => fun _ => rabs_zero _ _ (fun n => val_k a b c d n 2 zeroQ (by decide +kernel) (by decide +kernel))
  | 3 => fun _ => rabs_zero _ _ (fun n => val_k a b c d n 3 zeroQ (by decide +kernel) (by decide +kernel))
  | 4 => fun _ => rabs_zero _ _ (fun n => val_k a b c d n 4 zeroQ (by decide +kernel) (by decide +kernel))
  | 5 => fun _ => rabs_zero _ _ (fun n => val_k a b c d n 5 zeroQ (by decide +kernel) (by decide +kernel))
  | 6 => fun _ => rabs_one _ _ (fun n => val_k a b c d n 6 oneQ (by decide +kernel) (by decide +kernel)) H
  | 7 => fun _ => rabs_zero _ _ (fun n => val_k a b c d n 7 zeroQ (by decide +kernel) (by decide +kernel))
  | 8 => fun _ => rabs_one _ _ (fun n => val_k a b c d n 8 oneQ (by decide +kernel) (by decide +kernel)) H
  | 9 => fun _ => rabs_zero _ _ (fun n => val_k a b c d n 9 zeroQ (by decide +kernel) (by decide +kernel))
  | _ + 10 => fun h => Bool.noConfusion (show false = true from h)

/-- **T45C-b6: every real unit quaternion is a point of SU(2)** -/
theorem quat_inG (a b c d : RS) (ha : RCauchy a) (hb : RCauchy b) (hc : RCauchy c) (hd : RCauchy d)
    (H : RAbsLe (nq a b c d) zeroQ) : InG SU2 (quatM a b c d) := by
  refine ⟨fun i j hi hj => ?_, fun f hf => ?_⟩
  · cases PowSU2.lt2 i hi with
    | inl hi0 =>
      subst hi0
      cases PowSU2.lt2 j hj with
      | inl hj0 => subst hj0; exact ⟨ha, hb⟩
      | inr hj1 => subst hj1; exact ⟨hc, hd⟩
    | inr hi1 =>
      subst hi1
      cases PowSU2.lt2 j hj with
      | inl hj0 => subst hj0; exact ⟨LibCauchy.cauchy_neg ratR ratPos hc, hd⟩
      | inr hj1 => subst hj1; exact ⟨ha, LibCauchy.cauchy_neg ratR ratPos hb⟩
  · obtain ⟨j, hj, he⟩ := idx_of SU2.all f hf
    rw [← he]
    exact eqs_k a b c d H j hj

/-- the second half of SU2Witness -/
theorem su2_points : ∀ a b c d : RS, RCauchy a → RCauchy b → RCauchy c → RCauchy d →
    RAbsLe (fun n => qsub (addQ (addQ (mulQ (a n) (a n)) (mulQ (b n) (b n)))
      (addQ (mulQ (c n) (c n)) (mulQ (d n) (d n)))) oneQ) zeroQ →
    InG SU2 (quatM a b c d) :=
  fun a b c d ha hb hc hd H => quat_inG a b c d ha hb hc hd H

end Open.YangMillsC.InGSU2

#print axioms Open.YangMillsC.InGSU2.pt_par
#print axioms Open.YangMillsC.InGSU2.np_ev
#print axioms Open.YangMillsC.InGSU2.val_k
#print axioms Open.YangMillsC.InGSU2.rabs_one
#print axioms Open.YangMillsC.InGSU2.rabs_zero
#print axioms Open.YangMillsC.InGSU2.eqs_k
#print axioms Open.YangMillsC.InGSU2.quat_inG
#print axioms Open.YangMillsC.InGSU2.su2_points

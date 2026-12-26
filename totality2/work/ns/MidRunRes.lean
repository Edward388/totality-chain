/-
  ns/MidRunRes.lean — T37 goal G795cnB-S6e5 (v): every step of the midpoint run ns/MidRun.midRun with one inner
  depth J is a Crank-Nicolson step with squared residual at most h^4, up to time T, when the data are small for
  B = Z_0 + T h^2 and 2^J h^2 >= 6 B. The bound Z(b_1 - b_0) <= Z(b_1) + Z(b_0) <= 3 Z_t <= 3 B makes the depth
  condition of ns/MidStep uniform in t.
    vabs_vneg        |-v| = |v| for mode vectors
    zm_sub           Z(u - w) <= Z_u + Z_w
    step_J           ns/MidStep.mid_step with the depth J given
    run_res          every step t < T of midRun is a CNStepE step with tolerance h^4
  Lean 4 core plus ns/MidRun, ns/MidStep. Proofs by hand.
-/
import ns.MidRun
import ns.MidStep

namespace MidRunRes
open Open.RQ LibRat LibRing GalerkinQ FlatV BdLip CxBd VAbs WienerImp WienerImpStep PicardBall MidNext MidIter

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **|-x| = |x| in the form used by vneg.** -/
theorem abs_m1 (x : Q) : absQ (M (N ratR.one) x) = absQ x := by
  have e : M (N ratR.one) x = N x := by lib_ring
  rw [e]
  exact LoSym.abs_neg x

/-- **|-v| = |v| for mode vectors.** -/
theorem vabs_vneg (v : V) : vabs (vneg v) = vabs v := by
  show A (A (A (A (A (absQ (M (N ratR.one) v.x.re)) (absQ (M (N ratR.one) v.x.im))) (absQ (M (N ratR.one) v.y.re)))
    (absQ (M (N ratR.one) v.y.im))) (absQ (M (N ratR.one) v.z.re))) (absQ (M (N ratR.one) v.z.im))
    = A (A (A (A (A (absQ v.x.re) (absQ v.x.im)) (absQ v.y.re)) (absQ v.y.im)) (absQ v.z.re)) (absQ v.z.im)
  rw [abs_m1 v.x.re, abs_m1 v.x.im, abs_m1 v.y.re, abs_m1 v.y.im, abs_m1 v.z.re, abs_m1 v.z.im]

/-- **|u - w| <= |u| + |w| for mode vectors.** -/
theorem vabs_sub (u w : V) : ratPos.nn (A (A (vabs u) (vabs w)) (N (vabs (vadd u (vneg w))))) := by
  have t := vabs_add u (vneg w)
  rw [vabs_vneg w] at t
  exact t

/-- **Z(u - w) <= Z_u + Z_w.** -/
theorem zm_sub (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (u w : K3 → V) :
    ratPos.nn (A (A (Zm R h nu u) (Zm R h nu w)) (N (Zm R h nu (fun q => vadd (u q) (vneg (w q)))))) := by
  have hX := lsum_le_mem (fun q => A (vabs (u q)) (vabs (w q))) (fun q => vabs (vadd (u q) (vneg (w q)))) (box R)
    (fun q _ => vabs_sub (u q) (w q))
  rw [LsumPerm.lsum_add (fun q => vabs (u q)) (fun q => vabs (w q)) (box R)] at hX
  have hD := lsum_le_mem (fun q => A (M (k2 q) (vabs (u q))) (M (k2 q) (vabs (w q))))
    (fun q => M (k2 q) (vabs (vadd (u q) (vneg (w q))))) (box R)
    (fun q _ => nn_eq _ (M (k2 q) (A (A (vabs (u q)) (vabs (w q))) (N (vabs (vadd (u q) (vneg (w q))))))) (by
        generalize vabs (u q) = x
        generalize vabs (w q) = y
        generalize vabs (vadd (u q) (vneg (w q))) = s
        generalize k2 q = k
        lib_ring) (ratPos.nn_mul _ _ (GridCoer.k2_nn q) (vabs_sub (u q) (w q))))
  rw [LsumPerm.lsum_add (fun q => M (k2 q) (vabs (u q))) (fun q => M (k2 q) (vabs (w q))) (box R)] at hD
  have hc : ratPos.nn (M h (M nu GalerkinCN.halfQ)) := ratPos.nn_mul _ _ hh (ratPos.nn_mul _ _ hnu hf_nn)
  show ratPos.nn (A (A (A (wX R u) (M (M h (M nu GalerkinCN.halfQ)) (wD R u)))
    (A (wX R w) (M (M h (M nu GalerkinCN.halfQ)) (wD R w))))
    (N (A (wX R (fun q => vadd (u q) (vneg (w q)))) (M (M h (M nu GalerkinCN.halfQ)) (wD R (fun q => vadd (u q) (vneg (w q))))))))
  exact nn_eq _ (A (A (A (wX R u) (wX R w)) (N (wX R (fun q => vadd (u q) (vneg (w q))))))
      (M (M h (M nu GalerkinCN.halfQ)) (A (A (wD R u) (wD R w)) (N (wD R (fun q => vadd (u q) (vneg (w q))))))))
    (by
      show _ = A (A (A (lsumK (fun q => vabs (u q)) (box R)) (lsumK (fun q => vabs (w q)) (box R)))
          (N (lsumK (fun q => vabs (vadd (u q) (vneg (w q)))) (box R))))
        (M (M h (M nu GalerkinCN.halfQ)) (A (A (lsumK (fun q => M (k2 q) (vabs (u q))) (box R))
          (lsumK (fun q => M (k2 q) (vabs (w q))) (box R)))
          (N (lsumK (fun q => M (k2 q) (vabs (vadd (u q) (vneg (w q))))) (box R)))))
      show A (A (A (lsumK (fun q => vabs (u q)) (box R)) (M (M h (M nu GalerkinCN.halfQ)) (lsumK (fun q => M (k2 q) (vabs (u q))) (box R))))
          (A (lsumK (fun q => vabs (w q)) (box R)) (M (M h (M nu GalerkinCN.halfQ)) (lsumK (fun q => M (k2 q) (vabs (w q))) (box R)))))
          (N (A (lsumK (fun q => vabs (vadd (u q) (vneg (w q)))) (box R))
            (M (M h (M nu GalerkinCN.halfQ)) (lsumK (fun q => M (k2 q) (vabs (vadd (u q) (vneg (w q))))) (box R))))) = _
      generalize lsumK (fun q => vabs (u q)) (box R) = X1
      generalize lsumK (fun q => vabs (w q)) (box R) = X2
      generalize lsumK (fun q => vabs (vadd (u q) (vneg (w q)))) (box R) = X3
      generalize lsumK (fun q => M (k2 q) (vabs (u q))) (box R) = D1
      generalize lsumK (fun q => M (k2 q) (vabs (w q))) (box R) = D2
      generalize lsumK (fun q => M (k2 q) (vabs (vadd (u q) (vneg (w q))))) (box R) = D3
      generalize M h (M nu GalerkinCN.halfQ) = c
      lib_ring)
    (ratPos.nn_add _ _ hX (ratPos.nn_mul _ _ hc hD))

/-- **ns/MidStep.mid_step with the depth J given: 2^J h^2 >= 2 Z(b_1 - b_0) gives the h^4 step.** -/
theorem step_J (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu)
    (hz : M nu GalerkinCN.halfQ ≠ zeroQ)
    (a : K3 → V) (ha : ∀ q, inBox R q = false → a q = vz)
    (hsmall : ratPos.nn (A (M nu GalerkinCN.halfQ) (N (M c48
      (A (A (Zm R h nu a) (Zm R h nu a)) (A (Zm R h nu a) (Zm R h nu a)))))))
    (J : Nat) (hJ : ratPos.nn (A (M (HalveSeq.tw J) (M h h)) (N (A (Zm R h nu (eM R h nu a 0)) (Zm R h nu (eM R h nu a 0)))))) :
    Open.NS.CNStepE R nu h (Open.NS.pow4 h) a (midIt R h nu a (J + 1)) := by
  refine ⟨it_supp R h nu a ha (J + 1), ?_⟩
  apply QLe.le_of_nn_sub
  have hr : ratPos.nn (A (Zm R h nu (eM R h nu a 0))
      (N (M (A (HalveSeq.tw J) (HalveSeq.tw J))
        (WienerRun.wn R (fun k => Open.NS.cnRes R nu h a (midIt R h nu a (J + 1)) k))))) :=
    MidRes.res_halve R h nu hh hnu hz a ha hsmall J
  have hs : ratPos.nn (A (M (WienerRun.wn R (fun k => Open.NS.cnRes R nu h a (midIt R h nu a (J + 1)) k))
      (WienerRun.wn R (fun k => Open.NS.cnRes R nu h a (midIt R h nu a (J + 1)) k)))
      (N (qsum (box R) (fun k => vnorm2 (Open.NS.cnRes R nu h a (midIt R h nu a (J + 1)) k))))) :=
    ResSq.res_sq R (fun k => Open.NS.cnRes R nu h a (midIt R h nu a (J + 1)) k)
  have hW : ratPos.nn (WienerRun.wn R (fun k => Open.NS.cnRes R nu h a (midIt R h nu a (J + 1)) k)) :=
    ResSq.lsum_nn (fun k => vabs (Open.NS.cnRes R nu h a (midIt R h nu a (J + 1)) k)) (fun k => vabs_nn _) (box R)
  have ht := HalveSeq.tw_nn J
  have hH : ratPos.nn (M h h) := ratPos.nn_mul _ _ hh hh
  show ratPos.nn (A (M (M h h) (M h h))
    (N (qsum (box R) (fun k => vnorm2 (Open.NS.cnRes R nu h a (midIt R h nu a (J + 1)) k)))))
  generalize qsum (box R) (fun k => vnorm2 (Open.NS.cnRes R nu h a (midIt R h nu a (J + 1)) k)) = S at hs ⊢
  generalize WienerRun.wn R (fun k => Open.NS.cnRes R nu h a (midIt R h nu a (J + 1)) k) = W at hr hs hW
  generalize Zm R h nu (eM R h nu a 0) = Z0 at hJ hr
  have tne := MidStep.tw_ne J
  generalize HalveSeq.tw J = t at hJ hr ht tne
  generalize M h h = H at hJ hH ⊢
  have c1 : ratPos.nn (A H (N (A (A W W) (A W W)))) := by
    apply PicardSize.nn_cancel t _ ht tne
    exact CxBd.nn_eq _ (A (A (M t H) (N (A Z0 Z0))) (A (A Z0 (N (M (A t t) W))) (A Z0 (N (M (A t t) W)))))
      (by lib_ring) (ratPos.nn_add _ _ hJ (ratPos.nn_add _ _ hr hr))
  exact CxBd.nn_eq _ (A (M (A (A H (N (A (A W W) (A W W)))) (A (A W W) W)) (A H W)) (A (M W W) (N S))) (by lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_mul _ _ (ratPos.nn_add _ _ c1 (ratPos.nn_add _ _ (ratPos.nn_add _ _ hW hW) hW))
      (ratPos.nn_add _ _ hH hW)) hs)

/-- **Every step t < T of the midpoint run is a Crank-Nicolson step with squared residual at most h^4.** -/
theorem run_res (R : Nat) (h nu B : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (hz : M nu GalerkinCN.halfQ ≠ zeroQ)
    (J T : Nat) (a0 : K3 → V) (ha0 : ∀ q, inBox R q = false → a0 q = vz)
    (hB : ratPos.nn (A B (N (A (Zm R h nu a0) (M (castN ratR T) (M h h))))))
    (hBnu : ratPos.nn (A (M nu GalerkinCN.halfQ) (N (M c48 (A (A B B) (A B B))))))
    (hJ : ratPos.nn (A (M (HalveSeq.tw J) (M (M nu GalerkinCN.halfQ) (M h h)))
      (N (A (M c48 (M B B)) (M c48 (M B B))))))
    (hJ6 : ratPos.nn (A (M (HalveSeq.tw J) (M h h)) (N (A (A (A B B) (A B B)) (A B B))))) :
    ∀ t, t < T → Open.NS.CNStepE R nu h (Open.NS.pow4 h) (MidRun.midRun R h nu J a0 t) (MidRun.midRun R h nu J a0 (t + 1)) := by
  intro t htT
  have ht' : t ≤ T := Nat.le_of_lt htT
  have ih := MidRun.run_mid R h nu B hh hnu hz J T a0 ha0 hB hBnu hJ t ht'
  have ⟨j, hj⟩ := NegKernel.le_ex ht'
  have c := PicardRun.cmul_le (M h h) (ratPos.nn_mul _ _ hh hh) t j
  rw [← hj] at c
  have hZB : ratPos.nn (A B (N (Zm R h nu (MidRun.midRun R h nu J a0 t)))) :=
    ShiftSum.nn_eq _ (A (A (A B (N (A (Zm R h nu a0) (M (castN ratR T) (M h h)))))
        (A (M (castN ratR T) (M h h)) (N (M (castN ratR t) (M h h)))))
        (A (A (Zm R h nu a0) (M (castN ratR t) (M h h))) (N (Zm R h nu (MidRun.midRun R h nu J a0 t))))) (by
      generalize Zm R h nu (MidRun.midRun R h nu J a0 t) = Zt
      generalize Zm R h nu a0 = Z0
      generalize castN ratR T = cT
      generalize castN ratR t = ct
      lib_ring)
      (ratPos.nn_add _ _ (ratPos.nn_add _ _ hB c) ih)
  have hsupp := MidRun.run_supp R h nu J a0 ha0 t
  show Open.NS.CNStepE R nu h (Open.NS.pow4 h) (MidRun.midRun R h nu J a0 t)
    (midIt R h nu (MidRun.midRun R h nu J a0 t) (J + 1))
  generalize MidRun.midRun R h nu J a0 t = a at hZB hsupp ⊢
  have hC : ratPos.nn c48 := c48_nn'
  have hZ := Zm_nn R h nu hh hnu a
  have hBn : ratPos.nn B := ShiftSum.nn_eq _ (A (A B (N (Zm R h nu a))) (Zm R h nu a)) (by
      generalize Zm R h nu a = Z
      lib_ring) (ratPos.nn_add _ _ hZB hZ)
  have hsmall : ratPos.nn (A (M nu GalerkinCN.halfQ) (N (M c48
      (A (A (Zm R h nu a) (Zm R h nu a)) (A (Zm R h nu a) (Zm R h nu a)))))) :=
    ShiftSum.nn_eq _ (A (A (M nu GalerkinCN.halfQ) (N (M c48 (A (A B B) (A B B)))))
        (M c48 (A (A (A B (N (Zm R h nu a))) (A B (N (Zm R h nu a))))
          (A (A B (N (Zm R h nu a))) (A B (N (Zm R h nu a))))))) (by
      generalize Zm R h nu a = Z
      generalize c48 = C
      generalize M nu GalerkinCN.halfQ = n2
      lib_ring)
      (ratPos.nn_add _ _ hBnu (ratPos.nn_mul _ _ hC
        (ratPos.nn_add _ _ (ratPos.nn_add _ _ hZB hZB) (ratPos.nn_add _ _ hZB hZB))))
  have hb1 := ball R h nu hh hnu hz a hsupp hsmall 1
  have hsub := zm_sub R h nu hh hnu (midIt R h nu a 1) (midIt R h nu a 0)
  have hJ' : ratPos.nn (A (M (HalveSeq.tw J) (M h h)) (N (A (Zm R h nu (eM R h nu a 0)) (Zm R h nu (eM R h nu a 0))))) := by
    show ratPos.nn (A (M (HalveSeq.tw J) (M h h))
      (N (A (Zm R h nu (fun q => vadd (midIt R h nu a 1 q) (vneg (midIt R h nu a 0 q))))
        (Zm R h nu (fun q => vadd (midIt R h nu a 1 q) (vneg (midIt R h nu a 0 q)))))))
    have e0 : midIt R h nu a 0 = a := rfl
    rw [e0] at hsub ⊢
    generalize Zm R h nu (fun q => vadd (midIt R h nu a 1 q) (vneg (a q))) = E at hsub ⊢
    generalize Zm R h nu (midIt R h nu a 1) = Z1 at hsub hb1
    generalize Zm R h nu a = Z at hsub hb1 hZB hZ
    generalize M (HalveSeq.tw J) (M h h) = P at hJ6 ⊢
    exact ShiftSum.nn_eq _ (A (A (A P (N (A (A (A B B) (A B B)) (A B B))))
        (A (A (A (A Z Z) (N Z1)) (A (A Z Z) (N Z1))) (A (A (A Z1 Z) (N E)) (A (A Z1 Z) (N E)))))
        (A (A (A (A B (N Z)) (A B (N Z))) (A (A B (N Z)) (A B (N Z)))) (A (A B (N Z)) (A B (N Z))))) (by lib_ring)
      (ratPos.nn_add _ _ (ratPos.nn_add _ _ hJ6
        (ratPos.nn_add _ _ (ratPos.nn_add _ _ hb1 hb1) (ratPos.nn_add _ _ hsub hsub)))
        (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ hZB hZB) (ratPos.nn_add _ _ hZB hZB))
          (ratPos.nn_add _ _ hZB hZB)))
  exact step_J R h nu hh hnu hz a hsupp hsmall J hJ'

end MidRunRes

#print axioms MidRunRes.abs_m1
#print axioms MidRunRes.vabs_vneg
#print axioms MidRunRes.vabs_sub
#print axioms MidRunRes.zm_sub
#print axioms MidRunRes.step_J
#print axioms MidRunRes.run_res

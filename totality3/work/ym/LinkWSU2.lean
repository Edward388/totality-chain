/-
  ym/LinkWSU2 — T45, UV2 step (b): the integrals of the peaked link weight w^(2k), w = (1 + Re tr U / 2) / 2, for the Haar integral
  haarSU2 of SU(2).
    haar_ext     two polynomials that agree at every quaternion matrix have the same integral
    ev_w         w = hq (1 + x), 2 hq = 1, x = Re tr U / 2
    haar_w       ∫ w^n = hq^n ∫ (1+x)^n
    w_step       (2n+6) ∫ w^(n+1) = (2n+3) ∫ w^n
    w_gap        **∫ (w^n − w^(n+1)) = 3/(2n+6) ∫ w^n**
    w_low        **1 ≤ (n+1)² ∫ w^n**
  Lean 4 core only, no axioms.
-/
import ym.PeakSU2
import ym.LinkW

namespace LinkWSU2

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing Open.YangMillsC.AltFact LinkIntegral SU2Char LinkW PlaqAlg PlaqCert LinkTri PeakSU2

theorem haar_ext (p q : MP) (e : ∀ ρ, evP (fun v => evP ρ (quatSub v)) p = evP (fun v => evP ρ (quatSub v)) q) : haarSU2 p = haarSU2 q :=
  MPIdent.momP_peq _ _ (MPIdent.vl_subst MPIdent.vl_quat p) (MPIdent.vl_subst MPIdent.vl_quat q) (fun ρ => by
    rw [evP_subst, evP_subst]; exact e ρ)

/-- 1/2 -/
def hq : Q := ratR.mul (ki 2) (four ratR.one)

theorem n2 : nQ 2 = ratR.add ratR.one ratR.one := by
  rw [show nQ 2 = ratR.add (nQ 1) ratR.one from PlaqW.nQ_succ 1, show nQ 1 = ratR.add (nQ 0) ratR.one from PlaqW.nQ_succ 0]
  show ratR.add (ratR.add ratR.zero ratR.one) ratR.one = _
  lib_ring

theorem hq2 : ratR.add hq hq = ratR.one := by
  have a := ki_mul 2 (Nat.succ_pos 1)
  rw [n2] at a
  rw [← a]
  unfold hq four
  generalize ki 2 = k
  lib_ring

theorem ev_w (ρ : Nat → Q) : evP (fun v => evP ρ (quatSub v)) (w0 2) = ratR.mul hq (ratR.add ratR.one (ρ 0)) := by
  have t : evP (fun v => evP ρ (quatSub v)) (rtrM 2 (cmVar 2 0)) = ratR.add (ρ 0) (ρ 0) := by
    show evP (fun v => evP ρ (quatSub v)) (mpAdd (mpAdd [] (mpV 0)) (mpV 6)) = _
    rw [eA, eA, evP_V, evP_V]
    show ratR.add (ratR.add ratR.zero (evP ρ (mpV 0))) (evP ρ (mpV 0)) = _
    rw [evP_V]
    lib_ring
  unfold w0
  rw [eM, evP_C, eA, evP_C, eA, t, n2]
  unfold hq four
  generalize ki 2 = k
  generalize ρ 0 = x
  lib_ring

/-- **∫ w^n** -/
theorem haar_w (n : Nat) : haarSU2 (w0p 2 n) = ratR.mul (pwR ratR hq n) (haarSU2 (Fp n 0)) := by
  rw [haar_ext (w0p 2 n) (mpScale (pwR ratR hq n) [] (Fp n 0)) (fun ρ => by
    rw [ev_w0p, ev_w, HeatDec.pw_mul_pw, evP_scale, ev_F]
    show _ = ratR.mul (ratR.mul (pwR ratR hq n) ratR.one) (ratR.mul (pwR ratR (ratR.add ratR.one (evP ρ (mpV 0))) n) ratR.one)
    rw [evP_V]
    lib_ring)]
  exact HaarLin.haar_smul _ _

theorem w_step (n : Nat) : ratR.mul (qN (2 * n + 6)) (haarSU2 (w0p 2 (n + 1))) = ratR.mul (qN (2 * n + 3)) (haarSU2 (w0p 2 n)) := by
  have s := su2_step n
  have t := hq2
  rw [haar_w, haar_w, show 2 * n + 6 = (n + 3) + (n + 3) by lib_nat, qN_add]
  show ratR.mul _ (ratR.mul (ratR.mul (pwR ratR hq n) hq) _) = _
  generalize haarSU2 (Fp (n + 1) 0) = y at s ⊢
  generalize haarSU2 (Fp n 0) = x at s ⊢
  generalize qN (n + 3) = a at s ⊢
  generalize qN (2 * n + 3) = b at s ⊢
  generalize pwR ratR hq n = p
  generalize hq = u at t ⊢
  refine Eq.trans (b := ratR.mul (ratR.mul p (ratR.add u u)) (ratR.mul a y)) (by lib_ring) ?_
  rw [t, s]
  lib_ring

/-- the constant 3/(2n+6) -/
def cc (n : Nat) : Q := ratR.mul (qN 3) (invQ (qN (2 * n + 6)))

theorem cc_mul (n : Nat) : ratR.mul (qN (2 * n + 6)) (cc n) = qN 3 := by
  have i : ratR.mul (qN (2 * n + 6)) (invQ (qN (2 * n + 6))) = ratR.one := mul_invQ _ (qN_ne _)
  unfold cc
  generalize invQ (qN (2 * n + 6)) = v at i ⊢
  generalize qN (2 * n + 6) = a at i ⊢
  refine Eq.trans (b := ratR.mul (qN 3) (ratR.mul a v)) ?_ ?_
  · generalize qN 3 = z
    lib_ring
  · rw [i]
    generalize qN 3 = z
    lib_ring

/-- **∫ w^n (1 − w) = 3/(2n+6) ∫ w^n** -/
theorem w_gap (n : Nat) : haarSU2 (mpSub (w0p 2 n) (w0p 2 (n + 1))) = ratR.mul (cc n) (haarSU2 (w0p 2 n)) := by
  have s := w_step n
  have i : ratR.mul (qN (2 * n + 6)) (invQ (qN (2 * n + 6))) = ratR.one := mul_invQ _ (qN_ne _)
  have e : haarSU2 (mpSub (w0p 2 n) (w0p 2 (n + 1))) = ratR.add (haarSU2 (w0p 2 n)) (ratR.neg (haarSU2 (w0p 2 (n + 1)))) := by
    show haarSU2 (mpAdd (w0p 2 n) (mpScale (negQ oneQ) [] (w0p 2 (n + 1)))) = _
    rw [HaarLin.haar_add, HaarLin.haar_smul]
    show ratR.add _ (ratR.mul (ratR.neg ratR.one) _) = _
    lib_ring
  rw [e]
  unfold cc
  rw [show 2 * n + 6 = (2 * n + 3) + 3 from rfl, qN_add (2 * n + 3) 3] at s i ⊢
  generalize haarSU2 (w0p 2 (n + 1)) = y at s ⊢
  generalize haarSU2 (w0p 2 n) = x at s ⊢
  generalize invQ (ratR.add (qN (2 * n + 3)) (qN 3)) = v at i ⊢
  generalize qN (2 * n + 3) = b at s i ⊢
  generalize qN 3 = z at s i ⊢
  refine Eq.trans (b := ratR.mul (ratR.mul (ratR.add b z) v) (ratR.add x (ratR.neg y))) (by rw [i]; lib_ring) ?_
  refine Eq.trans (b := ratR.mul v (ratR.add (ratR.mul (ratR.add b z) x) (ratR.neg (ratR.mul (ratR.add b z) y)))) (by lib_ring) ?_
  rw [s]
  lib_ring

theorem hq_pow : ∀ n, ratR.mul (pwR ratR hq n) (qN (2 ^ n)) = ratR.one
  | 0 => by
    show ratR.mul ratR.one (qN (0 + 1)) = ratR.one
    rw [qN_succ, qN_zero]
    lib_ring
  | n + 1 => by
    have ih := hq_pow n
    have t := hq2
    show ratR.mul (ratR.mul (pwR ratR hq n) hq) (qN (2 ^ n * 2)) = ratR.one
    rw [show 2 ^ n * 2 = 2 ^ n + 2 ^ n by lib_nat, qN_add]
    generalize pwR ratR hq n = p at ih ⊢
    generalize qN (2 ^ n) = z at ih ⊢
    generalize hq = u at t ⊢
    refine Eq.trans (b := ratR.mul (ratR.mul p z) (ratR.add u u)) (by lib_ring) ?_
    rw [ih, t]
    lib_ring

theorem hq_nn : ratO.le ratR.zero hq := ratO.mul_nonneg _ _ (ki_nn 2 (Nat.succ_pos 1)) (four_nn _ one_nn)

/-- **∫ w^n is at least (n+1)^(−2)** -/
theorem w_low (n : Nat) : ratO.le ratR.one (ratR.mul (qN ((n + 1) * (n + 1))) (haarSU2 (w0p 2 n))) := by
  have a := ratO.mul_le_mul_right _ _ _ (su2_low n) (ExpProdTail.pw_nn ratR ratO hq hq_nn one_nn n)
  have b := hq_pow n
  rw [haar_w]
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (ratO.le_trans _ _ _ a (R2aAbs.leq ratR ratO _ _ ?_))
  · rw [← b]
    generalize pwR ratR hq n = p
    generalize qN (2 ^ n) = z
    lib_ring
  · generalize pwR ratR hq n = p
    generalize qN ((n + 1) * (n + 1)) = z
    generalize haarSU2 (Fp n 0) = x
    lib_ring

end LinkWSU2

#print axioms LinkWSU2.haar_ext
#print axioms LinkWSU2.ev_w
#print axioms LinkWSU2.haar_w
#print axioms LinkWSU2.w_step
#print axioms LinkWSU2.w_gap
#print axioms LinkWSU2.w_low

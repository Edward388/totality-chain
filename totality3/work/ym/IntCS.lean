/-
  ym/IntCS — T45, CL1-b3, step 4b, route 3: the Cauchy–Schwarz inequality for the product Haar integral of SU(2), and the even and odd
  sector of an exchange of two functions.
    quad        d² a + d c x + c² b ≥ 0 for all rational c, d implies x² ≤ 4 a b
    int_cs      **(∫ F H)² ≤ ∫ F² · ∫ H²**
    sec_nn      ∫ F² = ∫ H² implies ∫ F H ≤ ∫ F² and −∫ F H ≤ ∫ F²
    sec_cs      **the same inequality in each sector**: with s = ±1 and E_s(F, F') = ∫ (F + s F^c)(F' + s F'^c),
                E_s(F, F')² ≤ E_s(F, F) E_s(F', F')
  Use: if K_n(x, y) is a symmetric transfer kernel over n time steps, then Z(n+m) = ∫ K_n K_m, so Z(n+m)² ≤ Z(2n) Z(2m), and with
  F^c the kernel with the centre flux inserted the two sectors are A_n and B_n of ym/FluxSpec.  The kernels are not constructed here.
  Lean 4 core only, no axioms.
-/
import ym.LinkOut

namespace IntCS

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos

/-! ## the discriminant -/

theorem quad (a b x : Q) (ha : ratO.le ratR.zero a) (hb : ratO.le ratR.zero b)
    (h : ∀ d c : Q, ratO.le ratR.zero (ratR.add (ratR.add (ratR.mul (ratR.mul d d) a) (ratR.mul (ratR.mul d c) x)) (ratR.mul (ratR.mul c c) b))) :
    ratO.le ratR.zero (ratR.add (ratR.mul (ratR.add (ratR.add a a) (ratR.add a a)) b) (ratR.neg (ratR.mul x x))) := by
  cases LibSqrtLip.decQ b ratR.zero with
  | isFalse hb0 =>
    apply B2Box.nn_cancel ratR ratO b _ ⟨hb, hb0⟩
    refine ratO.le_trans _ _ _ (h (ratR.add b b) (ratR.neg x)) (R2aAbs.leq ratR ratO _ _ ?_)
    lib_ring
  | isTrue hb0 =>
    cases LibSqrtLip.decQ a ratR.zero with
    | isFalse ha0 =>
      apply B2Box.nn_cancel ratR ratO a _ ⟨ha, ha0⟩
      refine ratO.le_trans _ _ _ (h (ratR.neg x) (ratR.add a a)) (R2aAbs.leq ratR ratO _ _ ?_)
      lib_ring
    | isTrue ha0 =>
      have k := h ratR.one (ratR.neg x)
      rw [ha0, hb0] at k ⊢
      refine ratO.le_trans _ _ _ k (R2aAbs.leq ratR ratO _ _ ?_)
      lib_ring

theorem half4 (a b x : Q) (h : ratO.le ratR.zero (ratR.add (ratR.mul (ratR.add (ratR.add a a) (ratR.add a a)) b) (ratR.neg (ratR.mul (ratR.add x x) (ratR.add x x))))) :
    ratO.le (ratR.mul x x) (ratR.mul a b) := by
  apply UVRec.of_sub ratR ratO
  refine B2Box.nn_cancel ratR ratO _ _ (ActLog.cN_pos 4 (Nat.succ_pos 3)) (ratO.le_trans _ _ _ h (R2aAbs.leq ratR ratO _ _ ?_))
  show _ = ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero)))) _
  lib_ring

/-! ## the integral -/

/-- d F + c H -/
def lin (d c : Q) (F H : MP) : MP := mpAdd (mpScale d [] F) (mpScale c [] H)

theorem ev_lin (d c : Q) (F H : MP) (z : List (Nat → Q)) : evC SU2.N (lin d c F H) z = ratR.add (ratR.mul d (evC SU2.N F z)) (ratR.mul c (evC SU2.N H z)) := by
  unfold lin
  rw [HaarGenE.evC_add SU2, HaarGenE.evC_scale0 SU2, HaarGenE.evC_scale0 SU2]

theorem int_sq (n : Nat) (F : MP) : ratO.le ratR.zero (integN SU2 haarSU2 n (mpMul F F)) :=
  int_pos n _ (fun c _ _ => by
    rw [evC_mul SU2]
    exact SphPos.sq0 _)

/-- the integral of a product of two combinations -/
theorem int_lin (n : Nat) (d c d' c' : Q) (F H F' H' : MP) : integN SU2 haarSU2 n (mpMul (lin d c F H) (lin d' c' F' H')) =
    ratR.add (ratR.add (ratR.mul (ratR.mul d d') (integN SU2 haarSU2 n (mpMul F F'))) (ratR.mul (ratR.mul d c') (integN SU2 haarSU2 n (mpMul F H'))))
      (ratR.add (ratR.mul (ratR.mul c d') (integN SU2 haarSU2 n (mpMul H F'))) (ratR.mul (ratR.mul c c') (integN SU2 haarSU2 n (mpMul H H')))) := by
  rw [LinkOut.int_eq n _ (mpAdd (mpAdd (mpScale (ratR.mul d d') [] (mpMul F F')) (mpScale (ratR.mul d c') [] (mpMul F H')))
    (mpAdd (mpScale (ratR.mul c d') [] (mpMul H F')) (mpScale (ratR.mul c c') [] (mpMul H H')))) (fun z _ _ => by
      rw [evC_mul SU2, ev_lin, ev_lin, HaarGenE.evC_add SU2, HaarGenE.evC_add SU2, HaarGenE.evC_add SU2, HaarGenE.evC_scale0 SU2, HaarGenE.evC_scale0 SU2,
        HaarGenE.evC_scale0 SU2, HaarGenE.evC_scale0 SU2, evC_mul SU2, evC_mul SU2, evC_mul SU2, evC_mul SU2]
      generalize evC SU2.N F z = f
      generalize evC SU2.N H z = h
      generalize evC SU2.N F' z = f'
      generalize evC SU2.N H' z = h'
      show ratR.mul _ _ = ratR.add (ratR.add (ratR.mul _ (ratR.mul f f')) (ratR.mul _ (ratR.mul f h'))) (ratR.add (ratR.mul _ (ratR.mul h f')) (ratR.mul _ (ratR.mul h h')))
      lib_ring), HaarGenS.integN_app, HaarGenS.integN_app, HaarGenS.integN_app, HaarGenS.integN_scale, HaarGenS.integN_scale, HaarGenS.integN_scale, HaarGenS.integN_scale]
  rfl

theorem int_comm (n : Nat) (F H : MP) : integN SU2 haarSU2 n (mpMul H F) = integN SU2 haarSU2 n (mpMul F H) :=
  LinkOut.int_eq n _ _ (fun z _ _ => by
    rw [evC_mul SU2, evC_mul SU2]
    exact ratR.mul_comm _ _)

/-- **Cauchy–Schwarz** -/
theorem int_cs (n : Nat) (F H : MP) : ratO.le (ratR.mul (integN SU2 haarSU2 n (mpMul F H)) (integN SU2 haarSU2 n (mpMul F H)))
    (ratR.mul (integN SU2 haarSU2 n (mpMul F F)) (integN SU2 haarSU2 n (mpMul H H))) := by
  apply half4
  refine quad _ _ _ (int_sq n F) (int_sq n H) (fun d c => ?_)
  refine ratO.le_trans _ _ _ (int_sq n (lin d c F H)) (R2aAbs.leq ratR ratO _ _ ?_)
  rw [int_lin, int_comm n F H]
  generalize integN SU2 haarSU2 n (mpMul F F) = a
  generalize integN SU2 haarSU2 n (mpMul H H) = b
  generalize integN SU2 haarSU2 n (mpMul F H) = x
  lib_ring

/-- **the two sectors are nonnegative** -/
theorem sec_nn (n : Nat) (F H : MP) (e : integN SU2 haarSU2 n (mpMul H H) = integN SU2 haarSU2 n (mpMul F F)) :
    ratO.le (integN SU2 haarSU2 n (mpMul F H)) (integN SU2 haarSU2 n (mpMul F F)) ∧
      ratO.le (ratR.neg (integN SU2 haarSU2 n (mpMul F H))) (integN SU2 haarSU2 n (mpMul F F)) := by
  have p := int_sq n (lin ratR.one ratR.one F H)
  have m := int_sq n (lin ratR.one (ratR.neg ratR.one) F H)
  rw [int_lin, int_comm n F H, e] at p m
  generalize integN SU2 haarSU2 n (mpMul F F) = a at *
  generalize integN SU2 haarSU2 n (mpMul F H) = x at *
  constructor
  · apply UVRec.of_sub ratR ratO
    refine B2Box.nn_cancel ratR ratO _ _ (ActLog.cN_pos 2 (Nat.succ_pos 1)) (ratO.le_trans _ _ _ m (R2aAbs.leq ratR ratO _ _ ?_))
    show _ = ratR.mul (ratR.add ratR.one (ratR.add ratR.one ratR.zero)) _
    lib_ring
  · apply UVRec.of_sub ratR ratO
    refine B2Box.nn_cancel ratR ratO _ _ (ActLog.cN_pos 2 (Nat.succ_pos 1)) (ratO.le_trans _ _ _ p (R2aAbs.leq ratR ratO _ _ ?_))
    show _ = ratR.mul (ratR.add ratR.one (ratR.add ratR.one ratR.zero)) _
    lib_ring

/-- the sector form E_s(F, F'), Fc and Fc' the functions with the flux inserted -/
def Es (n : Nat) (s : Q) (F Fc F' Fc' : MP) : Q := integN SU2 haarSU2 n (mpMul (lin ratR.one s F Fc) (lin ratR.one s F' Fc'))

/-- **Cauchy–Schwarz in each sector** -/
theorem sec_cs (n : Nat) (s : Q) (F Fc F' Fc' : MP) :
    ratO.le (ratR.mul (Es n s F Fc F' Fc') (Es n s F Fc F' Fc')) (ratR.mul (Es n s F Fc F Fc) (Es n s F' Fc' F' Fc')) :=
  int_cs n (lin ratR.one s F Fc) (lin ratR.one s F' Fc')

end IntCS

#print axioms IntCS.quad
#print axioms IntCS.int_cs
#print axioms IntCS.sec_nn
#print axioms IntCS.sec_cs

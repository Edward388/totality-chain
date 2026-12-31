/-
  ym/ErrNum — T45, CL1-b3 (Band0, region of BandP, step 47m-15fd): **the errors of a plaquette by one product, and the two conditions on them**.
    et_b    the error for the upper bound is at most 144 t σ, for 0 ≤ t ≤ σ
    ee_b    the error for the lower bound is at most 10500 r³, for 0 ≤ s ≤ r and 420 r ≤ 1
    cube    the numbers y^a z^b with the coupling: λ y^721 z^12 ≤ 1
    box2    **the condition of the doubled box in ym/LatWt.lat**: λ P ee(y^241 z^4, 2 y^251 z^4) ≤ 1
    box1    **the condition of the first box**: the number er is at most 1 + 1, with t = y^250 z^4 and σ = y^176 z^3
  BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.MonNum
import ym.CurvUp

namespace ErrNum

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (of_cert)
open SU2Char (cN)
open LinkNear (mn an sb)
open RatPow (o1)
open GridIt (mm)
open PeakSum (cn)
open OneRat (cm)
open StpPick (c2e)
open MonNum (m m_mul nn mono)
open CurvUp (et)

theorem c4e : cN ratR 4 = ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one) := by rw [show (4 : Nat) = 2 * 2 from rfl, cm, c2e]
theorem c16e : cN ratR 16 = ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) := by rw [show (16 : Nat) = 4 * 4 from rfl, cm, c4e]
theorem c5e : cN ratR 5 = ratR.add (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) ratR.one := by
  rw [show (5 : Nat) = 4 + 1 from rfl, SU2Char.cN_add, c4e]
  show ratR.add _ (ratR.add ratR.one ratR.zero) = _
  lib_ring
theorem c3e : cN ratR 3 = ratR.add (ratR.add ratR.one ratR.one) ratR.one := by
  rw [show (3 : Nat) = 2 + 1 from rfl, SU2Char.cN_add, c2e]
  show ratR.add _ (ratR.add ratR.one ratR.zero) = _
  lib_ring
theorem c9e : cN ratR 9 = ratR.mul (ratR.add (ratR.add ratR.one ratR.one) ratR.one) (ratR.add (ratR.add ratR.one ratR.one) ratR.one) := by rw [show (9 : Nat) = 3 * 3 from rfl, cm, c3e]

/-- half of an inequality -/
theorem hv (a b : Q) (h : ratO.le (ratR.add a a) (ratR.add b b)) : ratO.le a b := by
  obtain ⟨e, e0⟩ := RatPick.inv 2 (by decide)
  rw [c2e] at e e0
  have w := mn e0 (sb h)
  generalize LibRat.invQ (ratR.add ratR.one ratR.one) = q at e w
  refine of_cert ratR ratO _ _ _ w ?_
  refine Eq.trans (b := ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) q) (ratR.add b (ratR.neg a))) (by rw [e, ratR.one_mul]) ?_
  lib_ring

/-- **the error for the upper bound** -/
theorem et_b (t s : Q) (t0 : ratO.le ratR.zero t) (h : ratO.le t s) : ratO.le (et t s) (ratR.mul (cN ratR 144) (ratR.mul t s)) := by
  have g := mn t0 (sb h)
  have k := mn (cn 72) g
  have e : cN ratR 72 = ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one))) (cN ratR 9) := by rw [show (72 : Nat) = 2 * (2 * 2) * 9 from rfl, cm, cm, cm, c2e]
  rw [e, c9e] at k
  rw [show (144 : Nat) = 16 * 9 from rfl, cm, c16e, c9e]
  have x := mn t0 (ratO.le_trans _ _ _ t0 h)
  refine of_cert ratR ratO _ _ _ (an k (an (an (an x x) (an x x)) (an (an x x) (an x x)))) ?_
  unfold et BaseCrv.ec BaseCrv.e8 BaseCrv.s4 PlaqBack.e1 FixBase.f4 BoxNear.sc BoxNear.sd
  rw [c16e, c4e]
  lib_ring

/-- **the error for the lower bound** -/
theorem ee_b (r s : Q) (s0 : ratO.le ratR.zero s) (h : ratO.le s r) (r1 : ratO.le (ratR.mul (cN ratR 420) r) ratR.one) : ratO.le (BoxNear.ee ratR r s) (ratR.mul (cN ratR 10500) (ratR.mul (ratR.mul r r) r)) := by
  have r0 := ratO.le_trans _ _ _ s0 h
  have rr := mn r0 r0
  have h1 : ratO.le r ratR.one := by
    refine ratO.le_trans _ _ _ ?_ r1
    have a := GridIt.mm ratR.one (cN ratR 420) r r o1 r0 (RatPick.one_c (by decide)) (ratO.le_refl _)
    rw [ratR.one_mul] at a
    exact a
  have b1 : ratO.le (BoxNear.sb ratR r s) (ratR.mul (cN ratR 5) r) := by
    rw [c5e]
    unfold BoxNear.sb
    exact of_cert ratR ratO _ _ _ (an (sb h) (an (mn r0 (sb (ratO.le_trans _ _ _ h h1))) (mn r0 (sb (ratO.le_trans _ _ _ h h1))))) (by lib_ring)
  have b0 : ratO.le ratR.zero (BoxNear.sb ratR r s) := an (an (an r0 r0) s0) (mn (an r0 r0) s0)
  have c1 : ratO.le (BoxNear.sc ratR r s) (ratR.mul (cN ratR 5) (ratR.mul r r)) := by
    rw [c5e]
    unfold BoxNear.sc
    exact of_cert ratR ratO _ _ _ (an (an (mn r0 (sb h)) (mn r0 (sb h))) (an (mn r0 (sb h)) (mn s0 (sb h)))) (by lib_ring)
  have c0 : ratO.le ratR.zero (BoxNear.sc ratR r s) := an (an (mn (an r0 r0) s0) (an rr rr)) (mn s0 s0)
  have d1 : ratO.le (BoxNear.sd ratR r s) (ratR.mul (cN ratR 3) r) := by
    rw [c3e]
    unfold BoxNear.sd
    exact of_cert ratR ratO _ _ _ (sb h) (by lib_ring)
  have d0 : ratO.le ratR.zero (BoxNear.sd ratR r s) := an (an r0 r0) s0
  have bb := mm _ _ _ _ b0 (mn (cn 5) r0) b1 b1
  unfold BoxNear.ee
  generalize BoxNear.sb ratR r s = b at b1 b0 bb ⊢
  generalize BoxNear.sc ratR r s = c at c1 c0 ⊢
  generalize BoxNear.sd ratR r s = d at d1 d0 ⊢
  have e0 : ratO.le ratR.zero (ratR.add (PlaqBack.e1 ratR b ratR.zero) (FixBase.f4 ratR c)) := by
    unfold PlaqBack.e1 FixBase.f4
    exact an (an (mn (cn 16) (mn b0 b0)) (mn (mn (cn 4) b0) (ratO.le_refl _))) (an (an (an c0 c0) c0) c0)
  have e1 : ratO.le (ratR.add (PlaqBack.e1 ratR b ratR.zero) (FixBase.f4 ratR c)) (ratR.mul (cN ratR 420) (ratR.mul r r)) := by
    rw [show (420 : Nat) = 16 * (5 * 5) + 4 * 5 from rfl, SU2Char.cN_add, cm, cm, cm]
    unfold PlaqBack.e1 FixBase.f4
    rw [c4e]
    refine of_cert ratR ratO _ _ _ (an (mn (cn 16) (sb bb)) (an (an (sb c1) (sb c1)) (an (sb c1) (sb c1)))) ?_
    generalize cN ratR 16 = k
    generalize cN ratR 5 = k'
    lib_ring
  have g0 : ratO.le ratR.zero (ratR.add (ratR.add (ratR.add (FixBase.f4 ratR d) ratR.zero) (ratR.add (FixBase.f4 ratR d) ratR.zero)) (ratR.add (PlaqBack.e1 ratR b ratR.zero) (FixBase.f4 ratR c))) := by
    have f0 : ratO.le ratR.zero (FixBase.f4 ratR d) := an (an (an d0 d0) d0) d0
    exact an (an (an f0 (ratO.le_refl _)) (an f0 (ratO.le_refl _))) e0
  have g1 : ratO.le (ratR.add (ratR.add (ratR.add (FixBase.f4 ratR d) ratR.zero) (ratR.add (FixBase.f4 ratR d) ratR.zero)) (ratR.add (PlaqBack.e1 ratR b ratR.zero) (FixBase.f4 ratR c))) (ratR.mul (cN ratR 25) r) := by
    have q : ratO.le (ratR.mul (cN ratR 420) (ratR.mul r r)) r := by
      refine of_cert ratR ratO _ _ _ (mn r0 (sb r1)) ?_
      generalize cN ratR 420 = k
      lib_ring
    have q' := ratO.le_trans _ _ _ e1 q
    generalize ratR.add (PlaqBack.e1 ratR b ratR.zero) (FixBase.f4 ratR c) = e at q' ⊢
    rw [show (25 : Nat) = 2 * (2 * 2) * 3 + 1 from rfl, SU2Char.cN_add, cm, cm, cm, c2e]
    unfold FixBase.f4
    have w := mn (cn 1) r0
    have d4 := an (an (sb d1) (sb d1)) (an (sb d1) (sb d1))
    refine of_cert ratR ratO _ _ _ (an (an d4 d4) (sb q')) ?_
    show _ = _
    rw [show cN ratR 1 = ratR.add ratR.one ratR.zero from rfl]
    generalize cN ratR 3 = k
    lib_ring
  refine ratO.le_trans _ _ _ (mm _ _ _ _ g0 (mn (cn 420) rr) g1 e1) (R2aAbs.leq ratR ratO _ _ ?_)
  rw [show (10500 : Nat) = 25 * 420 from rfl, cm]
  generalize cN ratR 25 = k
  generalize cN ratR 420 = k'
  lib_ring

section
variable (y z : Q) (y0 : ratO.le ratR.zero y) (z0 : ratO.le ratR.zero z) (z1 : ratO.le z ratR.one) (yb : ratO.le (ratR.mul (cN ratR 65536) y) ratR.one)

include y0 yb in
theorem yk (k : Nat) (h : k ≤ 65536) : ratO.le (ratR.mul (cN ratR k) y) ratR.one :=
  ratO.le_trans _ _ _ (mm _ _ _ _ (cn k) y0 (RatPick.cmo h) (ratO.le_refl _)) yb

include y0 yb in
theorem y4 : ratO.le (ratR.add (ratR.add y y) (ratR.add y y)) ratR.one := by
  have h := yk y y0 yb 4 (by decide)
  rw [c4e] at h
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) h
  lib_ring

include y0 z0 yb in
/-- a constant is paid by a power of y -/
theorem pay (k : Nat) (h : k ≤ 65536) (a b : Nat) : ratO.le (ratR.mul (cN ratR k) (m y z (a + 1) b)) (m y z a b) := by
  refine of_cert ratR ratO _ _ _ (mn (nn y z y0 z0 a b) (sb (yk y y0 yb k h))) ?_
  rw [show m y z (a + 1) b = ratR.mul (ratR.mul (LinkIntegral.pwR ratR y a) y) (LinkIntegral.pwR ratR z b) from rfl]
  unfold m
  generalize LinkIntegral.pwR ratR y a = q
  generalize LinkIntegral.pwR ratR z b = r
  generalize cN ratR k = c
  lib_ring

variable (l P n : Q) (l0 : ratO.le ratR.zero l) (P0 : ratO.le ratR.zero P) (n0 : ratO.le ratR.zero n)
  (hl : ratO.le (ratR.mul l (m y z 721 12)) ratR.one) (hP : ratO.le (ratR.mul P y) ratR.one) (hn : ratO.le (ratR.mul n y) ratR.one)

include y0 z0 z1 yb l0 P0 hl hP in
/-- the coupling and one count -/
theorem cube (a b : Nat) : ratO.le (ratR.mul l (ratR.mul P (m y z (722 + a) (12 + b)))) ratR.one := by
  have h := mono y z y0 z0 z1 (y4 y y0 yb) 722 12 a b
  have m0 := nn y z y0 z0 721 12
  refine ratO.le_trans _ _ _ (ExpProdTail.mul_le_l ratR ratO _ l0 (ExpProdTail.mul_le_l ratR ratO _ P0 h)) ?_
  refine of_cert ratR ratO _ _ _ (an (sb hl) (mn (mn l0 m0) (sb hP))) ?_
  rw [show m y z 722 12 = ratR.mul (ratR.mul (LinkIntegral.pwR ratR y 721) y) (LinkIntegral.pwR ratR z 12) from rfl]
  unfold m
  generalize LinkIntegral.pwR ratR y 721 = q
  generalize LinkIntegral.pwR ratR z 12 = r
  lib_ring

include y0 z0 z1 yb l0 P0 hl hP in
/-- **the condition of the doubled box** -/
theorem box2 : ratO.le (ratR.mul l (ratR.mul P (BoxNear.ee ratR (m y z 241 4) (ratR.add (m y z 251 4) (m y z 251 4))))) ratR.one := by
  have h4 := y4 y y0 yb
  have s0 := nn y z y0 z0 251 4
  have hs : ratO.le (ratR.add (m y z 251 4) (m y z 251 4)) (m y z 241 4) := by
    have a := MonNum.four y z y0 z0 z1 h4 241 4 9 0
    change ratO.le (ratR.add (ratR.add (m y z 251 4) (m y z 251 4)) (ratR.add (m y z 251 4) (m y z 251 4))) (m y z 241 4) at a
    generalize m y z 251 4 = q at a s0 ⊢
    exact of_cert ratR ratO _ _ _ (an (sb a) (an s0 s0)) (by lib_ring)
  have r1 : ratO.le (ratR.mul (cN ratR 420) (m y z 241 4)) ratR.one := by
    refine ratO.le_trans _ _ _ (pay y z y0 z0 yb 420 (by decide) 240 4) ?_
    have b := mono y z y0 z0 z1 h4 0 0 240 4
    refine ratO.le_trans _ _ _ b (R2aAbs.leq ratR ratO _ _ ?_)
    show ratR.mul ratR.one ratR.one = ratR.one
    lib_ring
  have b := ee_b (m y z 241 4) _ (an s0 s0) hs r1
  rw [m_mul, m_mul] at b
  change ratO.le _ (ratR.mul (cN ratR 10500) (m y z 723 12)) at b
  have b' := ratO.le_trans _ _ _ b (pay y z y0 z0 yb 10500 (by decide) 722 12)
  exact ratO.le_trans _ _ _ (ExpProdTail.mul_le_l ratR ratO _ l0 (ExpProdTail.mul_le_l ratR ratO _ P0 b')) (cube y z y0 z0 z1 yb l P l0 P0 hl hP 0 0)

include y0 z0 z1 yb l0 P0 n0 hl hP hn in
/-- **the condition of the first box** -/
theorem box1 (κ κ' Sa S0 μ : Q) (κ0' : ratO.le ratR.zero κ') (hk : ratO.le (ratR.mul (ratR.add ratR.one κ') (m y z 4 0)) ratR.one) (hS : S0 = ratR.mul l Sa) (h1 : ratO.le (ratR.mul κ S0) ratR.one)
    (μ0 : ratO.le ratR.zero μ) (hμ : ratO.le μ (m y z 223 4)) :
    ratO.le (ratR.mul l (ratR.add (ratR.add (ratR.mul κ Sa) (ratR.mul P (ratR.mul (ratR.add ratR.one κ') (ratR.mul (et (m y z 250 4) (m y z 176 3)) (et (m y z 250 4) (m y z 176 3)))))) (ratR.mul μ (ratR.mul n (ratR.mul (m y z 250 4) (m y z 250 4))))))
      (ratR.add ratR.one ratR.one) := by
  have h4 := y4 y y0 yb
  have t0 := nn y z y0 z0 250 4
  have q0 := nn y z y0 z0 426 7
  have k1 : ratO.le ratR.zero (ratR.add ratR.one κ') := an o1 κ0'
  have a := et_b (m y z 250 4) (m y z 176 3) t0 (mono y z y0 z0 z1 h4 176 3 74 1)
  rw [m_mul] at a
  change ratO.le _ (ratR.mul (cN ratR 144) (m y z 426 7)) at a
  have a' := ratO.le_trans _ _ _ a (pay y z y0 z0 yb 144 (by decide) 425 7)
  have e0 : ratO.le ratR.zero (et (m y z 250 4) (m y z 176 3)) := by
    have s0 := nn y z y0 z0 176 3
    unfold et BaseCrv.ec BaseCrv.e8 BaseCrv.s4 PlaqBack.e1 FixBase.f4 BoxNear.sc BoxNear.sd
    rw [c16e, c4e]
    generalize m y z 250 4 = t at t0 ⊢
    generalize m y z 176 3 = s at s0 ⊢
    have p := cn 72
    have w := an (mn p (mn t0 t0)) (mn (mn (cn 16) (cn 4)) (mn t0 s0))
    have e : cN ratR 72 = ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one))) (cN ratR 9) := by rw [show (72 : Nat) = 2 * (2 * 2) * 9 from rfl, cm, cm, cm, c2e]
    rw [e, c9e, c16e, c4e] at w
    refine ratO.le_trans _ _ _ w (R2aAbs.leq ratR ratO _ _ ?_)
    lib_ring
  have b := mm _ _ _ _ e0 (nn y z y0 z0 425 7) a' a'
  rw [m_mul y z 425 7 425 7] at b
  change ratO.le _ (m y z 850 14) at b
  generalize et (m y z 250 4) (m y z 176 3) = E at b ⊢
  rw [m_mul]
  change ratO.le (ratR.mul l (ratR.add _ (ratR.mul μ (ratR.mul n (m y z 500 8))))) _
  -- the second term
  have e2 : ratR.mul (m y z 4 0) (m y z 846 14) = m y z 850 14 := m_mul y z 4 0 846 14
  have r2 : ratO.le (ratR.mul (ratR.add ratR.one κ') (ratR.mul E E)) (m y z 846 14) := by
    refine ratO.le_trans _ _ _ (ExpProdTail.mul_le_l ratR ratO _ k1 b) ?_
    rw [← e2]
    have w := mn (nn y z y0 z0 846 14) (sb hk)
    refine of_cert ratR ratO _ _ _ w ?_
    generalize m y z 846 14 = q
    generalize m y z 4 0 = r
    lib_ring
  have big := fun a b => pay y z y0 z0 yb 2 (by decide) a b
  have t2 : ratO.le (ratR.mul l (ratR.mul P (ratR.add (m y z 846 14) (m y z 846 14)))) ratR.one := by
    have w := big 845 14
    rw [c2e] at w
    refine ratO.le_trans _ _ _ (ExpProdTail.mul_le_l ratR ratO _ l0 (ExpProdTail.mul_le_l ratR ratO _ P0 (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) w))) (cube y z y0 z0 z1 yb l P l0 P0 hl hP 123 2)
    show ratR.add (m y z (845 + 1) 14) (m y z (845 + 1) 14) = _
    generalize m y z (845 + 1) 14 = q
    lib_ring
  -- the third term
  have r3 : ratO.le (ratR.mul μ (m y z 500 8)) (m y z 723 12) := by
    rw [← show ratR.mul (m y z 223 4) (m y z 500 8) = m y z 723 12 from m_mul y z 223 4 500 8]
    exact mm _ _ _ _ μ0 (nn y z y0 z0 500 8) hμ (ratO.le_refl _)
  have t3 : ratO.le (ratR.mul l (ratR.mul n (ratR.add (m y z 723 12) (m y z 723 12)))) ratR.one := by
    have w := big 722 12
    rw [c2e] at w
    refine ratO.le_trans _ _ _ (ExpProdTail.mul_le_l ratR ratO _ l0 (ExpProdTail.mul_le_l ratR ratO _ n0 (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) w))) (cube y z y0 z0 z1 yb l n l0 n0 hl hn 0 0)
    show ratR.add (m y z (722 + 1) 12) (m y z (722 + 1) 12) = _
    generalize m y z (722 + 1) 12 = q
    lib_ring
  have f2 := mn (mn l0 P0) (sb r2)
  have f3 := mn (mn l0 n0) (sb r3)
  rw [hS] at h1
  generalize m y z 846 14 = A at t2 f2
  generalize m y z 723 12 = B at t3 f3
  generalize m y z 500 8 = T at f3 ⊢
  refine hv _ _ (of_cert ratR ratO _ _ _ (an (an (an (sb h1) (sb h1)) (an (sb t2) (sb t3))) (an (an f2 f2) (an f3 f3))) ?_)
  lib_ring
end

end ErrNum
#print axioms ErrNum.c4e
#print axioms ErrNum.c16e
#print axioms ErrNum.c5e
#print axioms ErrNum.c3e
#print axioms ErrNum.c9e
#print axioms ErrNum.et_b
#print axioms ErrNum.ee_b
#print axioms ErrNum.yk
#print axioms ErrNum.y4
#print axioms ErrNum.pay
#print axioms ErrNum.cube
#print axioms ErrNum.box2
#print axioms ErrNum.box1
#print axioms ErrNum.hv

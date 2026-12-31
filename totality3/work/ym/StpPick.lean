/-
  ym/StpPick — T45, CL1-b3 (Band0, region of BandP, step 47m-15fb): **the conditions on the step of the grid, by natural numbers**.
  ym/FitAny.Stp asks for four rational numbers and for natural numbers A, B with A h = B R.  Here they are chosen.
    er_b    the error of ym/PivOne for d = R x is at most τ R / (2 (M + 2)) when 1/x ≥ 32 (M + 1) (M + 2) / τ
    stp     **Stp holds for the precision ε ≥ 7/a and every step h with (q₁ + 2) h X ≤ R**, X ≥ 32 (M + 1) (M + 2) (65 a + 2)
  BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.FitAny
import ym.RatPick

namespace StpPick

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (of_cert)
open SU2Char (cN)
open YMChain (Pos)
open RateInv (cp)
open PivFit (t2 c65)
open PivOne (er)
open LinkNear (mn an sb)
open PeakSum (cn)
open RatPick (inv cmo one_c)
open RatPow (o1)
open OneRat (cm)
open FitAny (Stp)

theorem c2e : cN ratR 2 = ratR.add ratR.one ratR.one := by
  show ratR.add ratR.one (ratR.add ratR.one ratR.zero) = _
  lib_ring

/-- the error for a small distance -/
theorem er_b (R i M1 x τ y : Q) (R0 : ratO.le ratR.zero R) (hi : ratR.mul i (ratR.mul R R) = ratR.one) (m0 : ratO.le ratR.zero M1) (x0 : ratO.le ratR.zero x) (x1 : ratO.le x ratR.one)
    (h : ratO.le (ratR.mul (cN ratR 16) (ratR.mul x M1)) (ratR.mul τ y)) :
    ratO.le (ratR.mul (ratR.add (ratR.add R R) (ratR.add (ratR.mul R x) (ratR.mul R x))) (ratR.mul (ratR.mul M1 (ratR.mul i (ratR.add R R))) (ratR.add (ratR.mul R x) (ratR.mul R x)))) (ratR.mul τ (ratR.mul R y)) := by
  have e16 : cN ratR 16 = ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) := by
    rw [show (16 : Nat) = 2 * 2 * (2 * 2) from rfl, cm, cm, c2e]
  rw [e16] at h
  have two0 := an o1 o1
  refine of_cert ratR ratO _ _ _ (an (mn R0 (sb h)) (mn (mn (mn (mn two0 two0) two0) (mn R0 (mn x0 m0))) (sb x1))) ?_
  refine Eq.trans (b := ratR.add (ratR.mul τ (ratR.mul R y)) (ratR.neg (ratR.mul (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.add ratR.one ratR.one)) (ratR.mul R (ratR.mul (ratR.mul x (ratR.add ratR.one x)) M1))) (ratR.mul i (ratR.mul R R))))) (by lib_ring) ?_
  rw [hi]
  lib_ring

/-- **the conditions on the step** -/
theorem stp (R i : Q) (Rp : Pos ratR ratO R) (hi : ratR.mul i (ratR.mul R R) = ratR.one) (M : Nat) (q1 ε h : Q) (a X A B : Nat) (a1 : 1 ≤ a) (ha : ratO.le (cN ratR 7) (ratR.mul (cN ratR a) ε))
    (hX : 32 * ((M + 1) * ((M + 2) * (65 * a + 2))) ≤ X) (hh : ratO.le (ratR.mul (ratR.mul h (ratR.add q1 t2)) (cN ratR X)) R)
    (A1 : 1 ≤ A) (B1 : 1 ≤ B) (hAB : ratR.mul (cN ratR A) h = ratR.mul (cN ratR B) R) : Stp R i M q1 ε h := by
  have T1 : 1 ≤ 65 * a + 2 := Nat.succ_le_succ (Nat.zero_le _)
  have X1 : 1 ≤ X := Nat.le_trans (Nat.mul_le_mul (by decide : 1 ≤ 32) (Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le M)) (Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le (M + 1))) T1))) hX
  obtain ⟨ia, ia0⟩ := inv a a1
  obtain ⟨iT, iT0⟩ := inv (65 * a + 2) T1
  obtain ⟨iX, iX0⟩ := inv X X1
  obtain ⟨iy, iy0⟩ := inv ((M + 2) * 2) (Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le (M + 1))) (by decide : 1 ≤ 2))
  have pinv : ∀ z v : Q, ratR.mul z v = ratR.one → ratO.le ratR.zero v → Pos ratR ratO v := fun z v e v0 => ⟨v0, fun q => HaarGenS.one_ne (by
    rw [← e, q]
    lib_ring)⟩
  have pa := pinv _ _ ia ia0
  have pT := pinv _ _ iT iT0
  have pX := pinv _ _ iX iX0
  have py := pinv _ _ iy iy0
  have a7 := one_c a1
  have aT := one_c T1
  have aX := one_c X1
  have hX' := cmo hX
  rw [cm 32, cm (M + 1), cm (M + 2) (65 * a + 2), show cN ratR 32 = ratR.mul (cN ratR 16) (cN ratR 2) from cm 16 2] at hX'
  have eT : cN ratR (65 * a + 2) = ratR.add (ratR.mul (cN ratR 65) (cN ratR a)) (cN ratR 2) := by rw [SU2Char.cN_add, cm]
  have e65 : cN ratR 65 = c65 := by
    rw [show (65 : Nat) = 2 * (2 * 2) * (2 * (2 * 2)) + 1 from rfl, SU2Char.cN_add, cm, cm, cm, c2e]
    show ratR.add _ (ratR.add ratR.one ratR.zero) = _
    unfold c65 PivFit.t8 t2
    lib_ring
  have c7 : cN ratR 7 = ratR.add (ratR.add (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.add ratR.one ratR.one)) ratR.one := by
    rw [show (7 : Nat) = 2 * 2 + 2 + 1 from rfl, SU2Char.cN_add, SU2Char.cN_add, cm, c2e]
    show ratR.add _ (ratR.add ratR.one ratR.zero) = _
    lib_ring
  generalize invQ (cN ratR a) = δ at ia ia0 pa
  generalize invQ (cN ratR (65 * a + 2)) = τ at iT iT0 pT
  generalize invQ (cN ratR X) = x at iX iX0 pX
  generalize invQ (cN ratR ((M + 2) * 2)) = y at iy iy0 py
  rw [cm (M + 2) 2] at iy
  have δ1 : ratO.le δ ratR.one := by
    rw [← ia]
    exact RatPick.ge1 _ δ a7 ia0
  have x1 : ratO.le x ratR.one := by
    rw [← iX]
    exact RatPick.ge1 _ x aX iX0
  have δ7 : ratO.le (ratR.mul (cN ratR 7) δ) ε := by
    refine of_cert ratR ratO _ _ _ (mn (sb ha) ia0) ?_
    refine Eq.trans (b := ratR.add (ratR.mul (ratR.mul (cN ratR a) δ) ε) (ratR.neg (ratR.mul (cN ratR 7) δ))) (by rw [ia, ratR.one_mul]) ?_
    generalize cN ratR a = z
    generalize cN ratR 7 = z7
    lib_ring
  have hτ : ratR.mul τ (ratR.add c65 (ratR.add δ δ)) = δ := by
    rw [eT, e65, c2e] at iT
    refine Eq.trans (b := ratR.mul δ (ratR.mul (ratR.add (ratR.mul c65 (cN ratR a)) (ratR.add ratR.one ratR.one)) τ)) ?_ (by rw [iT, ratR.mul_comm, ratR.one_mul])
    refine Eq.trans (b := ratR.mul τ (ratR.add (ratR.mul c65 (ratR.mul (cN ratR a) δ)) (ratR.add δ δ))) (by rw [ia, ratR.mul_comm c65, ratR.one_mul]) ?_
    generalize cN ratR a = z
    generalize c65 = w
    lib_ring
  have τ1 : ratO.le (ratR.add τ τ) ratR.one := by
    have b := cmo (Nat.le_add_left 2 (65 * a))
    rw [c2e] at b
    rw [← iT]
    refine of_cert ratR ratO _ _ _ (mn (sb b) iT0) ?_
    generalize cN ratR (65 * a + 2) = z
    lib_ring
  refine ⟨δ, τ, ratR.mul R x, ratR.mul R y, A, B, pa, ?_, pT, τ1, hτ, HomPos.pos_mul _ _ Rp pX, ?_, HomPos.pos_mul _ _ Rp py, ?_, ?_, A1, B1, hAB⟩
  · rw [c7] at δ7
    have u := sb δ1
    refine of_cert ratR ratO _ _ _ (an (sb δ7) (mn (mn ia0 u) (an (mn (an o1 o1) (an o1 o1)) ia0))) ?_
    lib_ring
  · refine of_cert ratR ratO _ _ _ (mn (sb hh) iX0) ?_
    refine Eq.trans (b := ratR.add (ratR.mul R x) (ratR.neg (ratR.mul (ratR.mul h (ratR.add q1 t2)) (ratR.mul (cN ratR X) x)))) (by
      rw [iX]
      lib_ring) ?_
    generalize cN ratR X = z
    lib_ring
  · refine Eq.trans (b := ratR.mul (ratR.mul (ratR.mul (cN ratR (M + 2)) (cN ratR 2)) y) R) ?_ (by rw [iy, ratR.one_mul])
    rw [c2e]
    generalize cN ratR (M + 2) = z
    lib_ring
  · refine er_b R i (cN ratR (M + 1)) x τ y Rp.1 hi (cn _) iX0 x1 ?_
    refine of_cert ratR ratO _ _ _ (mn (mn iT0 iy0) (mn iX0 (sb hX'))) ?_
    refine Eq.trans (b := ratR.add (ratR.mul (ratR.mul τ y) (ratR.mul (cN ratR X) x)) (ratR.neg (ratR.mul (ratR.mul (cN ratR 16) (ratR.mul x (cN ratR (M + 1)))) (ratR.mul (ratR.mul (cN ratR (65 * a + 2)) τ) (ratR.mul (ratR.mul (cN ratR (M + 2)) (cN ratR 2)) y))))) ?_ ?_
    · rw [iX, iT, iy]
      lib_ring
    · generalize cN ratR (M + 1) = z1
      generalize cN ratR (M + 2) = z2
      generalize cN ratR (65 * a + 2) = z3
      generalize cN ratR 16 = z4
      generalize cN ratR 2 = z5
      generalize cN ratR X = z6
      lib_ring

end StpPick
#print axioms StpPick.c2e
#print axioms StpPick.er_b
#print axioms StpPick.stp

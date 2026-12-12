/-
  stmt/clay/SinSlope — T45C-b5b: the sine-type partial sums have slope near 1 on |x| ≤ 1/2.
  For X in the Lie algebra of SU(2) with |delta| ≤ 1 and B(x) = sum_{a < M+2} x^a q_a / a! (q_0 = 0, q_1 = 1,
  |q_a| ≤ 1), rationals |x|, |y| ≤ 1/2 with |x − y| ≤ d satisfy
      |(B(x) − x) − (B(y) − y)| ≤ W d,    W = sum_{j<M} (1/2)^(j+1)/(j+1)!,    3 W ≤ 2     (slope, w_le)
  so B is increasing with slope ≥ 1/3 there.  Tools: |x^n| ≤ ρ^n and |x^(e+1) − y^(e+1)| ≤ (e+1) ρ^e d for
  |x|, |y| ≤ ρ (pow_abs_r, pow_lip_r); (1/2)^(j+1)/(j+1)! ≤ (1/2)(1/4)^j (t_le) and the geometric sum
  (1 − 1/4) sum_{j<M} (1/4)^j ≤ 1 (LibCRealGeom.gs_mul).  Lean 4 core only, no axioms.
-/
import stmt.clay.Pyth
import lib.CRealGeom

namespace Open.YangMillsC.SinSlope

open LibRat Open.YangMills Open.YangMillsC DetChain LibRing LibCS LibGron LibCauchy Open.YangMillsC.CSBound
  Open.YangMillsC.PowSU2 Open.YangMillsC.AltFact Open.YangMillsC.Pyth Open.YangMillsC.CosSin

local notation "Cl" => LibCauchy.Close LibRat.ratR LibRat.ratPos
local notation "Le" => LibGron.le LibRat.ratR LibRat.ratPos

/-! ## powers on |x| ≤ ρ -/

theorem pow_abs_r {ρ x : Q} (hx : Cl ρ x ratR.zero) : ∀ n, Cl (qpow ρ n) (qpow x n) ratR.zero
  | 0 => abs_one
  | n + 1 => close_mul ratR ratPos ratOF h10 (pow_abs_r hx n) hx

theorem pow_lip_r {ρ x y d : Q} (hx : Cl ρ x ratR.zero) (hy : Cl ρ y ratR.zero) (hxy : Cl d x y) :
    ∀ e, Cl (ratR.mul (qN (e + 1)) (ratR.mul (qpow ρ e) d)) (qpow x (e + 1)) (qpow y (e + 1))
  | 0 => by
    have e1 : ratR.mul (qN (0 + 1)) (ratR.mul (qpow ρ 0) d) = d := by
      rw [qN_succ, qN_zero]; show ratR.mul (ratR.add ratR.zero ratR.one) (ratR.mul ratR.one d) = d; lib_ring
    have e2 : qpow x (0 + 1) = x := by show ratR.mul ratR.one x = x; lib_ring
    have e3 : qpow y (0 + 1) = y := by show ratR.mul ratR.one y = y; lib_ring
    rw [e1, e2, e3]; exact hxy
  | e + 1 => by
    have c1 : Cl (ratR.mul (qpow ρ (e + 1)) d) (ratR.mul (qpow x (e + 1)) x) (ratR.mul (qpow x (e + 1)) y) := by
      apply close_of_sub ratR ratPos
      rw [show sub ratR (ratR.mul (qpow x (e + 1)) x) (ratR.mul (qpow x (e + 1)) y) =
        ratR.mul (qpow x (e + 1)) (sub ratR x y) by unfold sub; lib_ring]
      exact close_mul ratR ratPos ratOF h10 (pow_abs_r hx (e + 1)) (close_sub ratR ratPos hxy)
    have c2 : Cl (ratR.mul (ratR.mul (qN (e + 1)) (ratR.mul (qpow ρ e) d)) ρ)
        (ratR.mul (qpow x (e + 1)) y) (ratR.mul (qpow y (e + 1)) y) := by
      apply close_of_sub ratR ratPos
      rw [show sub ratR (ratR.mul (qpow x (e + 1)) y) (ratR.mul (qpow y (e + 1)) y) =
        ratR.mul (sub ratR (qpow x (e + 1)) (qpow y (e + 1))) y by unfold sub; lib_ring]
      exact close_mul ratR ratPos ratOF h10 (close_sub ratR ratPos (pow_lip_r hx hy hxy e)) hy
    have eb : ratR.add (ratR.mul (qpow ρ (e + 1)) d) (ratR.mul (ratR.mul (qN (e + 1)) (ratR.mul (qpow ρ e) d)) ρ) =
        ratR.mul (qN (e + 1 + 1)) (ratR.mul (qpow ρ (e + 1)) d) := by
      rw [qN_succ (e + 1)]
      show ratR.add (ratR.mul (ratR.mul (qpow ρ e) ρ) d) (ratR.mul (ratR.mul (qN (e + 1)) (ratR.mul (qpow ρ e) d)) ρ) =
        ratR.mul (ratR.add (qN (e + 1)) ratR.one) (ratR.mul (ratR.mul (qpow ρ e) ρ) d)
      lib_ring
    rw [← eb]
    exact close_tri ratR ratPos c1 c2

/-! ## the first two terms -/

theorem be_zero (X : LM) (x : Q) : be X x 0 = ratR.zero := by
  show ratR.mul (ratR.mul ratR.one ratR.zero) (invQ (qN (factN 0))) = ratR.zero; lib_ring

theorem be_one (X : LM) (x : Q) : be X x 1 = x := by
  show ratR.mul (ratR.mul (ratR.mul ratR.one x) ratR.one) (invQ (qN (factN 1))) = x
  rw [show invQ (qN (factN 1)) = ratR.one from rfl]; lib_ring

theorem split2 (f : Nat → Q) (M : Nat) :
    qsumR f (M + 2) = ratR.add (f 0) (ratR.add (f 1) (qsumR (fun e => f (e + 2)) M)) := by
  rw [show M + 2 = M + 1 + 1 from rfl, sum_shift f (M + 1)]
  rw [sum_shift (fun e => f (e + 1)) M]
  all_goals rfl

/-! ## the remaining terms -/

/-- P_j I_j = (1/2)^(j+1) / (j+1)! -/
def tw (j : Nat) : Q := ratR.mul (qpow hf (j + 1)) (invQ (qN (factN (j + 1))))

theorem term_bnd (X : LM) (hd : Cl ratR.one (dl X) ratR.zero) {x y d : Q} (hx : Cl hf x ratR.zero)
    (hy : Cl hf y ratR.zero) (hxy : Cl d x y) (e : Nat) :
    Cl (ratR.mul (tw e) d) (be X x (e + 2)) (be X y (e + 2)) := by
  apply close_of_sub ratR ratPos
  rw [show sub ratR (be X x (e + 2)) (be X y (e + 2)) =
    ratR.mul (ratR.mul (sub ratR (qpow x (e + 1 + 1)) (qpow y (e + 1 + 1))) (pq X (e + 1 + 1)).2)
      (invQ (qN (factN (e + 1 + 1)))) by
    show ratR.add (ratR.mul (ratR.mul (qpow x (e + 1 + 1)) (pq X (e + 1 + 1)).2) (invQ (qN (factN (e + 1 + 1)))))
      (ratR.neg (ratR.mul (ratR.mul (qpow y (e + 1 + 1)) (pq X (e + 1 + 1)).2) (invQ (qN (factN (e + 1 + 1)))))) = _
    unfold sub; lib_ring]
  have h := close_mul ratR ratPos ratOF h10
    (close_mul ratR ratPos ratOF h10 (close_sub ratR ratPos (pow_lip_r hx hy hxy (e + 1))) (pq_abs X hd (e + 1 + 1)).2)
    (abs_self (nn_ifact (e + 1 + 1)))
  have eb : ratR.mul (ratR.mul (ratR.mul (qN (e + 1 + 1)) (ratR.mul (qpow hf (e + 1)) d)) ratR.one)
      (invQ (qN (factN (e + 1 + 1)))) = ratR.mul (tw e) d := by
    have u := u_succ (e + 1)
    calc _ = ratR.mul (ratR.mul (qpow hf (e + 1)) d) (ratR.mul (qN (e + 1 + 1)) (invQ (qN (factN (e + 1 + 1))))) := by
          lib_ring
      _ = _ := by rw [u]; show _ = ratR.mul (ratR.mul (qpow hf (e + 1)) (invQ (qN (factN (e + 1))))) d; lib_ring
  rw [eb] at h
  exact h

/-- **the slope bound** -/
theorem slope (X : LM) (hd : Cl ratR.one (dl X) ratR.zero) {x y d : Q} (hx : Cl hf x ratR.zero)
    (hy : Cl hf y ratR.zero) (hxy : Cl d x y) (M : Nat) :
    Cl (ratR.mul (qsumR tw M) d) (sub ratR (qsumR (be X x) (M + 2)) x) (sub ratR (qsumR (be X y) (M + 2)) y) := by
  have c := sum_close (fun e => be X x (e + 2)) (fun e => be X y (e + 2)) (fun e => ratR.mul (tw e) d)
    (term_bnd X hd hx hy hxy) M
  rw [sum_mulr] at c
  rw [split2, split2, be_zero, be_zero, be_one, be_one]
  rw [show sub ratR (ratR.add ratR.zero (ratR.add x (qsumR (fun e => be X x (e + 2)) M))) x =
      qsumR (fun e => be X x (e + 2)) M by unfold sub; lib_ring,
    show sub ratR (ratR.add ratR.zero (ratR.add y (qsumR (fun e => be X y (e + 2)) M))) y =
      qsumR (fun e => be X y (e + 2)) M by unfold sub; lib_ring]
  exact c

/-! ## 3 W ≤ 2 -/

local notation "q4" => ratR.mul Open.YangMillsC.CSBound.hf Open.YangMillsC.CSBound.hf

theorem t_le : ∀ j, Cl (ratR.mul hf (LibGeomCauchy.pw ratR q4 j)) (tw j) ratR.zero
  | 0 => by
    show Cl (ratR.mul hf ratR.one) (ratR.mul (ratR.mul ratR.one hf) (invQ (qN (factN 1)))) ratR.zero
    rw [show invQ (qN (factN 1)) = ratR.one from rfl, show ratR.mul hf ratR.one = hf by lib_ring,
      show ratR.mul (ratR.mul ratR.one hf) ratR.one = hf by lib_ring]
    exact abs_self nn_hf
  | j + 1 => by
    have e1 : tw (j + 1) = ratR.mul (tw j) (ratR.mul hf (invQ (qN (j + 1 + 1)))) := by
      show ratR.mul (ratR.mul (qpow hf (j + 1)) hf) (invQ (qN ((j + 1 + 1) * factN (j + 1)))) = _
      rw [qN_mul, inv_mul _ _ (qN_ne (j + 1)) (fact_ne (j + 1))]
      show _ = ratR.mul (ratR.mul (qpow hf (j + 1)) (invQ (qN (factN (j + 1))))) (ratR.mul hf (invQ (qN (j + 1 + 1))))
      lib_ring
    rw [e1]
    have h := close_mul ratR ratPos ratOF h10 (t_le j) (close_mul ratR ratPos ratOF h10 (abs_self nn_hf) (inv_half j))
    rw [show ratR.mul (ratR.mul hf (LibGeomCauchy.pw ratR q4 j)) (ratR.mul hf hf) =
      ratR.mul hf (LibGeomCauchy.pw ratR q4 (j + 1)) by
        show _ = ratR.mul hf (ratR.mul (LibGeomCauchy.pw ratR q4 j) (ratR.mul hf hf)); lib_ring] at h
    exact h

theorem sum_gs (M : Nat) :
    qsumR (fun j => ratR.mul hf (LibGeomCauchy.pw ratR q4 j)) M = ratR.mul hf (LibCRealGeom.gs ratR q4 M) := by
  induction M with
  | zero => show ratR.zero = ratR.mul hf ratR.zero; lib_ring
  | succ M ih =>
    show ratR.add (qsumR (fun j => ratR.mul hf (LibGeomCauchy.pw ratR q4 j)) M) (ratR.mul hf (LibGeomCauchy.pw ratR q4 M)) =
      ratR.mul hf (ratR.add (LibCRealGeom.gs ratR q4 M) (LibGeomCauchy.pw ratR q4 M))
    rw [ih]; lib_ring

theorem w_le (M : Nat) : Le (ratR.mul three (qsumR tw M)) (LibCauchy.two ratR) := by
  have s1 : Le (qsumR tw M) (ratR.mul hf (LibCRealGeom.gs ratR q4 M)) := by
    rw [← sum_gs]
    exact sum_le _ _ (fun j => by
      have h := (t_le j).1
      show ratPos.nn (sub ratR (ratR.mul hf (LibGeomCauchy.pw ratR q4 j)) (tw j))
      rw [show sub ratR (ratR.mul hf (LibGeomCauchy.pw ratR q4 j)) (tw j) =
        sub ratR (ratR.mul hf (LibGeomCauchy.pw ratR q4 j)) (sub ratR (tw j) ratR.zero) by unfold sub; lib_ring]
      exact h) M
  have g := LibCRealGeom.gs_mul ratR q4 M
  have pn := LibGeomCauchy.pw_nn ratR ratPos (h := q4) (ratPos.nn_mul _ _ nn_hf nn_hf) M
  have k : ratR.mul three hf = ratR.mul (LibCauchy.two ratR) (sub ratR ratR.one q4) := rfl
  show ratPos.nn (sub ratR (LibCauchy.two ratR) (ratR.mul three (qsumR tw M)))
  have e : sub ratR (LibCauchy.two ratR) (ratR.mul three (qsumR tw M)) =
      ratR.add (ratR.mul three (sub ratR (ratR.mul hf (LibCRealGeom.gs ratR q4 M)) (qsumR tw M)))
        (ratR.mul (LibCauchy.two ratR) (LibGeomCauchy.pw ratR q4 M)) := by
    calc _ = ratR.add (ratR.mul three (sub ratR (ratR.mul hf (LibCRealGeom.gs ratR q4 M)) (qsumR tw M)))
          (ratR.add (ratR.mul (LibCauchy.two ratR) (sub ratR ratR.one (ratR.mul (sub ratR ratR.one q4) (LibCRealGeom.gs ratR q4 M))))
            (ratR.mul (ratR.add (ratR.mul (LibCauchy.two ratR) (sub ratR ratR.one q4)) (ratR.neg (ratR.mul three hf)))
              (LibCRealGeom.gs ratR q4 M))) := by unfold sub; lib_ring
      _ = _ := by rw [g, ← k]; unfold sub; lib_ring
  rw [e]
  exact ratPos.nn_add _ _ (ratPos.nn_mul _ _ ⟨3, rfl⟩ s1) (ratPos.nn_mul _ _ ⟨2, rfl⟩ pn)

end Open.YangMillsC.SinSlope

#print axioms Open.YangMillsC.SinSlope.pow_abs_r
#print axioms Open.YangMillsC.SinSlope.pow_lip_r
#print axioms Open.YangMillsC.SinSlope.be_zero
#print axioms Open.YangMillsC.SinSlope.be_one
#print axioms Open.YangMillsC.SinSlope.split2
#print axioms Open.YangMillsC.SinSlope.term_bnd
#print axioms Open.YangMillsC.SinSlope.slope
#print axioms Open.YangMillsC.SinSlope.t_le
#print axioms Open.YangMillsC.SinSlope.sum_gs
#print axioms Open.YangMillsC.SinSlope.w_le

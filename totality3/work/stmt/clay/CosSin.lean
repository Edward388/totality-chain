/-
  stmt/clay/CosSin — T45C-b5a: the scalar parts of exp(r X) are real numbers.
  For X in the Lie algebra of SU(2) with |delta| ≤ 1 (delta = a^2 + b^2 + c^2, X^2 = −delta I) the coefficients of
  X^e = p_e I + q_e X satisfy |p_e|, |q_e| ≤ 1 (pq_abs); hence for a real r with |r_n| ≤ 1 and a geometric rate
  |r_(n+1) − r_n| ≤ D0 (1/2)^n the scalar partial sums C_n = cS X r n and S_n = sS X r n of RExpE are Cauchy
  (cS_cauchy, sS_cauchy; CSBound.ser_cauchy).  Lean 4 core only, no axioms.
-/
import stmt.clay.CSBound

namespace Open.YangMillsC.CosSin

open LibRat Open.YangMills Open.YangMillsC DetChain LibRing LibCS LibGron LibCauchy Open.YangMillsC.CSBound
  Open.YangMillsC.PowSU2 Open.YangMillsC.RExpE

local notation "Cl" => LibCauchy.Close LibRat.ratR LibRat.ratPos

/-- |x| ≤ e gives |−x| ≤ e -/
theorem abs_neg {e x : Q} (h : Cl e x ratR.zero) : Cl e (ratR.neg x) ratR.zero := by
  have h' := close_neg ratR ratPos h
  rw [show ratR.neg ratR.zero = ratR.zero by lib_ring] at h'
  exact h'

/-- the coefficients of the powers of X are bounded by 1 when |delta| ≤ 1 -/
theorem pq_abs (X : LM) (hd : Cl ratR.one (dl X) ratR.zero) :
    ∀ e, Cl ratR.one (pq X e).1 ratR.zero ∧ Cl ratR.one (pq X e).2 ratR.zero
  | 0 => ⟨abs_one, close_refl ratR ratPos nn_one' _⟩
  | e + 1 => by
    have ih := pq_abs X hd e
    refine ⟨?_, ih.1⟩
    show Cl ratR.one (ratR.neg (ratR.mul (dl X) (pq X e).2)) ratR.zero
    apply abs_neg
    have h := close_mul ratR ratPos ratOF h10 hd ih.2
    rw [show ratR.mul ratR.one ratR.one = ratR.one by lib_ring] at h
    exact h

theorem cS_T (X : LM) (r : RS) : cS X r = T (fun e => (pq X e).1) r := rfl
theorem sS_T (X : LM) (r : RS) : sS X r = T (fun e => (pq X e).2) r := rfl

/-- **C_n is Cauchy** -/
theorem cS_cauchy (X : LM) (hd : Cl ratR.one (dl X) ratR.zero) (r : RS)
    (hr : ∀ n, Cl ratR.one (r n) ratR.zero) (D0 : Q) (hD0 : ratPos.nn D0)
    (hrate : ∀ n, Cl (ratR.mul D0 (LibGeomCauchy.pw ratR hf n)) (r (n + 1)) (r n)) : RCauchy (cS X r) := by
  rw [cS_T]
  exact ser_cauchy _ (fun e => (pq_abs X hd e).1) r hr D0 hD0 hrate

/-- **S_n is Cauchy** -/
theorem sS_cauchy (X : LM) (hd : Cl ratR.one (dl X) ratR.zero) (r : RS)
    (hr : ∀ n, Cl ratR.one (r n) ratR.zero) (D0 : Q) (hD0 : ratPos.nn D0)
    (hrate : ∀ n, Cl (ratR.mul D0 (LibGeomCauchy.pw ratR hf n)) (r (n + 1)) (r n)) : RCauchy (sS X r) := by
  rw [sS_T]
  exact ser_cauchy _ (fun e => (pq_abs X hd e).2) r hr D0 hD0 hrate

end Open.YangMillsC.CosSin

#print axioms Open.YangMillsC.CosSin.abs_neg
#print axioms Open.YangMillsC.CosSin.pq_abs
#print axioms Open.YangMillsC.CosSin.cS_T
#print axioms Open.YangMillsC.CosSin.sS_T
#print axioms Open.YangMillsC.CosSin.cS_cauchy
#print axioms Open.YangMillsC.CosSin.sS_cauchy

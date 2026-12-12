/-
  stmt/clay/CosPos — T45C-b5b: the cosine-type partial sums stay ≥ 3/4 on |x| ≤ 1/2.
  For X in the Lie algebra of SU(2) with |delta| ≤ 1 and A_m(x) = sum_{a<m} x^a p_a / a! (Pyth.al; p_0 = 1, p_1 = 0,
  |p_a| ≤ 1): |A_(a+2) term| ≤ (1/8)(1/2)^i (al_small), the telescoped tail from A_2(x) = 1 is ≤ 1/4, so
      3/4 ≤ A_(n+1)(x)   for every n and |x| ≤ 1/2      (al_low)
  and the scalar part C_n = cS X r n of exp(r X) is ≥ 3/4 when |r_n| ≤ 1/2 (cS_low).  Lean 4 core only, no axioms.
-/
import stmt.clay.Angle

namespace Open.YangMillsC.CosPos

open LibRat Open.YangMills Open.YangMillsC DetChain LibRing LibCS LibGron LibCauchy Open.YangMillsC.CSBound
  Open.YangMillsC.PowSU2 Open.YangMillsC.CosSin Open.YangMillsC.Pyth Open.YangMillsC.SinSlope Open.YangMillsC.RExpE
  Open.YangMillsC.Angle

local notation "Cl" => LibCauchy.Close LibRat.ratR LibRat.ratPos
local notation "Le" => LibGron.le LibRat.ratR LibRat.ratPos
local notation "pwh" => LibGeomCauchy.pw LibRat.ratR Open.YangMillsC.CSBound.hf

theorem qpow_le1 : ∀ i, Le (qpow hf i) ratR.one
  | 0 => by
    show ratPos.nn (sub ratR ratR.one ratR.one)
    rw [show sub ratR ratR.one ratR.one = ratR.zero by unfold sub; lib_ring]; exact nn_zero'
  | i + 1 => by
    have ih := qpow_le1 i
    show ratPos.nn (sub ratR ratR.one (ratR.mul (qpow hf i) hf))
    rw [show sub ratR ratR.one (ratR.mul (qpow hf i) hf) =
      ratR.add (sub ratR ratR.one (qpow hf i)) (ratR.mul (qpow hf i) (sub ratR ratR.one hf)) by unfold sub; lib_ring]
    exact ratPos.nn_add _ _ ih (ratPos.nn_mul _ _ (qpow_nn nn_hf i) hf_le_one)

/-- one term of A from the third on -/
theorem al_small (X : LM) (hd : Cl ratR.one (dl X) ratR.zero) {x : Q} (hx : Cl hf x ratR.zero) (i : Nat) :
    Cl (ratR.mul (ratR.mul (ratR.mul hf hf) hf) (pwh i)) (al X x (i + 2)) ratR.zero := by
  have h := close_mul ratR ratPos ratOF h10
    (close_mul ratR ratPos ratOF h10 (pow_abs_r hx (i + 2)) (pq_abs X hd (i + 2)).1) (fact_le (i + 1))
  have b : Le (ratR.mul (ratR.mul (qpow hf (i + 2)) ratR.one) (pwh (i + 1)))
      (ratR.mul (ratR.mul (ratR.mul hf hf) hf) (pwh i)) := by
    show ratPos.nn (sub ratR (ratR.mul (ratR.mul (ratR.mul hf hf) hf) (pwh i))
      (ratR.mul (ratR.mul (ratR.mul (ratR.mul (qpow hf i) hf) hf) ratR.one) (ratR.mul (pwh i) hf)))
    rw [show sub ratR (ratR.mul (ratR.mul (ratR.mul hf hf) hf) (pwh i))
      (ratR.mul (ratR.mul (ratR.mul (ratR.mul (qpow hf i) hf) hf) ratR.one) (ratR.mul (pwh i) hf)) =
      ratR.mul (ratR.mul (ratR.mul (ratR.mul hf hf) hf) (pwh i)) (sub ratR ratR.one (qpow hf i)) by unfold sub; lib_ring]
    exact ratPos.nn_mul _ _ (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ nn_hf nn_hf) nn_hf)
      (LibGeomCauchy.pw_nn ratR ratPos nn_hf i)) (qpow_le1 i)
  exact close_mono ratR ratPos b h

/-- one step of the telescope -/
theorem al_step (X : LM) (hd : Cl ratR.one (dl X) ratR.zero) {x : Q} (hx : Cl hf x ratR.zero) (i : Nat) :
    Cl (ratR.mul (ratR.mul (ratR.mul hf hf) hf) (pwh i)) (qsumR (al X x) (i + 1 + 2)) (qsumR (al X x) (i + 2)) := by
  apply close_of_sub ratR ratPos
  rw [show sub ratR (qsumR (al X x) (i + 1 + 2)) (qsumR (al X x) (i + 2)) = al X x (i + 2) by
    show sub ratR (ratR.add (qsumR (al X x) (i + 2)) (al X x (i + 2))) (qsumR (al X x) (i + 2)) = _
    unfold sub; lib_ring]
  exact al_small X hd hx i

theorem al_two (X : LM) (x : Q) : qsumR (al X x) 2 = ratR.one := by
  show ratR.add (ratR.add ratR.zero (ratR.mul (ratR.mul ratR.one ratR.one) (invQ (qN (factN 0)))))
    (ratR.mul (ratR.mul (ratR.mul ratR.one x) (ratR.neg (ratR.mul (dl X) ratR.zero))) (invQ (qN (factN 1)))) = ratR.one
  rw [show invQ (qN (factN 0)) = ratR.one from rfl, show invQ (qN (factN 1)) = ratR.one from rfl]
  lib_ring

/-- the telescope from A_2 = 1 -/
theorem al_tel (X : LM) (hd : Cl ratR.one (dl X) ratR.zero) {x : Q} (hx : Cl hf x ratR.zero) : ∀ k,
    Cl (ratR.mul (ratR.mul (ratR.mul hf hf) hf) (qsumR (fun i => pwh i) k)) (qsumR (al X x) (k + 2)) (qsumR (al X x) 2)
  | 0 => close_refl ratR ratPos (by
      show ratPos.nn (ratR.mul (ratR.mul (ratR.mul hf hf) hf) ratR.zero)
      rw [show ratR.mul (ratR.mul (ratR.mul hf hf) hf) ratR.zero = ratR.zero by lib_ring]; exact nn_zero') _
  | k + 1 => by
    have c := close_tri ratR ratPos (al_step X hd hx k) (al_tel X hd hx k)
    rw [show ratR.add (ratR.mul (ratR.mul (ratR.mul hf hf) hf) (pwh k))
        (ratR.mul (ratR.mul (ratR.mul hf hf) hf) (qsumR (fun i => pwh i) k)) =
        ratR.mul (ratR.mul (ratR.mul hf hf) hf) (qsumR (fun i => pwh i) (k + 1)) by
      show _ = ratR.mul (ratR.mul (ratR.mul hf hf) hf) (ratR.add (qsumR (fun i => pwh i) k) (pwh k)); lib_ring] at c
    exact c

/-- **A_(n+1)(x) ≥ 3/4 on |x| ≤ 1/2** -/
theorem al_low (X : LM) (hd : Cl ratR.one (dl X) ratR.zero) {x : Q} (hx : Cl hf x ratR.zero) :
    ∀ n, Le (sub ratR ratR.one (ratR.mul hf hf)) (qsumR (al X x) (n + 1))
  | 0 => by
    show ratPos.nn (sub ratR (ratR.add ratR.zero (ratR.mul (ratR.mul ratR.one ratR.one) (invQ (qN (factN 0)))))
      (sub ratR ratR.one (ratR.mul hf hf)))
    rw [show invQ (qN (factN 0)) = ratR.one from rfl,
      show sub ratR (ratR.add ratR.zero (ratR.mul (ratR.mul ratR.one ratR.one) ratR.one)) (sub ratR ratR.one (ratR.mul hf hf)) =
        ratR.mul hf hf by unfold sub; lib_ring]
    exact ratPos.nn_mul _ _ nn_hf nn_hf
  | k + 1 => by
    have hD := ratPos.nn_mul _ _ (ratPos.nn_mul _ _ nn_hf nn_hf) nn_hf
    have c := al_tel X hd hx k
    have c2 : ratPos.nn (sub ratR (ratR.mul (ratR.mul (ratR.mul hf hf) hf) (qsumR (fun i => pwh i) k))
        (sub ratR (qsumR (al X x) 2) (qsumR (al X x) (k + 2)))) := c.2
    rw [al_two] at c2
    have k2 := hf_two
    show ratPos.nn (sub ratR (qsumR (al X x) (k + 2)) (sub ratR ratR.one (ratR.mul hf hf)))
    have e : sub ratR (qsumR (al X x) (k + 2)) (sub ratR ratR.one (ratR.mul hf hf)) =
        ratR.add (sub ratR (ratR.mul (ratR.mul (ratR.mul hf hf) hf) (qsumR (fun i => pwh i) k))
            (sub ratR ratR.one (qsumR (al X x) (k + 2))))
          (ratR.add (ratR.mul (ratR.mul (ratR.mul hf hf) hf) (sub ratR (LibCauchy.two ratR) (qsumR (fun i => pwh i) k)))
            (ratR.mul (ratR.mul hf hf) (sub ratR ratR.one (ratR.mul hf (LibCauchy.two ratR))))) := by
      unfold sub LibCauchy.two; lib_ring
    have h0 : ratPos.nn (ratR.mul (ratR.mul hf hf) (sub ratR ratR.one ratR.one)) := by
      rw [show ratR.mul (ratR.mul hf hf) (sub ratR ratR.one ratR.one) = ratR.zero by unfold sub; lib_ring]; exact nn_zero'
    rw [e, k2]
    exact ratPos.nn_add _ _ c2 (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hD (geo_le k)) h0)

/-- **C_n ≥ 3/4 when |r_n| ≤ 1/2** -/
theorem cS_low (X : LM) (hd : Cl ratR.one (dl X) ratR.zero) (r : RS) (hr : ∀ n, Cl hf (r n) ratR.zero) (n : Nat) :
    Le (sub ratR ratR.one (ratR.mul hf hf)) (cS X r n) :=
  al_low X hd (hr n) n

end Open.YangMillsC.CosPos

#print axioms Open.YangMillsC.CosPos.qpow_le1
#print axioms Open.YangMillsC.CosPos.al_small
#print axioms Open.YangMillsC.CosPos.al_step
#print axioms Open.YangMillsC.CosPos.al_two
#print axioms Open.YangMillsC.CosPos.al_tel
#print axioms Open.YangMillsC.CosPos.al_low
#print axioms Open.YangMillsC.CosPos.cS_low

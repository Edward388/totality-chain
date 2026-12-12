/-
  stmt/clay/RPyth — T45C-b5a: C(r)^2 + delta S(r)^2 = 1 as real numbers.
  For X in the Lie algebra of SU(2) with |delta| ≤ 1 and a real r with |r_n| ≤ 1, the scalar parts
  C = cS X r, S = sS X r of exp(r X) (RExpE) satisfy C C + delta S S ≈ 1 (rpyth), from Pyth.pyth at x = r_n,
  N = n (error 6/n! ≤ 12 (1/2)^n, vF_le) and LibCRealGeom.pw_small_q.  Lean 4 core only, no axioms.
-/
import stmt.clay.Pyth
import lib.CRealGeom

namespace Open.YangMillsC.RPyth

open LibRat Open.YangMills Open.YangMillsC DetChain LibRing LibCS LibGron LibCauchy Open.YangMillsC.CSBound
  Open.YangMillsC.PowSU2 Open.YangMillsC.AltFact Open.YangMillsC.RExpE Open.YangMillsC.Pyth

local notation "Cl" => LibCauchy.Close LibRat.ratR LibRat.ratPos
local notation "Le" => LibGron.le LibRat.ratR LibRat.ratPos
local notation "pwh" => LibGeomCauchy.pw LibRat.ratR Open.YangMillsC.CSBound.hf

/-- 1/n! ≤ 2 (1/2)^n -/
theorem vF_le : ∀ n, Le (vF n) (ratR.mul (LibCauchy.two ratR) (pwh n))
  | 0 => by
    show ratPos.nn (sub ratR (ratR.mul (ratR.add ratR.one ratR.one) ratR.one) (vF 0))
    rw [vF_zero, show sub ratR (ratR.mul (ratR.add ratR.one ratR.one) ratR.one) ratR.one = ratR.one by unfold sub; lib_ring]
    exact nn_one'
  | n + 1 => by
    have h := (fact_le n).1
    have h2 := hf_two
    show ratPos.nn (sub ratR (ratR.mul (LibCauchy.two ratR) (ratR.mul (pwh n) hf)) (invQ (qN (factN (n + 1)))))
    rw [show ratR.mul (LibCauchy.two ratR) (ratR.mul (pwh n) hf) = ratR.mul (pwh n) (ratR.mul hf (LibCauchy.two ratR)) by
      lib_ring, h2, show ratR.mul (pwh n) ratR.one = pwh n by lib_ring]
    have e : sub ratR (pwh n) (invQ (qN (factN (n + 1)))) =
        sub ratR (pwh n) (sub ratR (invQ (qN (factN (n + 1)))) ratR.zero) := by unfold sub; lib_ring
    rw [e]; exact h

theorem half_pos : PosE ratR ratPos (sub ratR ratR.one hf) :=
  ⟨⟨1, rfl⟩, fun h => absurd (congrArg Q.num h) (by decide)⟩

/-- **C^2 + delta S^2 = 1** -/
theorem rpyth (X : LM) (hd : Cl ratR.one (dl X) ratR.zero) (r : RS) (hr : ∀ n, Cl ratR.one (r n) ratR.zero) :
    REq (fun n => ratR.add (ratR.mul (cS X r n) (cS X r n)) (ratR.mul (dl X) (ratR.mul (sS X r n) (sS X r n))))
      (fun _ => ratR.one) := by
  intro e he
  have hC : ratPos.nn (ratR.mul (ratR.mul three (LibCauchy.two ratR)) (LibCauchy.two ratR)) := ⟨12, rfl⟩
  obtain ⟨N, hN⟩ := LibCRealGeom.pw_small_q ratR ratPos ratOF LibRatArch.rat_arch nn_hf half_pos _ hC he
  refine ⟨N, fun n hn => ?_⟩
  have p := pyth X hd (hr n) n
  have b1 : Le (ratR.mul (ratR.mul three (LibCauchy.two ratR)) (vF n))
      (ratR.mul (pwh n) (ratR.mul (ratR.mul three (LibCauchy.two ratR)) (LibCauchy.two ratR))) := by
    have v := vF_le n
    show ratPos.nn (sub ratR (ratR.mul (pwh n) (ratR.mul (ratR.mul three (LibCauchy.two ratR)) (LibCauchy.two ratR)))
      (ratR.mul (ratR.mul three (LibCauchy.two ratR)) (vF n)))
    rw [show sub ratR (ratR.mul (pwh n) (ratR.mul (ratR.mul three (LibCauchy.two ratR)) (LibCauchy.two ratR)))
      (ratR.mul (ratR.mul three (LibCauchy.two ratR)) (vF n)) =
      ratR.mul (ratR.mul three (LibCauchy.two ratR)) (sub ratR (ratR.mul (LibCauchy.two ratR) (pwh n)) (vF n)) by
        unfold sub; lib_ring]
    exact ratPos.nn_mul _ _ ⟨6, rfl⟩ v
  exact close_mono ratR ratPos (LibGron.le_trans ratR ratPos b1 (hN n hn)) p

end Open.YangMillsC.RPyth

#print axioms Open.YangMillsC.RPyth.vF_le
#print axioms Open.YangMillsC.RPyth.half_pos
#print axioms Open.YangMillsC.RPyth.rpyth

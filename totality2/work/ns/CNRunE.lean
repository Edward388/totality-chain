/-
  ns/CNRunE.lean — T37 goal NS-CN1 (approximate Crank-Nicolson runs exist): for a real, divergence-free datum L,
  nu >= 0, a box radius R and N > 0 there is a run a with a 0 = trunc R (fieldOf L) whose steps are eps-steps with
  step h = 1/N and tolerance h^4 (stmt/NSCNR.CNRunE), built by recursion with ns/CNRun.run (no choice).
    decCfg        decidable equality of Kuhn configurations
    trunc_good    the truncated datum is good data (zero off the box, real, divergence free)
    nn_of_pos     0 < num x gives x >= 0
    run_e         the statement
    run_e'        the same with the hypothesis 0 < num nu of G795cnR
  Lean 4 core plus ns/CNRun, ns/TriZero. Proofs by hand.
-/
import ns.CNRun
import ns.TriZero

namespace CNRunE
open LibRat LibRing GalerkinQ GalerkinCN FlatV CNZero Open.NS

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- Decidable equality of Kuhn configurations. -/
def decCfg : DecidableEq Kuhn10.Cfg := inferInstance

/-- **The truncated datum is good data.** -/
theorem trunc_good (R : Nat) (L : List (K3 × V)) (hR : RealField L) (hD : DivFree L) :
    CNRun.Good R (trunc R (fieldOf L)) := by
  refine ⟨fun k hk => ?_, fun k => ?_, fun k hk => ?_⟩
  · show (if inBox R k = true then fieldOf L k else vz) = vz
    rw [hk]
    rfl
  · show vconj (if inBox R k = true then fieldOf L k else vz)
      = (if inBox R (kneg k) = true then fieldOf L (kneg k) else vz)
    rw [TriZero.nbox R k]
    cases inBox R k with
    | true => exact (hR k).symm
    | false => exact NonlinReal.vconj_vz
  · show kdot k (if inBox R k = true then fieldOf L k else vz) = cz
    rw [hk]
    exact hD k

/-- A rational with positive numerator is nonnegative. -/
theorem nn_of_pos (x : Q) (h : 0 < x.num) : ratPos.nn x := by
  show ∃ n, x.num = Int.ofNat n
  cases e : x.num with
  | ofNat n => exact ⟨n, rfl⟩
  | negSucc k =>
    rw [e] at h
    cases h

/-- **Approximate Crank-Nicolson runs exist.** -/
theorem run_e (L : List (K3 × V)) (ν : Q) (hν : ratPos.nn ν) (R Nn : Nat) (hN : 0 < Nn)
    (hR : RealField L) (hD : DivFree L) : ∃ a : Nat → K3 → V, CNRunE R Nn ν L a := by
  cases Nn with
  | zero => exact absurd hN (Nat.lt_irrefl 0)
  | succ m =>
    have eq : qI (Int.ofNat (m + 1)) = castN ratR (m + 1) := (RatArch.cast_q (m + 1)).symm
    have hτ : ratPos.nn (invQ (qI (Int.ofNat (m + 1)))) := by
      rw [eq]
      exact CNParam.iv_nn m
    have hτ0 : invQ (qI (Int.ofNat (m + 1))) ≠ zeroQ := by
      rw [eq]
      intro h0
      have t := CNParam.inv_one m
      rw [h0] at t
      have z0 : M (castN ratR (m + 1)) ratR.zero = ratR.zero := by lib_ring
      exact LibRat.one_ne_zero (t.symm.trans z0)
    have hε : ratPos.nn (pow4 (invQ (qI (Int.ofNat (m + 1))))) :=
      ratPos.nn_mul _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)
    have hsq : ∀ x : Q, x ≠ zeroQ → M x x ≠ zeroQ := fun x hx h0 =>
      match rat_noZD x x h0 with
      | Or.inl e => hx e
      | Or.inr e => hx e
    have hε0 : pow4 (invQ (qI (Int.ofNat (m + 1)))) ≠ zeroQ :=
      hsq _ (hsq _ hτ0)
    exact ⟨fun t => (CNRun.run decCfg R ν (invQ (qI (Int.ofNat (m + 1)))) (pow4 (invQ (qI (Int.ofNat (m + 1)))))
        hε hε0 hν hτ ⟨_, trunc_good R L hR hD⟩ t).1,
      rfl,
      CNRun.run_ok decCfg R ν (invQ (qI (Int.ofNat (m + 1)))) (pow4 (invQ (qI (Int.ofNat (m + 1))))) hε hε0 hν hτ
        ⟨_, trunc_good R L hR hD⟩⟩

/-- **The existence part of G795cnR** (hypotheses as there). -/
theorem run_e' (L : List (K3 × V)) (ν : Q) (hν : 0 < ν.num) (R Nn : Nat) (hN : 0 < Nn)
    (hR : RealField L) (hD : DivFree L) : ∃ a : Nat → K3 → V, CNRunE R Nn ν L a :=
  run_e L ν (nn_of_pos ν hν) R Nn hN hR hD

end CNRunE

#print axioms CNRunE.decCfg
#print axioms CNRunE.trunc_good
#print axioms CNRunE.nn_of_pos
#print axioms CNRunE.run_e
#print axioms CNRunE.run_e'

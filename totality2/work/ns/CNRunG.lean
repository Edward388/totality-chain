/-
  ns/CNRunG.lean — T37 goal G795cnR2 (existence part): the run of ns/CNRun from the truncated datum is a good
  approximate Crank–Nicolson run in the sense of stmt/NSCNR2.CNRunG (every state good), with the parameters of
  ns/CNRunE.run_e; together with the bound part this reduces G795cnR2 to G795cnB2.
    run_g        a good approximate run exists (nu >= 0)
    run_g'       the same with 0 < nu.num
    G795cnB2     the bound part of G795cnR2
    of_bound2    G795cnB2 gives G795cnR2
  Lean 4 core plus ns/CNRunE, stmt/NSCNR2. Proofs by hand.
-/
import ns.CNRunE
import stmt.NSCNR2

namespace CNRunG
open LibRat LibRing GalerkinQ GalerkinCN FlatV CNZero Open.NS

local notation "A" => ratR.add
local notation "M" => ratR.mul

theorem run_g (L : List (K3 × V)) (ν : Q) (hν : ratPos.nn ν) (R Nn : Nat) (hN : 0 < Nn)
    (hR : RealField L) (hD : DivFree L) : ∃ a : Nat → K3 → V, CNRunG R Nn ν L a := by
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
    exact ⟨fun t => (CNRun.run CNRunE.decCfg R ν (invQ (qI (Int.ofNat (m + 1)))) (pow4 (invQ (qI (Int.ofNat (m + 1)))))
        hε hε0 hν hτ ⟨_, CNRunE.trunc_good R L hR hD⟩ t).1,
      ⟨rfl,
      CNRun.run_ok CNRunE.decCfg R ν (invQ (qI (Int.ofNat (m + 1)))) (pow4 (invQ (qI (Int.ofNat (m + 1))))) hε hε0 hν hτ
        ⟨_, CNRunE.trunc_good R L hR hD⟩⟩,
      fun t => (CNRun.run CNRunE.decCfg R ν (invQ (qI (Int.ofNat (m + 1)))) (pow4 (invQ (qI (Int.ofNat (m + 1)))))
        hε hε0 hν hτ ⟨_, CNRunE.trunc_good R L hR hD⟩ t).2⟩


/-- **A good approximate run exists** (0 < nu.num). -/
theorem run_g' (L : List (K3 × V)) (ν : Q) (hν : 0 < ν.num) (R Nn : Nat) (hN : 0 < Nn)
    (hR : RealField L) (hD : DivFree L) : ∃ a : Nat → K3 → V, CNRunG R Nn ν L a :=
  run_g L ν (CNRunE.nn_of_pos ν hν) R Nn hN hR hD

/-- The bound part of G795cnR2. -/
def G795cnB2 : Prop :=
  ∀ (L : List (K3 × V)) (ν : Q) (T : Nat), RealField L → DivFree L → 0 < ν.num →
    ∃ B : Q, ∃ N0 : Nat, ∀ (N R : Nat), N0 ≤ N → 0 < N →
      ∀ a : Nat → K3 → V, CNRunG R N ν L a → ∀ t, t ≤ T * N → leQ (enstrophy R (a t)) B

/-- **The bound part gives G795cnR2.** -/
theorem of_bound2 (h : G795cnB2) : G795cnR2 := fun L ν T hR hD hν => by
  obtain ⟨B, N0, hB⟩ := h L ν T hR hD hν
  exact ⟨B, N0, fun N R hN hN0 => ⟨run_g' L ν hν R N hN0 hR hD, hB N R hN hN0⟩⟩

end CNRunG

#print axioms CNRunG.run_g
#print axioms CNRunG.run_g'
#print axioms CNRunG.G795cnB2
#print axioms CNRunG.of_bound2

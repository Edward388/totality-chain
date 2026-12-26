/-
  ns/CN2RunG.lean — T37 goal G795cnB2-c5 (viii) (G795cnR2 for two-dimensional data): for a real, divergence-free
  datum L whose field is two-dimensional (u = k-perp psi0 with psi0 vanishing off the plane k_3 = 0), viscosity
  0 < nu and a time T there are B and N0 such that for every N >= N0, N > 0, and every truncation R a good
  approximate Crank-Nicolson run from the truncated datum exists (stmt/NSCNR2.CNRunG), stays two-dimensional, and
  has enstrophy <= B up to time T. The run is ns/CN2Run.run from the truncated datum with truncated stream
  coefficients; the bound is ns/Enst2DG.g2d.
    psiT, trunc_twoD    truncation keeps two-dimensionality
    run_g2d             a good two-dimensional run exists
    G795cnR2_2D, r2d    the statement and its proof
  Lean 4 core plus ns/CN2Run, ns/CNRunG, ns/Enst2DG. Proofs by hand.
-/
import ns.CN2Run
import ns.CNRunG
import ns.Enst2DG

namespace CN2RunG
open LibRat LibRing GalerkinQ GalerkinCN FlatV CNZero Open.NS Plane2DS Triad2D

local notation "A" => ratR.add
local notation "M" => ratR.mul

/-- Truncated stream coefficients. -/
def psiT (R : Nat) (ψ : K3 → Cx) : K3 → Cx := fun k => if inBox R k = true then ψ k else cz

/-- **Truncation keeps two-dimensionality.** -/
theorem trunc_twoD (R : Nat) (u : K3 → V) (ψ : K3 → Cx) (h : TwoD u ψ) : TwoD (trunc R u) (psiT R ψ) := fun q => by
  show (if inBox R q = true then u q else vz) = sperp q (if inBox R q = true then ψ q else cz) ∧
    (q.2.2 ≠ 0 → (if inBox R q = true then ψ q else cz) = cz)
  cases inBox R q with
  | true => exact h q
  | false => exact ⟨(sperp_cz q).symm, fun _ => rfl⟩

/-- **A good approximate run that stays two-dimensional exists.** -/
theorem run_g2d (L : List (K3 × V)) (ν : Q) (hν : ratPos.nn ν) (R Nn : Nat) (hN : 0 < Nn)
    (hR : RealField L) (hD : DivFree L) (ψ0 : K3 → Cx) (h0 : TwoD (fieldOf L) ψ0) :
    ∃ (a : Nat → K3 → V) (ψ : Nat → K3 → Cx), CNRunG R Nn ν L a ∧ ∀ t, TwoD (a t) (ψ t) := by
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
    let g0 : {p : (K3 → V) × (K3 → Cx) // CN2Run.Good2 R p} :=
      ⟨(trunc R (fieldOf L), psiT R ψ0), CNRunE.trunc_good R L hR hD, trunc_twoD R _ _ h0⟩
    exact ⟨fun t => (CN2Run.run CNRunE.decCfg R ν (invQ (qI (Int.ofNat (m + 1)))) (pow4 (invQ (qI (Int.ofNat (m + 1)))))
        hε hε0 hν hτ g0 t).1.1,
      fun t => (CN2Run.run CNRunE.decCfg R ν (invQ (qI (Int.ofNat (m + 1)))) (pow4 (invQ (qI (Int.ofNat (m + 1)))))
        hε hε0 hν hτ g0 t).1.2,
      ⟨⟨rfl,
        CN2Run.run_ok CNRunE.decCfg R ν (invQ (qI (Int.ofNat (m + 1)))) (pow4 (invQ (qI (Int.ofNat (m + 1))))) hε hε0
          hν hτ g0⟩,
       fun t => (CN2Run.run CNRunE.decCfg R ν (invQ (qI (Int.ofNat (m + 1)))) (pow4 (invQ (qI (Int.ofNat (m + 1)))))
        hε hε0 hν hτ g0 t).2.1⟩,
      fun t => (CN2Run.run CNRunE.decCfg R ν (invQ (qI (Int.ofNat (m + 1)))) (pow4 (invQ (qI (Int.ofNat (m + 1)))))
        hε hε0 hν hτ g0 t).2.2⟩

/-- G795cnR2 for two-dimensional data: good runs that stay two-dimensional exist and have a uniform enstrophy
bound. -/
def G795cnR2_2D : Prop :=
  ∀ (L : List (K3 × V)) (ν : Q) (T : Nat) (ψ0 : K3 → Cx), RealField L → DivFree L → TwoD (fieldOf L) ψ0 →
    0 < ν.num → ∃ B : Q, ∃ N0 : Nat, ∀ (N R : Nat), N0 ≤ N → 0 < N →
      ∃ a : Nat → K3 → V, CNRunG R N ν L a ∧ (∀ t, ∃ ψ, TwoD (a t) ψ) ∧
        ∀ t, t ≤ T * N → leQ (enstrophy R (a t)) B

/-- **G795cnR2 holds for two-dimensional data.** -/
theorem r2d : G795cnR2_2D := fun L ν T ψ0 hR hD h0 hν => by
  obtain ⟨B, N0, hB⟩ := Enst2DG.g2d L ν T hν
  exact ⟨B, N0, fun N R hN hN0 => by
    obtain ⟨a, ψ, hg, h2⟩ := run_g2d L ν (CNRunE.nn_of_pos ν hν) R N hN0 hR hD ψ0 h0
    exact ⟨a, hg, fun t => ⟨ψ t, h2 t⟩, hB N R hN hN0 a ψ hg h2⟩⟩

end CN2RunG

#print axioms CN2RunG.psiT
#print axioms CN2RunG.trunc_twoD
#print axioms CN2RunG.run_g2d
#print axioms CN2RunG.G795cnR2_2D
#print axioms CN2RunG.r2d

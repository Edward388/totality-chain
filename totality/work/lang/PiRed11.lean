/-
  lang/PiRed11 — T51 / G4 (b2), (E1b uniform) at a split prime: **divisibility by π read off mod p**.  With a root r
  of r² − r + 3 = 0 in 𝔽_p, e (1 − 2r) = 1, and ρ ∈ O of norm p with φ₁(ρ̄) … φ₁(red ρ) = 0 (φ₁ : θ ↦ r):
    mem_iff   ρ | α  ⇔  φ₁(red α) = 0
  (⇒: α = ρ γ and φ₁ is multiplicative; ⇐: α ρ̄ has φ₁ = φ₁(α) φ₁(ρ̄) = 0 and φ₂ = φ₂(α) φ₁(ρ) = 0, so α ρ̄ ≡ 0 mod p
  by the inverse of Φ = (φ₁, φ₂)).  The conjugate root 1 − r (e ↦ −e) gives the same for φ₂ and ρ̄.
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.PiCnt11
import lang.SplitAsm11
import lang.RedQ11
import lib.RingTac

namespace PiRed11

open FTAChain ZMod
open LibRing (castZ)
open Euc11 (en)
open HermRed (ml cj)
open SplitPhi11 (phi1 phi2)

variable (m : Nat)

local notation "𝔽" => ring (2 * m + 1 + 1)

theorem phi2_cj (r : Zp (2 * m + 1 + 1)) (x : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) :
    phi2 (𝔽) r (CUnique11.cO m x) = phi1 (𝔽) r x := by
  obtain ⟨x1, x2⟩ := x
  show (𝔽).add ((𝔽).add x1 x2) ((𝔽).mul ((𝔽).neg x2) ((𝔽).add (𝔽).one ((𝔽).neg r))) = (𝔽).add x1 ((𝔽).mul x2 r)
  lib_ring

theorem phi1_cj (r : Zp (2 * m + 1 + 1)) (x : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) :
    phi1 (𝔽) r (CUnique11.cO m x) = phi2 (𝔽) r x := by
  obtain ⟨x1, x2⟩ := x
  show (𝔽).add ((𝔽).add x1 x2) ((𝔽).mul ((𝔽).neg x2) r) = (𝔽).add x1 ((𝔽).mul x2 ((𝔽).add (𝔽).one ((𝔽).neg r)))
  lib_ring

theorem mul_zl (a : Zp (2 * m + 1 + 1)) : (𝔽).mul (𝔽).zero a = (𝔽).zero := by lib_ring
theorem mul_zr (a : Zp (2 * m + 1 + 1)) : (𝔽).mul a (𝔽).zero = (𝔽).zero := by lib_ring

theorem psi_zero (r e : Zp (2 * m + 1 + 1)) : SplitAsm11.Psi m r e ((𝔽).zero, (𝔽).zero) = ((𝔽).zero, (𝔽).zero) :=
  Prod.ext (by show (𝔽).add (𝔽).zero ((𝔽).neg ((𝔽).mul ((𝔽).mul e ((𝔽).add (𝔽).zero ((𝔽).neg (𝔽).zero))) r)) = (𝔽).zero; lib_ring)
    (by show (𝔽).mul e ((𝔽).add (𝔽).zero ((𝔽).neg (𝔽).zero)) = (𝔽).zero; lib_ring)

/-- **ρ | α ⇔ φ₁(red α) = 0.** -/
theorem mem_iff (r e : Zp (2 * m + 1 + 1)) (hr : (𝔽).add ((𝔽).add ((𝔽).mul r r) ((𝔽).neg r)) (castZ (𝔽) 3) = (𝔽).zero)
    (he : (𝔽).mul e ((𝔽).add (𝔽).one ((𝔽).mul (castZ (𝔽) (-2)) r)) = (𝔽).one)
    (ρ : Int × Int) (hρ : en ρ = ((2 * m + 1 + 1 + 1 : Nat) : Int)) (h0 : phi1 (𝔽) r (RedO11.red m ρ) = (𝔽).zero)
    (α : Int × Int) :
    PiCnt11.mem (2 * m + 1 + 1) ρ α ↔ phi1 (𝔽) r (RedO11.red m α) = (𝔽).zero := by
  constructor
  · intro h
    rw [← PiCnt11.back (2 * m + 1 + 1) ρ α hρ h, RedO11.red_ml]
    show phi1 (𝔽) r (SplitPhi11.mO (𝔽) (RedO11.red m ρ) _) = (𝔽).zero
    rw [SplitPhi11.phi1_mul (𝔽) r hr, h0]
    exact mul_zl m _
  · intro h
    have hz : RedO11.red m (ml α (cj ρ)) = ((𝔽).zero, (𝔽).zero) := by
      have h1 : phi1 (𝔽) r (RedO11.red m (ml α (cj ρ))) = (𝔽).zero := by
        rw [RedO11.red_ml, RedQ11.red_cj]
        show phi1 (𝔽) r (SplitPhi11.mO (𝔽) (RedO11.red m α) (CUnique11.cO m (RedO11.red m ρ))) = (𝔽).zero
        rw [SplitPhi11.phi1_mul (𝔽) r hr, h]
        exact mul_zl m _
      have h2 : phi2 (𝔽) r (RedO11.red m (ml α (cj ρ))) = (𝔽).zero := by
        rw [RedO11.red_ml, RedQ11.red_cj]
        show phi2 (𝔽) r (SplitPhi11.mO (𝔽) (RedO11.red m α) (CUnique11.cO m (RedO11.red m ρ))) = (𝔽).zero
        rw [SplitPhi11.phi2_mul (𝔽) r hr, phi2_cj, h0]
        exact mul_zr m _
      have hp : SplitAsm11.Phi m r (RedO11.red m (ml α (cj ρ))) = ((𝔽).zero, (𝔽).zero) := Prod.ext h1 h2
      rw [← SplitAsm11.psi_phi m r e he (RedO11.red m (ml α (cj ρ))), hp, psi_zero]
    exact ⟨LiftC11.rs_of_cz m _ (congrArg Prod.fst hz), LiftC11.rs_of_cz m _ (congrArg Prod.snd hz)⟩

/-- the conjugate root 1 − r. -/
theorem hr_conj (r : Zp (2 * m + 1 + 1)) (hr : (𝔽).add ((𝔽).add ((𝔽).mul r r) ((𝔽).neg r)) (castZ (𝔽) 3) = (𝔽).zero) :
    (𝔽).add ((𝔽).add ((𝔽).mul ((𝔽).add (𝔽).one ((𝔽).neg r)) ((𝔽).add (𝔽).one ((𝔽).neg r)))
      ((𝔽).neg ((𝔽).add (𝔽).one ((𝔽).neg r)))) (castZ (𝔽) 3) = (𝔽).zero := by
  calc _ = (𝔽).add ((𝔽).add ((𝔽).mul r r) ((𝔽).neg r)) (castZ (𝔽) 3) := by lib_ring
    _ = (𝔽).zero := hr

theorem he_conj (r e : Zp (2 * m + 1 + 1)) (he : (𝔽).mul e ((𝔽).add (𝔽).one ((𝔽).mul (castZ (𝔽) (-2)) r)) = (𝔽).one) :
    (𝔽).mul ((𝔽).neg e) ((𝔽).add (𝔽).one ((𝔽).mul (castZ (𝔽) (-2)) ((𝔽).add (𝔽).one ((𝔽).neg r)))) = (𝔽).one := by
  calc _ = (𝔽).mul e ((𝔽).add (𝔽).one ((𝔽).mul (castZ (𝔽) (-2)) r)) := by lib_ring
    _ = (𝔽).one := he

/-- **ρ̄ | α ⇔ φ₂(red α) = 0.** -/
theorem mem_iff2 (r e : Zp (2 * m + 1 + 1)) (hr : (𝔽).add ((𝔽).add ((𝔽).mul r r) ((𝔽).neg r)) (castZ (𝔽) 3) = (𝔽).zero)
    (he : (𝔽).mul e ((𝔽).add (𝔽).one ((𝔽).mul (castZ (𝔽) (-2)) r)) = (𝔽).one)
    (ρ : Int × Int) (hρ : en ρ = ((2 * m + 1 + 1 + 1 : Nat) : Int)) (h0 : phi1 (𝔽) r (RedO11.red m ρ) = (𝔽).zero)
    (α : Int × Int) :
    PiCnt11.mem (2 * m + 1 + 1) (cj ρ) α ↔ phi2 (𝔽) r (RedO11.red m α) = (𝔽).zero := by
  have h0' : phi1 (𝔽) ((𝔽).add (𝔽).one ((𝔽).neg r)) (RedO11.red m (cj ρ)) = (𝔽).zero := by
    rw [RedQ11.red_cj]
    show phi2 (𝔽) r (CUnique11.cO m (RedO11.red m ρ)) = (𝔽).zero
    rw [phi2_cj]
    exact h0
  exact mem_iff m _ _ (hr_conj m r hr) (he_conj m r e he) (cj ρ) ((Euc11.en_cj ρ).trans hρ) h0' α

end PiRed11

#print axioms PiRed11.phi2_cj
#print axioms PiRed11.phi1_cj
#print axioms PiRed11.mul_zl
#print axioms PiRed11.mul_zr
#print axioms PiRed11.psi_zero
#print axioms PiRed11.mem_iff
#print axioms PiRed11.hr_conj
#print axioms PiRed11.he_conj
#print axioms PiRed11.mem_iff2

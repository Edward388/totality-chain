/-
  lib/ResSym.lean — T46 shared library (G1606, G1608): the ℓ-th power residue symbol on ℤ[x]/(x^ℓ − 1)
  at a reduction into finite-field data F (|F^×| = ℓ·M, ζ^ℓ = 1):  (α/Q) := (red α)^M.

    rs_mul         (αβ/Q) = (α/Q)(β/Q)
    rs_root        red α ≠ 0 ⇒ (α/Q)^ℓ = 1
    rs_of_pow      red α = y^ℓ ≠ 0 ⇒ (α/Q) = 1;   pow_of_rs  red α ≠ 0, (α/Q) = 1 ⇒ red α is an ℓ-th power
    rs_t           (t/Q) = ζ^M
    rs_sig         (σ_q α/Q) = (α/Q)^q   (q the characteristic of F)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FrobCyc

namespace LibResSym
open DetChain LibRing LibTPoly LibKumFrob LibCycloRed LibFrobCyc LibKumTower LibKumTowerList LibMuEll LibHeckeHom

variable {T : Type} (F : FFData T) (N M : Nat) (hUM : usz F = (N + 1) * M) (ζ : T) (hζ : pw F.K ζ (N + 1) = F.K.one)

/-- the ℓ-th power residue symbol -/
def rs (α : TP Int N) : T := chi F M (red F.K N ζ α)

include hζ in
theorem rs_mul (α β : TP Int N) : rs F N M ζ ((cycR N).mul α β) = F.K.mul (rs F N M ζ α) (rs F N M ζ β) := by
  show chi F M (red F.K N ζ ((cycR N).mul α β)) = _
  rw [(red_hom F.K N ζ hζ).2.2.2]; exact chi_mul F M _ _

include hUM in
theorem rs_root (α : TP Int N) (h : red F.K N ζ α ≠ F.K.zero) : pw F.K (rs F N M ζ α) (N + 1) = F.K.one :=
  chi_root F (N + 1) M hUM _ h

include hUM in
theorem rs_of_pow (α : TP Int N) (y : T) (hy : red F.K N ζ α = pw F.K y (N + 1)) (h : red F.K N ζ α ≠ F.K.zero) :
    rs F N M ζ α = F.K.one := by
  show chi F M (red F.K N ζ α) = F.K.one
  rw [hy]; rw [hy] at h; exact chi_of_pow F (N + 1) M hUM y (Nat.succ_le_succ (Nat.zero_le N)) h

include hUM in
theorem pow_of_rs (α : TP Int N) (h : red F.K N ζ α ≠ F.K.zero) (h1 : rs F N M ζ α = F.K.one) :
    ∃ y, pw F.K y (N + 1) = red F.K N ζ α :=
  pow_of_chi F (N + 1) M hUM _ h h1

theorem rs_t (hN : 1 ≤ N) : rs F N M ζ (tt LibInt.intR N) = pw F.K ζ M := by
  show chi F M (red F.K N ζ (tt LibInt.intR N)) = _
  rw [red_t F.K N hN ζ]; rfl

include hζ in
/-- **(σ_q α/Q) = (α/Q)^q.** -/
theorem rs_sig (hN : 1 ≤ N) (α : TP Int N) :
    rs F N M ζ (sig N (F.p1 + 1) α) = pw F.K (rs F N M ζ α) (F.p1 + 1) := by
  show pw F.K (red F.K N ζ (sig N (F.p1 + 1) α)) M = pw F.K (pw F.K (red F.K N ζ α) M) (F.p1 + 1)
  rw [frob_red F.K F.p1 F.hp F.hch N hN ζ hζ α, ← LibEuler.pw_mul_r, ← LibEuler.pw_mul_r, Nat.mul_comm]

end LibResSym

#print axioms LibResSym.rs_mul
#print axioms LibResSym.rs_root
#print axioms LibResSym.rs_of_pow
#print axioms LibResSym.pow_of_rs
#print axioms LibResSym.rs_t
#print axioms LibResSym.rs_sig

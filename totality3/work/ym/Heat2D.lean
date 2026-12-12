/-
  ym/Heat2D — T45, cycle 63 (Lad3 step 7): the continuum limit of 2D lattice gauge theory with the heat-kernel action.

  E : R → R an exponential (E 0 = 1, E(s + t) = E s · E t; for real numbers E = exp). Heat-kernel plaquette weight at
  lattice spacing a with coupling g: Schur ratio λ = z · E(−C g² a² / 2) (C the Casimir of ρ; for SU(2) and ρ the
  fundamental representation C = 3/4). A rectangle of physical area 𝒜 = n a² contains n plaquettes.
    E_nat           E(n · s) = (E s)^n
    heat_strip      I(Π w · tr ρ) = d · E(−C g² 𝒜 / 2) · I(Π w)      for every a and n with n a² = 𝒜
  So ⟨W⟩ = d e^{−σ 𝒜} with σ = C g²/2 at every lattice spacing: the a → 0 limit exists (the sequence is constant), is
  non-trivial, and obeys the area law. Inputs beyond Lean: the Haar integral (H0) and the heat-kernel weight with this
  Schur ratio (its character expansion Σ_j d_j e^{−t C_j} χ_j).

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.Strip2D

namespace Heat2D

open YMChain LinkIntegral Strip2D

variable {R : Type} (K : DetChain.CRing R) {G : Type} {ι : Type} [DecidableEq ι]

def natMul (n : Nat) (s : R) : R := sumK K (fun _ => s) (List.replicate n ())

theorem natMul_succ (n : Nat) (s : R) : natMul K (n + 1) s = K.add s (natMul K n s) := rfl

/-- **Exponential law on multiples.** -/
theorem E_nat (E : R → R) (hE0 : E K.zero = K.one) (hEadd : ∀ s t, E (K.add s t) = K.mul (E s) (E t)) (s : R) :
    ∀ n, E (natMul K n s) = pwR K (E s) n
  | 0 => hE0
  | n + 1 => by
    rw [natMul_succ, hEadd, E_nat E hE0 hEadd s n, K.mul_comm]
    rfl

/-- **Heat-kernel strip at every lattice spacing.** -/
theorem heat_strip (μ : (G → R) → R) (hμ : Lin K μ) (ρ : G → ι → ι → R) (idx : List ι) (w : G → R) (z s : R)
    (E : R → R) (hE0 : E K.zero = K.one) (hEadd : ∀ s t, E (K.add s t) = K.mul (E s) (E t))
    (hschur : ∀ i k, μ (fun g => K.mul (w g) (ρ g i k)) = K.mul (K.mul z (E s)) (delta K i k))
    (hsel : ∀ (i j : ι), sumK K (fun k => K.mul (delta K i k) (delta K k j)) idx = delta K i j)
    (hz : μ w = z) (n : Nat) :
    It μ n (fun c => K.mul (wprod K w c) (sumK K (fun i => mprod K ρ idx c i i) idx))
      = K.mul (K.mul (sumK K (fun _ => K.one) idx) (E (natMul K n s))) (It μ n (wprod K w)) := by
  have ws := wilson_strip K μ hμ ρ idx w (K.mul z (E s)) z hschur hsel hz n
  rw [ws.1, ws.2, E_nat K E hE0 hEadd s n, GKS2.pwR_mul, K.mul_comm (pwR K z n), K.mul_assoc]

end Heat2D

#print axioms Heat2D.E_nat
#print axioms Heat2D.heat_strip

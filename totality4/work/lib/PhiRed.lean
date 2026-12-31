/-
  lib/PhiRed.lean — T46 shared library (G1604): ℤ[ζ_ℓ] = ℤ[x]/(Φ_ℓ), Φ_ℓ = 1 + x + … + x^(ℓ−1) (ℓ = n + 2),
  and its reduction into a domain at a root of unity ζ ≠ 1.

    phig n          lower coefficients of Φ (all 1, degree n + 1)
    phiR n          ℤ[x]/(Φ)  (LibMonicQuot.qR over LibInt.intR)
    geo             (ζ − 1)·Σ_{i<k} ζ^i = ζ^k − 1
    phi_root        domain, ζ^ℓ = 1, ζ ≠ 1 ⇒ Φ(ζ) = 0
    redP_hom        A ↦ Σ a_k ζ^k is a ring homomorphism ℤ[ζ_ℓ] → K
    redP_ex         p odd prime ≠ ℓ ⇒ ∃ finite field of characteristic p and a ring map ℤ[ζ_ℓ] → F with t ↦ ζ of order ℓ
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CycloRed

namespace LibPhiRed
open DetChain LibRing LibNewton LibCvAlg LibTPoly LibKumRing LibMonicQuot LibQuotEval LibCycloRed LibKumTower LibKumTowerList
  LibHeckeHom

/-- lower coefficients of Φ = x^(n+1) + x^n + … + 1 -/
def phig : Nat → Nat → Int
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, i + 1 => phig n i

theorem phig_supp : ∀ n, Supp LibInt.intR (phig n) (n + 1)
  | 0 => fun i hi => match i, hi with
    | 0, hi => absurd hi (Nat.not_succ_le_zero 0)
    | _ + 1, _ => rfl
  | n + 1 => fun i hi => match i, hi with
    | 0, hi => absurd hi (Nat.not_succ_le_zero _)
    | i + 1, hi => phig_supp n i (Nat.le_of_succ_le_succ hi)

theorem phig_one : ∀ n i, i ≤ n → phig n i = 1
  | 0, 0, _ => rfl
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, 0, _ => rfl
  | n + 1, i + 1, h => phig_one n i (Nat.le_of_succ_le_succ h)

/-- ℤ[ζ_ℓ], ℓ = n + 2 -/
def phiR (n : Nat) : CRing (TP Int n) := qR LibInt.intR n (phig n) (phig_supp n)

section Red
variable {R : Type} (K : CRing R)

theorem evS_ext_lt (f f' : Nat → Int) (ζ : R) : ∀ k, (∀ i, i < k → f i = f' i) → evS K (castZ K) ζ f k = evS K (castZ K) ζ f' k
  | 0, _ => rfl
  | k + 1, h => by
    show K.add (evS K (castZ K) ζ f k) (K.mul (castZ K (f k)) (pw K ζ k)) = K.add (evS K (castZ K) ζ f' k) (K.mul (castZ K (f' k)) (pw K ζ k))
    rw [evS_ext_lt f f' ζ k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

/-- **Geometric sum.** -/
theorem geo (ζ : R) : ∀ k, K.mul (sub K ζ K.one) (evS K (castZ K) ζ (fun _ => (1 : Int)) k) = sub K (pw K ζ k) K.one
  | 0 => by show K.mul (sub K ζ K.one) K.zero = sub K K.one K.one; lib_ring
  | k + 1 => by
    show K.mul (sub K ζ K.one) (K.add (evS K (castZ K) ζ (fun _ => (1 : Int)) k) (K.mul (K.add K.one K.zero) (pw K ζ k)))
      = sub K (K.mul (pw K ζ k) ζ) K.one
    rw [show K.mul (sub K ζ K.one) (K.add (evS K (castZ K) ζ (fun _ => (1 : Int)) k) (K.mul (K.add K.one K.zero) (pw K ζ k)))
        = K.add (K.mul (sub K ζ K.one) (evS K (castZ K) ζ (fun _ => (1 : Int)) k)) (K.mul (sub K ζ K.one) (pw K ζ k)) by
          generalize evS K (castZ K) ζ (fun _ => (1 : Int)) k = s; generalize pw K ζ k = w; lib_ring, geo ζ k]
    generalize pw K ζ k = w; lib_ring

/-- **Φ(ζ) = 0** for a root of unity ζ ≠ 1 in a domain. -/
theorem phi_root (hK : NoZD K) (n : Nat) (ζ : R) (hζ : pw K ζ (n + 2) = K.one) (h1 : ζ ≠ K.one) :
    K.add (evS K (castZ K) ζ (phig n) (n + 1)) (pw K ζ (n + 1)) = K.zero := by
  have e1 : evS K (castZ K) ζ (phig n) (n + 1) = evS K (castZ K) ζ (fun _ => (1 : Int)) (n + 1) :=
    evS_ext_lt K _ _ ζ (n + 1) (fun i hi => phig_one n i (Nat.le_of_lt_succ hi))
  have e2 : K.add (evS K (castZ K) ζ (fun _ => (1 : Int)) (n + 1)) (pw K ζ (n + 1))
      = evS K (castZ K) ζ (fun _ => (1 : Int)) (n + 2) := by
    show _ = K.add (evS K (castZ K) ζ (fun _ => (1 : Int)) (n + 1)) (K.mul (K.add K.one K.zero) (pw K ζ (n + 1)))
    generalize evS K (castZ K) ζ (fun _ => (1 : Int)) (n + 1) = s; generalize pw K ζ (n + 1) = w; lib_ring
  rw [e1, e2]
  have g := geo K ζ (n + 2)
  rw [hζ, show sub K K.one K.one = K.zero by lib_ring] at g
  cases hK _ _ g with
  | inl h => exact absurd (show ζ = K.one by rw [show ζ = K.add (sub K ζ K.one) K.one by lib_ring, h]; lib_ring) h1
  | inr h => exact h

/-- reduction ℤ[ζ_ℓ] → K -/
def redP (n : Nat) (ζ : R) (A : TP Int n) : R := evq LibInt.intR K (castZ K) ζ n A

/-- **Reduction is a ring homomorphism.** -/
theorem redP_hom (hK : NoZD K) (n : Nat) (ζ : R) (hζ : pw K ζ (n + 2) = K.one) (h1 : ζ ≠ K.one) :
    IsHom (phiR n) K (redP K n ζ) :=
  evq_hom LibInt.intR K (castZ K) (castZ_hom K) ζ n (phig n) (phig_supp n) (phi_root K hK n ζ hζ h1)

end Red

/-- **Reduction of ℤ[ζ_ℓ] modulo a prime above p** (p odd, ℓ = n + 2 prime ≠ p). -/
theorem redP_ex (m : Nat) (hp : LibZp.Prime1 (LibEulerCrit.k m)) (n : Nat) (hl : LibPrimePow.Prime (n + 2))
    (hne : n + 2 ≠ LibEulerCrit.k m + 1) :
    ∃ T : Type, ∃ G : FFData T, G.p1 = LibEulerCrit.k m ∧ ∃ ζ : T, pw G.K ζ (n + 2) = G.K.one ∧
      (∀ i, 0 < i → i < n + 2 → pw G.K ζ i ≠ G.K.one) ∧ IsHom (phiR n) G.K (redP G.K n ζ) := by
  obtain ⟨T, G, hpG, ζ, h1, h2, _⟩ := red_ex m hp (n + 1) hl hne
  have hz1 : ζ ≠ G.K.one := fun e => h2 1 (Nat.zero_lt_succ 0) (Nat.succ_lt_succ (Nat.zero_lt_succ n)) (by
    rw [e]; exact LibFermat.pw_one G.K 1)
  exact ⟨T, G, hpG, ζ, h1, h2, redP_hom G.K G.nozd n ζ h1 hz1⟩

end LibPhiRed

#print axioms LibPhiRed.geo
#print axioms LibPhiRed.phi_root
#print axioms LibPhiRed.redP_hom
#print axioms LibPhiRed.redP_ex

#print axioms LibPhiRed.phig_supp
#print axioms LibPhiRed.phig_one
#print axioms LibPhiRed.evS_ext_lt

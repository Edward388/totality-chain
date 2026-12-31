/-
  lib/CycloRed.lean — T46 shared library (G1602): reduction of ℤ[x]/(x^ℓ − 1) into a finite field, t ↦ ζ.

    cycg N          lower coefficients of x^(N+1) − 1
    cycR N          ℤ[x]/(x^(N+1) − 1)   (LibMonicQuot.qR over LibInt.intR)
    red F N ζ       A ↦ Σ a_k ζ^k ∈ F
    red_hom         ζ^(N+1) = 1 ⇒ red is a ring homomorphism (LibQuotEval.evq_hom, φ = castZ)
    red_t           red t = ζ (N ≥ 1)
    red_ex          p odd prime, ℓ = N + 1 prime ≠ p ⇒ ∃ finite field F of characteristic p, ζ ∈ F of order exactly ℓ,
                    and the ring map ℤ[x]/(x^ℓ − 1) → F, t ↦ ζ
    red_ex2         the same for p = 2 (ℓ odd)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.QuotEval
import lib.MuEll
import lib.F2Data
import lib.KumFrob

namespace LibCycloRed
open DetChain LibRing LibNewton LibCvAlg LibTPoly LibKumRing LibKumFrob LibMonicQuot LibQuotEval LibKumUnits LibKumTower
  LibKumTowerList

/-- lower coefficients of x^(N+1) − 1 -/
def cycg : Nat → Int
  | 0 => -1
  | _ + 1 => 0

theorem cycg_supp (N : Nat) : Supp LibInt.intR cycg (N + 1) := fun i hi =>
  match i, hi with
  | 0, hi => absurd hi (Nat.not_succ_le_zero N)
  | _ + 1, _ => rfl

/-- ℤ[x]/(x^(N+1) − 1) -/
def cycR (N : Nat) : CRing (TP Int N) := qR LibInt.intR N cycg (cycg_supp N)

/-- reduction t ↦ ζ -/
def red {R : Type} (K : CRing R) (N : Nat) (ζ : R) (A : TP Int N) : R := evq LibInt.intR K (castZ K) ζ N A

theorem hz_cyc {R : Type} (K : CRing R) (N : Nat) (ζ : R) (hζ : pw K ζ (N + 1) = K.one) :
    K.add (evS K (castZ K) ζ cycg (N + 1)) (pw K ζ (N + 1)) = K.zero := by
  have s1 : Supp LibInt.intR cycg 1 := fun i hi =>
    match i, hi with
    | 0, hi => absurd hi (Nat.not_succ_le_zero 0)
    | _ + 1, _ => rfl
  rw [evS_supp' LibInt.intR K (castZ K) (LibHeckeHom.castZ_hom K) ζ cycg s1 (Nat.succ_le_succ (Nat.zero_le N)), hζ]
  show K.add (K.add K.zero (K.mul (K.neg (K.add K.one K.zero)) K.one)) K.one = K.zero
  lib_ring

/-- **Reduction is a ring homomorphism.** -/
theorem red_hom {R : Type} (K : CRing R) (N : Nat) (ζ : R) (hζ : pw K ζ (N + 1) = K.one) :
    LibHeckeHom.IsHom (cycR N) K (red K N ζ) :=
  evq_hom LibInt.intR K (castZ K) (LibHeckeHom.castZ_hom K) ζ N cycg (cycg_supp N) (hz_cyc K N ζ hζ)

/-- **t ↦ ζ.** -/
theorem red_t {R : Type} (K : CRing R) (N : Nat) (hN : 1 ≤ N) (ζ : R) : red K N ζ (tt LibInt.intR N) = ζ := by
  obtain ⟨n, hn⟩ : ∃ n, N = n + 1 := match N, hN with | n + 1, _ => ⟨n, rfl⟩
  show evS K (castZ K) ζ (coeff LibInt.intR N (mono LibInt.intR N 1 1)) (N + 1) = ζ
  rw [evS_ext K (castZ K) ζ _ _ (coeff_mono LibInt.intR (1 : Int) hN), hn,
    show n + 1 + 1 = n + 1 + 1 from rfl]
  show evS K (castZ K) ζ (sh LibInt.intR (dl LibInt.intR 1)) (n + 1 + 1) = ζ
  rw [evS_sh LibInt.intR K (castZ K) (LibHeckeHom.castZ_hom K) ζ, evS_dl LibInt.intR K (castZ K) (LibHeckeHom.castZ_hom K) ζ]
  show K.mul ζ (K.add K.one K.zero) = ζ
  generalize ζ = a; lib_ring

/-- **Reduction into a finite field of characteristic p (p odd).** -/
theorem red_ex (m : Nat) (hp : LibZp.Prime1 (LibEulerCrit.k m)) (N : Nat) (hl : LibPrimePow.Prime (N + 1))
    (hne : N + 1 ≠ LibEulerCrit.k m + 1) :
    ∃ T : Type, ∃ G : FFData T, G.p1 = LibEulerCrit.k m ∧ ∃ ζ : T, pw G.K ζ (N + 1) = G.K.one ∧
      (∀ i, 0 < i → i < N + 1 → pw G.K ζ i ≠ G.K.one) ∧ LibHeckeHom.IsHom (cycR N) G.K (red G.K N ζ) := by
  obtain ⟨T, G, hpG, M, hM⟩ := LibMixTower.ell_any m hp N hl hne
  obtain ⟨ζ, h1, h2⟩ := LibMuEll.mu_ell G (N + 1) M hM
  exact ⟨T, G, hpG, ζ, h1, h2, red_hom G.K N ζ h1⟩

/-- **Reduction into a finite field of characteristic 2.** -/
theorem red_ex2 (N : Nat) (hl : LibPrimePow.Prime (N + 1)) (hne : N + 1 ≠ 2) :
    ∃ T : Type, ∃ G : FFData T, G.p1 = 1 ∧ ∃ ζ : T, pw G.K ζ (N + 1) = G.K.one ∧
      (∀ i, 0 < i → i < N + 1 → pw G.K ζ i ≠ G.K.one) ∧ LibHeckeHom.IsHom (cycR N) G.K (red G.K N ζ) := by
  obtain ⟨T, G, hpG, M, hM⟩ := LibF2Data.ell_two N hl hne
  obtain ⟨ζ, h1, h2⟩ := LibMuEll.mu_ell G (N + 1) M hM
  exact ⟨T, G, hpG, ζ, h1, h2, red_hom G.K N ζ h1⟩

end LibCycloRed

#print axioms LibCycloRed.red_hom
#print axioms LibCycloRed.red_t
#print axioms LibCycloRed.red_ex
#print axioms LibCycloRed.red_ex2

#print axioms LibCycloRed.cycg_supp
#print axioms LibCycloRed.hz_cyc

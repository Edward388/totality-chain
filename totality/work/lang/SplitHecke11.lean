/-
  lang/SplitHecke11 — T51 / G4 (b2), (E1b uniform) at every split prime: **the Hecke relation of η(z)²η(11z)² at
  every prime p = 2m + 3 ≠ 11 that is a norm p = N π from O = ℤ[θ]**:
    a(p · pM) + p a(M) = a(p) a(pM)   for every M,
    a(p N) = a(p) a(N)                 for every N prime to p.
  From π = (u, v): v ≢ 0 (else p² | N π = p), r = −u/v is a root of r² − r + 3 with φ₁(π) = u + v r = 0, and
  (1 − 2r)² = −11 ≢ 0 gives e.  Then the split Brandt rows lang/SplitRow11.row1_split (k₁ = k + 2) and
  lang/SplitRow11b.row2_split, the scaling terms (lang/ScaleRow11, lang/H2Count11), r₁ − r_A = 4a and
  lang/HeckeU3.hecke, as in lang/InertHecke11.
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import lang.SplitRow11
import lang.SplitRow11b
import lang.InertHecke11
import lang.G4b1c
import lib.RingTac
import lib.IntRing

namespace SplitHecke11

open FTAChain ZMod YMChain FiniteRecChain BijCount
open LibRing (castZ)
open Euc11 (en)
open HermRed (ml cj)
open SplitPhi11 (phi1)
open Iso11T2z (a S1 SA)

variable (m : Nat)

local notation "𝔽" => ring (2 * m + 1 + 1)

theorem c11_ne (h11 : 2 * m + 1 + 1 + 1 = 11 → False) : castZ (𝔽) 11 ≠ (𝔽).zero := fun e =>
  G4b1c.eleven_ne m h11 ((show G4Fix.eleven m = castZ (𝔽) 11 by unfold G4Fix.eleven; lib_ring).trans e)

/-- v ≢ 0 mod p for π = (u, v) of norm p. -/
theorem v_ne (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (π : Int × Int) (hπ : en π = ((2 * m + 1 + 1 + 1 : Nat) : Int)) : castZ (𝔽) π.2 ≠ (𝔽).zero := by
  intro hv
  have hn : CUnique11.nO m (RedO11.red m π) = (𝔽).zero := by
    rw [← RedO11.red_en, hπ, LiftC11.cz_p]
  have hu : castZ (𝔽) π.1 = (𝔽).zero := by
    have k : (𝔽).mul (castZ (𝔽) π.1) (castZ (𝔽) π.1) = (𝔽).zero := by
      calc _ = (𝔽).add (CUnique11.nO m (RedO11.red m π))
              ((𝔽).neg ((𝔽).mul (castZ (𝔽) π.2) ((𝔽).add (castZ (𝔽) π.1)
                ((𝔽).mul (castZ (𝔽) 3) (castZ (𝔽) π.2))))) := by
            show _ = (𝔽).add ((𝔽).add ((𝔽).add ((𝔽).mul (castZ (𝔽) π.1) (castZ (𝔽) π.1))
                ((𝔽).mul (castZ (𝔽) π.1) (castZ (𝔽) π.2))) ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul (castZ (𝔽) π.2) (castZ (𝔽) π.2))))
              ((𝔽).neg ((𝔽).mul (castZ (𝔽) π.2) ((𝔽).add (castZ (𝔽) π.1) ((𝔽).mul (castZ (𝔽) 3) (castZ (𝔽) π.2)))))
            lib_ring
        _ = (𝔽).zero := by rw [hn, hv]; lib_ring
    rcases G4Gen.mul_eq_zero m hpr _ _ k with h | h <;> exact h
  obtain ⟨q1, hq1⟩ := HasseDavenport.castZ_zero_dvd (2 * m + 1 + 1) _ hu
  obtain ⟨q2, hq2⟩ := HasseDavenport.castZ_zero_dvd (2 * m + 1 + 1) _ hv
  have he : ((2 * m + 1 + 1 + 1 : Nat) : Int) * (((2 * m + 1 + 1 + 1 : Nat) : Int) * en (q1, q2))
      = ((2 * m + 1 + 1 + 1 : Nat) : Int) * 1 := by
    obtain ⟨u, v⟩ := π
    have h1 : u = ((2 * m + 1 + 1 + 1 : Nat) : Int) * q1 := hq1
    have h2 : v = ((2 * m + 1 + 1 + 1 : Nat) : Int) * q2 := hq2
    calc _ = en (u, v) := by
          rw [h1, h2]
          generalize ((2 * m + 1 + 1 + 1 : Nat) : Int) = P
          show P * (P * (q1 * q1 + q1 * q2 + 3 * (q2 * q2))) = P * q1 * (P * q1) + P * q1 * (P * q2) + 3 * (P * q2 * (P * q2))
          lib_int
      _ = _ := by rw [hπ]; lib_int
  exact ScaleRow11.one_ne m (en (q1, q2)) (ScaleCnt11.cancel (2 * m + 1 + 1) _ _ he).symm

/-- **the root r = −u/v and the inverse e of 1 − 2r.** -/
theorem root_of (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (h11 : 2 * m + 1 + 1 + 1 = 11 → False)
    (π : Int × Int) (hπ : en π = ((2 * m + 1 + 1 + 1 : Nat) : Int)) :
    ∃ r e : Zp (2 * m + 1 + 1),
      (𝔽).add ((𝔽).add ((𝔽).mul r r) ((𝔽).neg r)) (castZ (𝔽) 3) = (𝔽).zero ∧
      (𝔽).mul e ((𝔽).add (𝔽).one ((𝔽).mul (castZ (𝔽) (-2)) r)) = (𝔽).one ∧
      phi1 (𝔽) r (RedO11.red m π) = (𝔽).zero := by
  have hv := v_ne m hpr π hπ
  have hn : CUnique11.nO m (RedO11.red m π) = (𝔽).zero := by
    rw [← RedO11.red_en, hπ, LiftC11.cz_p]
  have hn' : (𝔽).add ((𝔽).add ((𝔽).mul (castZ (𝔽) π.1) (castZ (𝔽) π.1)) ((𝔽).mul (castZ (𝔽) π.1) (castZ (𝔽) π.2)))
      ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul (castZ (𝔽) π.2) (castZ (𝔽) π.2))) = (𝔽).zero := hn
  have hiv := SplitCnt11.iv_mul m hpr _ hv
  have hvr : (𝔽).mul (castZ (𝔽) π.2) ((𝔽).mul ((𝔽).neg (castZ (𝔽) π.1)) (SplitCnt11.iv m (castZ (𝔽) π.2)))
      = (𝔽).neg (castZ (𝔽) π.1) := by
    calc _ = (𝔽).mul ((𝔽).neg (castZ (𝔽) π.1)) ((𝔽).mul (SplitCnt11.iv m (castZ (𝔽) π.2)) (castZ (𝔽) π.2)) := by lib_ring
      _ = _ := by rw [hiv]; lib_ring
  generalize hR : (𝔽).mul ((𝔽).neg (castZ (𝔽) π.1)) (SplitCnt11.iv m (castZ (𝔽) π.2)) = r at hvr
  have hr : (𝔽).add ((𝔽).add ((𝔽).mul r r) ((𝔽).neg r)) (castZ (𝔽) 3) = (𝔽).zero := by
    have k : (𝔽).mul ((𝔽).mul (castZ (𝔽) π.2) (castZ (𝔽) π.2)) ((𝔽).add ((𝔽).add ((𝔽).mul r r) ((𝔽).neg r)) (castZ (𝔽) 3))
        = (𝔽).zero := by
      calc _ = (𝔽).add ((𝔽).add ((𝔽).mul ((𝔽).mul (castZ (𝔽) π.2) r) ((𝔽).mul (castZ (𝔽) π.2) r))
                ((𝔽).neg ((𝔽).mul (castZ (𝔽) π.2) ((𝔽).mul (castZ (𝔽) π.2) r))))
              ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul (castZ (𝔽) π.2) (castZ (𝔽) π.2))) := by lib_ring
        _ = (𝔽).add ((𝔽).add ((𝔽).mul (castZ (𝔽) π.1) (castZ (𝔽) π.1)) ((𝔽).mul (castZ (𝔽) π.1) (castZ (𝔽) π.2)))
              ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul (castZ (𝔽) π.2) (castZ (𝔽) π.2))) := by rw [hvr]; lib_ring
        _ = (𝔽).zero := hn'
    rcases G4Gen.mul_eq_zero m hpr _ _ k with h | h
    · exfalso
      rcases G4Gen.mul_eq_zero m hpr _ _ h with h' | h' <;> exact hv h'
    · exact h
  have hd : (𝔽).add (𝔽).one ((𝔽).mul (castZ (𝔽) (-2)) r) ≠ (𝔽).zero := by
    intro hz
    have h1 := SplitPhi11.disc (𝔽) r hr
    rw [hz] at h1
    apply c11_ne m h11
    calc castZ (𝔽) 11 = (𝔽).neg (castZ (𝔽) (-11)) := by rw [HasseDavenport.castZ_neg]; lib_ring
      _ = (𝔽).neg ((𝔽).mul (𝔽).zero (𝔽).zero) := by rw [h1]
      _ = (𝔽).zero := by lib_ring
  refine ⟨r, SplitCnt11.iv m ((𝔽).add (𝔽).one ((𝔽).mul (castZ (𝔽) (-2)) r)), hr, SplitCnt11.iv_mul m hpr _ hd, ?_⟩
  show (𝔽).add (castZ (𝔽) π.1) ((𝔽).mul (castZ (𝔽) π.2) r) = (𝔽).zero
  rw [hvr]
  lib_ring

/-- k + 2 = k₁. -/
theorem conv (k S Q P : Int) : k * S + (P - 1 - k) * Q + 2 * S = (k + 2) * S + (P + 1 - (k + 2)) * Q := by lib_int

/-- the relation with eigenvalue k₁ − k₂ at a split prime. -/
theorem hecke_k (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (h11 : 2 * m + 1 + 1 + 1 = 11 → False)
    (π : Int × Int) (hπ : en π = ((2 * m + 1 + 1 + 1 : Nat) : Int)) :
    ∃ l : Int,
      (∀ M : Nat, a ((2 * m + 1 + 1 + 1) * ((2 * m + 1 + 1 + 1) * M)) + ((2 * m + 1 + 1 + 1 : Nat) : Int) * a M
          = l * a ((2 * m + 1 + 1 + 1) * M)) ∧
      (∀ N : Nat, (∀ K : Int, (N : Int) ≠ ((2 * m + 1 + 1 + 1 : Nat) : Int) * K) →
          a ((2 * m + 1 + 1 + 1) * N) + ((2 * m + 1 + 1 + 1 : Nat) : Int) * 0 = l * a N) := by
  obtain ⟨r, e, hr, he, h0⟩ := root_of m hpr h11 π hπ
  obtain ⟨k1, r1⟩ := SplitRow11.row1_split m hpr r e hr he π hπ h0
  obtain ⟨k2, r2⟩ := SplitRow11b.row2_split m hpr r e hr he π hπ h0
  refine ⟨(k1 + 2) - k2, fun M => ?_, fun N hN => ?_⟩
  · have q1 := (r1 ((2 * m + 1 + 1 + 1) * M)).trans (conv _ _ _ _)
    have q2 := r2 ((2 * m + 1 + 1 + 1) * M)
    rw [ScaleRow11.d_scale m M] at q1
    rw [H2Count11.d2_scale m M] at q2
    exact HeckeU3.hecke ((2 * m + 1 + 1 + 1 : Nat) : Int) (k1 + 2) k2 (S1 ((2 * m + 1 + 1 + 1) * ((2 * m + 1 + 1 + 1) * M))) (S1 M) (S1 ((2 * m + 1 + 1 + 1) * M)) (SA ((2 * m + 1 + 1 + 1) * ((2 * m + 1 + 1 + 1) * M))) (SA M) (SA ((2 * m + 1 + 1 + 1) * M))
      (a ((2 * m + 1 + 1 + 1) * ((2 * m + 1 + 1 + 1) * M))) (a M) (a ((2 * m + 1 + 1 + 1) * M)) q1 q2
      (InertHecke11.e4 _) (InertHecke11.e4 M) (InertHecke11.e4 _)
  · have q1 := (r1 N).trans (conv _ _ _ _)
    have q2 := r2 N
    rw [ScaleRow11.d_zero m N _ hN] at q1
    rw [H2Count11.d2_zero m N _ hN] at q2
    exact HeckeU3.hecke ((2 * m + 1 + 1 + 1 : Nat) : Int) (k1 + 2) k2 (S1 ((2 * m + 1 + 1 + 1) * N)) 0 (S1 N) (SA ((2 * m + 1 + 1 + 1) * N)) 0 (SA N)
      (a ((2 * m + 1 + 1 + 1) * N)) 0 (a N) q1 q2 (InertHecke11.e4 _) InertHecke11.zero4 (InertHecke11.e4 N)

/-- **the Hecke relation at a split prime, with eigenvalue a(p).** -/
theorem split_hecke (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (h11 : 2 * m + 1 + 1 + 1 = 11 → False)
    (π : Int × Int) (hπ : en π = ((2 * m + 1 + 1 + 1 : Nat) : Int)) :
    (∀ M : Nat, a ((2 * m + 1 + 1 + 1) * ((2 * m + 1 + 1 + 1) * M)) + ((2 * m + 1 + 1 + 1 : Nat) : Int) * a M
        = a (2 * m + 1 + 1 + 1) * a ((2 * m + 1 + 1 + 1) * M)) ∧
    (∀ N : Nat, (∀ K : Int, (N : Int) ≠ ((2 * m + 1 + 1 + 1 : Nat) : Int) * K) →
        a ((2 * m + 1 + 1 + 1) * N) = a (2 * m + 1 + 1 + 1) * a N) := by
  obtain ⟨l, h1, h2⟩ := hecke_k m hpr h11 π hπ
  have h0 := h2 1 (ScaleRow11.one_ne m)
  rw [InertHecke11.a_one, InertHecke11.p_one] at h0
  have hl := InertHecke11.ev l _ _ h0
  rw [← hl]
  refine ⟨h1, fun N hN => ?_⟩
  have e := h2 N hN
  calc a ((2 * m + 1 + 1 + 1) * N) = a ((2 * m + 1 + 1 + 1) * N) + ((2 * m + 1 + 1 + 1 : Nat) : Int) * 0 := by
        generalize a ((2 * m + 1 + 1 + 1) * N) = t
        generalize ((2 * m + 1 + 1 + 1 : Nat) : Int) = q
        lib_int
    _ = l * a N := e

end SplitHecke11

#print axioms SplitHecke11.c11_ne
#print axioms SplitHecke11.v_ne
#print axioms SplitHecke11.root_of
#print axioms SplitHecke11.conv
#print axioms SplitHecke11.hecke_k
#print axioms SplitHecke11.split_hecke

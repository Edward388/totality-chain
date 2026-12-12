/-
  lang/InertHecke11 — T51 / G4 (b2), (E1b uniform) at every inert prime: **the Hecke relation of η(z)²η(11z)² at
  every prime p = 2m + 3 with χ(−11)(p) = −1**:
    a(p · pM) + p a(M) = a(p) a(pM)   for every M,
    a(p N) = a(p) a(N)                 for every N prime to p.
  The two Brandt rows lang/InertRow11.row1 and lang/InertRow11b.row2 (with one k₁, k₂ for all N), the scaling terms
  lang/ScaleRow11, lang/H2Count11, the E1a relation r₁ − r_A = 4a (lang/Iso11T2z.e1a) and lang/HeckeU3.hecke give
  a(pN) + p a(N/p) = (k₁ − k₂) a(N); N = 1 (a(1) = 1) identifies k₁ − k₂ = a(p).
  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import lang.H2Count11
import lang.HeckeU3
import lib.IntRing

namespace InertHecke11

open FTAChain ZMod YMChain FiniteRecChain BijCount
open Iso11T2z (a S1 SA)

variable (m : Nat)

local notation "𝔽" => ring (2 * m + 1 + 1)

/-- r₁ − r_A = 4a. -/
theorem e4 (k : Nat) : S1 k - SA k = 4 * a k := by
  rw [Iso11T2z.e1a k]
  generalize SA k = s
  generalize a k = t
  lib_int

theorem zero4 : (0 : Int) - 0 = 4 * 0 := by lib_int

theorem a_one : a 1 = 1 := rfl

/-- the relation with eigenvalue k₁ − k₂. -/
theorem hecke_k (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (hin : QChar.chi m ((𝔽).neg (CountP.eleven m)) = -1) :
    ∃ l : Int,
      (∀ M : Nat, a ((2 * m + 1 + 1 + 1) * ((2 * m + 1 + 1 + 1) * M)) + ((2 * m + 1 + 1 + 1 : Nat) : Int) * a M
          = l * a ((2 * m + 1 + 1 + 1) * M)) ∧
      (∀ N : Nat, (∀ K : Int, (N : Int) ≠ ((2 * m + 1 + 1 + 1 : Nat) : Int) * K) →
          a ((2 * m + 1 + 1 + 1) * N) + ((2 * m + 1 + 1 + 1 : Nat) : Int) * 0 = l * a N) := by
  obtain ⟨k1, r1⟩ := InertRow11.row1 m hpr hin
  obtain ⟨k2, r2⟩ := InertRow11b.row2 m hpr hin
  refine ⟨k1 - k2, fun M => ?_, fun N hN => ?_⟩
  · have q1 := r1 ((2 * m + 1 + 1 + 1) * M)
    have q2 := r2 ((2 * m + 1 + 1 + 1) * M)
    rw [ScaleRow11.d_scale m M] at q1
    rw [H2Count11.d2_scale m M, H2Count11.ind_sa m] at q2
    exact HeckeU3.hecke ((2 * m + 1 + 1 + 1 : Nat) : Int) k1 k2 (S1 ((2 * m + 1 + 1 + 1) * ((2 * m + 1 + 1 + 1) * M))) (S1 M) (S1 ((2 * m + 1 + 1 + 1) * M)) (SA ((2 * m + 1 + 1 + 1) * ((2 * m + 1 + 1 + 1) * M))) (SA M) (SA ((2 * m + 1 + 1 + 1) * M))
      (a ((2 * m + 1 + 1 + 1) * ((2 * m + 1 + 1 + 1) * M))) (a M) (a ((2 * m + 1 + 1 + 1) * M)) q1 q2 (e4 _) (e4 M) (e4 _)
  · have q1 := r1 N
    have q2 := r2 N
    rw [ScaleRow11.d_zero m N _ hN] at q1
    rw [H2Count11.d2_zero m N _ hN, H2Count11.ind_sa m] at q2
    exact HeckeU3.hecke ((2 * m + 1 + 1 + 1 : Nat) : Int) k1 k2 (S1 ((2 * m + 1 + 1 + 1) * N)) 0 (S1 N) (SA ((2 * m + 1 + 1 + 1) * N)) 0 (SA N)
      (a ((2 * m + 1 + 1 + 1) * N)) 0 (a N) q1 q2 (e4 _) zero4 (e4 N)

/-- p · 1 = p. -/
theorem p_one : (2 * m + 1 + 1 + 1) * 1 = 2 * m + 1 + 1 + 1 := by lib_nat

theorem ev (l ap pz : Int) (h : ap + pz * 0 = l * 1) : l = ap := by
  calc l = l * 1 := by lib_int
    _ = ap + pz * 0 := h.symm
    _ = ap := by lib_int

/-- **the Hecke relation at an inert prime, with eigenvalue a(p).** -/
theorem inert_hecke (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (hin : QChar.chi m ((𝔽).neg (CountP.eleven m)) = -1) :
    (∀ M : Nat, a ((2 * m + 1 + 1 + 1) * ((2 * m + 1 + 1 + 1) * M)) + ((2 * m + 1 + 1 + 1 : Nat) : Int) * a M
        = a (2 * m + 1 + 1 + 1) * a ((2 * m + 1 + 1 + 1) * M)) ∧
    (∀ N : Nat, (∀ K : Int, (N : Int) ≠ ((2 * m + 1 + 1 + 1 : Nat) : Int) * K) →
        a ((2 * m + 1 + 1 + 1) * N) = a (2 * m + 1 + 1 + 1) * a N) := by
  obtain ⟨l, h1, h2⟩ := hecke_k m hpr hin
  have h0 := h2 1 (ScaleRow11.one_ne m)
  rw [a_one, p_one] at h0
  have hl := ev l _ _ h0
  rw [← hl]
  refine ⟨h1, fun N hN => ?_⟩
  have e := h2 N hN
  calc a ((2 * m + 1 + 1 + 1) * N) = a ((2 * m + 1 + 1 + 1) * N) + ((2 * m + 1 + 1 + 1 : Nat) : Int) * 0 := by
        generalize a ((2 * m + 1 + 1 + 1) * N) = t
        generalize ((2 * m + 1 + 1 + 1 : Nat) : Int) = q
        lib_int
    _ = l * a N := e

end InertHecke11

#print axioms InertHecke11.e4
#print axioms InertHecke11.zero4
#print axioms InertHecke11.a_one
#print axioms InertHecke11.hecke_k
#print axioms InertHecke11.p_one
#print axioms InertHecke11.ev
#print axioms InertHecke11.inert_hecke

/-
  lang/SplitRow11b — T51 / G4 (b2), (E1b uniform) row 2 at a split prime p = 2m + 3: **the Brandt row of the class A
  with one integer k for every N**:
    r_A(p N) + p · #{x : p | x, H₂ x = p N} = k r₁(N) + (p + 1 − k) r_A(N),
  the p − 1 ideals I_c (Q(c) = 0, lang/InertRow11b.types) and the two π-lattices M_π, M_π̄ (lang/PiA11.pa_type), each
  of type Λ or A.  Assembly: (L2) lang/DoubleCnt11b.double, (L3) lang/SplitSum11b.split_left2, (L5)
  lang/TypeSum11.type_sum, Σ_c [Q(c) = 0] = p − 1 (lang/SplitA11.wsum2), r_A(p N) = Σ [H₂ x = p N]
  (lang/H2Count11.ind_sa).
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.SplitSum11b
import lang.H2Count11
import lang.TypeSum11
import lib.IntRing

namespace SplitRow11b

open FTAChain ZMod YMChain FiniteRecChain BijCount
open LibRing (castZ)
open Euc11 (en)
open HermRed (ml cj)
open SplitPhi11 (phi1)

variable (m : Nat)

local notation "𝔽" => ring (2 * m + 1 + 1)

theorem fin2 (k S Q W P T1 T2 j1 j2 : Int) (hW : W = P - 1) (h1 : T1 = j1 * S + (1 - j1) * Q)
    (h2 : T2 = j2 * S + (1 - j2) * Q) :
    ZZ.add (ZZ.add (k * S + (W - k) * Q) T1) T2 = (k + j1 + j2) * S + (P + 1 - (k + j1 + j2)) * Q := by
  rw [hW, h1, h2]
  show k * S + (P - 1 - k) * Q + (j1 * S + (1 - j1) * Q) + (j2 * S + (1 - j2) * Q)
    = (k + j1 + j2) * S + (P + 1 - (k + j1 + j2)) * Q
  lib_int

theorem one_S (S Q : Int) : S = 1 * S + (1 - 1) * Q := by lib_int
theorem zero_S (S Q : Int) : Q = 0 * S + (1 - 0) * Q := by lib_int

/-- each π-lattice has one type for all N. -/
theorem pi_type (ρ : Int × Int) (hρ : en ρ = ((2 * m + 1 + 1 + 1 : Nat) : Int)) :
    ∃ j : Int, ∀ N : Nat, sumK ZZ (PiA11.PA m ρ N) (box4 (InertRow11b.B m N))
      = j * Iso11T2z.S1 N + (1 - j) * Iso11T2z.SA N := by
  have hb : ∀ (N : Nat) (u : P4), HermChange.Hi ((1 + 1 : Nat) : Int) (PiA11.cA ρ) ((PiA11.CA m : Nat) : Int) u.1 u.2 = (N : Int) →
      inB (InertRow11b.B m N) (PiA11.phiA m ρ u) := fun N u hu =>
    InertRow11b.hbox m N _ ((PiA11.h2_phiA m ρ hρ u).trans (by rw [hu]))
  rcases PiA11.pa_type m ρ hρ with h | h
  · exact ⟨1, fun N => (h N _ (hb N)).trans (one_S _ _)⟩
  · exact ⟨0, fun N => (h N _ (hb N)).trans (zero_S _ _)⟩

/-- **row 2 at a split prime.** -/
theorem row2_split (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (r e : Zp (2 * m + 1 + 1)) (hr : (𝔽).add ((𝔽).add ((𝔽).mul r r) ((𝔽).neg r)) (castZ (𝔽) 3) = (𝔽).zero)
    (he : (𝔽).mul e ((𝔽).add (𝔽).one ((𝔽).mul (castZ (𝔽) (-2)) r)) = (𝔽).one)
    (π : Int × Int) (hπ : en π = ((2 * m + 1 + 1 + 1 : Nat) : Int)) (h0 : phi1 (𝔽) r (RedO11.red m π) = (𝔽).zero) :
    ∃ k : Int, ∀ N : Nat,
      ZZ.add (Iso11T2z.SA ((2 * m + 1 + 1 + 1) * N))
          (ZZ.mul ((2 * m + 1 + 1 + 1 : Nat) : Int) (sumK ZZ (InertSum11b.D m N) (box4 (InertRow11b.B m N))))
        = k * Iso11T2z.S1 N + (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 - k) * Iso11T2z.SA N := by
  obtain ⟨k, hk⟩ := TypeSum11.type_sum (CountC11b.wc2 m) (InertRow11b.cnt m) Iso11T2z.S1 Iso11T2z.SA
    (InertRow11b.types m) (Pairs.pL m)
  obtain ⟨j1, hj1⟩ := pi_type m π hπ
  obtain ⟨j2, hj2⟩ := pi_type m (cj π) ((Ideal11.en_cj π).trans hπ)
  refine ⟨k + j1 + j2, fun N => ?_⟩
  calc ZZ.add (Iso11T2z.SA ((2 * m + 1 + 1 + 1) * N))
          (ZZ.mul ((2 * m + 1 + 1 + 1 : Nat) : Int) (sumK ZZ (InertSum11b.D m N) (box4 (InertRow11b.B m N))))
        = ZZ.add (sumK ZZ (DoubleCnt11b.ind m N) (box4 (InertRow11b.B m N)))
          (ZZ.mul ((2 * m + 1 + 1 + 1 : Nat) : Int) (sumK ZZ (InertSum11b.D m N) (box4 (InertRow11b.B m N)))) := by
          rw [H2Count11.ind_sa m N]
    _ = ZZ.add (ZZ.add (sumK ZZ (fun x => ZZ.mul (DoubleCnt11b.ind m N x) (DoubleCnt11b.cnt m x)) (box4 (InertRow11b.B m N)))
          (sumK ZZ (PiA11.PA m π N) (box4 (InertRow11b.B m N)))) (sumK ZZ (PiA11.PA m (cj π) N) (box4 (InertRow11b.B m N))) :=
          (SplitSum11b.split_left2 m hpr r e hr he π hπ h0 N (InertRow11b.B m N)).symm
    _ = ZZ.add (ZZ.add (sumK ZZ (fun c => ZZ.mul (CountC11b.wc2 m c) (InertRow11b.cnt m c N)) (Pairs.pL m))
          (sumK ZZ (PiA11.PA m π N) (box4 (InertRow11b.B m N)))) (sumK ZZ (PiA11.PA m (cj π) N) (box4 (InertRow11b.B m N))) := by
          rw [DoubleCnt11b.double m N (InertRow11b.B m N)]; rfl
    _ = ZZ.add (ZZ.add (k * Iso11T2z.S1 N + (sumK ZZ (CountC11b.wc2 m) (Pairs.pL m) - k) * Iso11T2z.SA N)
          (sumK ZZ (PiA11.PA m π N) (box4 (InertRow11b.B m N)))) (sumK ZZ (PiA11.PA m (cj π) N) (box4 (InertRow11b.B m N))) := by
          rw [hk N]
    _ = _ := fin2 _ _ _ _ _ _ _ j1 j2 (SplitA11.wsum2 m r e hr he hpr) (hj1 N) (hj2 N)

end SplitRow11b

#print axioms SplitRow11b.fin2
#print axioms SplitRow11b.one_S
#print axioms SplitRow11b.zero_S
#print axioms SplitRow11b.pi_type
#print axioms SplitRow11b.row2_split

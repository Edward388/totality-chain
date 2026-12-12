/-
  lang/SplitRow11 — T51 / G4 (b2), (E1b uniform) row 1 at a split prime p = 2m + 3: **the Brandt row with one integer
  k for every N**:
    r₁(p N) + p · #{x ∈ Λ : p | x, N x = p N} = k r₁(N) + (p − 1 − k) r_A(N) + 2 r₁(N),
  the p − 1 ideals I_c (N c = −1, each of type Λ or A: lang/InertRow11.types) and the two π-ideals πO ⊕ π̄O, π̄O ⊕ πO
  (type Λ: lang/PiCnt11.pi_count).  Assembly: (L2) lang/DoubleCnt11.double, (L3) lang/SplitSum11.split_left, (L5)
  lang/TypeSum11.type_sum, Σ_c [N c = −1] = p − 1 (lang/SplitSum11.wsum_split).
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.SplitSum11
import lang.TypeSum11
import lib.IntRing

namespace SplitRow11

open FTAChain ZMod YMChain FiniteRecChain BijCount
open LibRing (castZ)
open Euc11 (en)
open HermRed (ml cj)
open SplitPhi11 (phi1)

variable (m : Nat)

local notation "𝔽" => ring (2 * m + 1 + 1)

theorem fin (k S Q W P : Int) (hW : W = P - 1) :
    ZZ.add (ZZ.add (k * S + (W - k) * Q) S) S = k * S + (P - 1 - k) * Q + 2 * S := by
  rw [hW]
  show k * S + (P - 1 - k) * Q + S + S = k * S + (P - 1 - k) * Q + 2 * S
  lib_int

/-- **row 1 at a split prime.** -/
theorem row1_split (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (r e : Zp (2 * m + 1 + 1)) (hr : (𝔽).add ((𝔽).add ((𝔽).mul r r) ((𝔽).neg r)) (castZ (𝔽) 3) = (𝔽).zero)
    (he : (𝔽).mul e ((𝔽).add (𝔽).one ((𝔽).mul (castZ (𝔽) (-2)) r)) = (𝔽).one)
    (π : Int × Int) (hπ : en π = ((2 * m + 1 + 1 + 1 : Nat) : Int)) (h0 : phi1 (𝔽) r (RedO11.red m π) = (𝔽).zero) :
    ∃ k : Int, ∀ N : Nat,
      ZZ.add (Iso11T2z.S1 ((2 * m + 1 + 1 + 1) * N))
          (ZZ.mul ((2 * m + 1 + 1 + 1 : Nat) : Int) (sumK ZZ (InertSum11.D m N) (box4 (InertRow11.B m N))))
        = k * Iso11T2z.S1 N + (((2 * m + 1 + 1 + 1 : Nat) : Int) - 1 - k) * Iso11T2z.SA N + 2 * Iso11T2z.S1 N := by
  obtain ⟨k, hk⟩ := TypeSum11.type_sum (CountC11.wc m) (InertRow11.cnt m) Iso11T2z.S1 Iso11T2z.SA (InertRow11.types m)
    (Pairs.pL m)
  refine ⟨k, fun N => ?_⟩
  have e3 : sumK ZZ (DoubleCnt11.ind m N) (box4 (InertRow11.B m N)) = Iso11T2z.S1 ((2 * m + 1 + 1 + 1) * N) :=
    sumK_ext ZZ _ _ (fun _ => rfl) _
  have p1 : sumK ZZ (SplitSum11.P1 m π N) (box4 (InertRow11.B m N)) = Iso11T2z.S1 N :=
    PiCnt11.pi_count (2 * m + 1 + 1) N (InertRow11.B m N) π (cj π) hπ ((Euc11.en_cj π).trans hπ) (InertRow11.hbox m N)
  have p2 : sumK ZZ (SplitSum11.P2 m π N) (box4 (InertRow11.B m N)) = Iso11T2z.S1 N :=
    PiCnt11.pi_count (2 * m + 1 + 1) N (InertRow11.B m N) (cj π) π ((Euc11.en_cj π).trans hπ) hπ (InertRow11.hbox m N)
  calc ZZ.add (Iso11T2z.S1 ((2 * m + 1 + 1 + 1) * N))
          (ZZ.mul ((2 * m + 1 + 1 + 1 : Nat) : Int) (sumK ZZ (InertSum11.D m N) (box4 (InertRow11.B m N))))
        = ZZ.add (sumK ZZ (DoubleCnt11.ind m N) (box4 (InertRow11.B m N)))
          (ZZ.mul ((2 * m + 1 + 1 + 1 : Nat) : Int) (sumK ZZ (InertSum11.D m N) (box4 (InertRow11.B m N)))) := by rw [e3]
    _ = ZZ.add (ZZ.add (sumK ZZ (fun x => ZZ.mul (DoubleCnt11.ind m N x) (DoubleCnt11.cnt m x)) (box4 (InertRow11.B m N)))
          (sumK ZZ (SplitSum11.P1 m π N) (box4 (InertRow11.B m N)))) (sumK ZZ (SplitSum11.P2 m π N) (box4 (InertRow11.B m N))) :=
          (SplitSum11.split_left m hpr r e hr he π hπ h0 N (InertRow11.B m N)).symm
    _ = ZZ.add (ZZ.add (sumK ZZ (fun c => ZZ.mul (CountC11.wc m c) (InertRow11.cnt m c N)) (Pairs.pL m))
          (Iso11T2z.S1 N)) (Iso11T2z.S1 N) := by
          rw [DoubleCnt11.double m N (InertRow11.B m N), p1, p2]; rfl
    _ = ZZ.add (ZZ.add (k * Iso11T2z.S1 N + (sumK ZZ (CountC11.wc m) (Pairs.pL m) - k) * Iso11T2z.SA N)
          (Iso11T2z.S1 N)) (Iso11T2z.S1 N) := by rw [hk N]
    _ = _ := fin _ _ _ _ _ (SplitSum11.wsum_split m hpr r e hr he)

end SplitRow11

#print axioms SplitRow11.fin
#print axioms SplitRow11.row1_split

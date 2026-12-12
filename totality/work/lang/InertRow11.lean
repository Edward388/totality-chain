/-
  lang/InertRow11 — T51 / G4 (b2), (E1b uniform) row 1 at an inert prime p = 2m + 3 (χ(−11) = −1): **the Brandt row
  with one integer k for every N**:
    r₁(p N) + p · #{x ∈ Λ : p | x, N x = p N} = k r₁(N) + (p + 1 − k) r_A(N)      (r₁ = S1, r_A = SA).
  Assembly of the uniform Hecke steps: (L2) lang/DoubleCnt11.double, (L3) lang/InertSum11.inert_left, (L4)
  lang/TypeCnt11.type_count for each c with N c = −1 (lifted by lang/LiftC11.norm_lift), (L5) lang/TypeSum11.type_sum,
  and Σ_c [N c = −1] = p + 1 (lang/InertCnt11 at the zero vector).
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.InertSum11
import lang.TypeCnt11
import lang.TypeSum11
import lib.RingTac
import lib.IntRing

namespace InertRow11

open FTAChain ZMod YMChain FiniteRecChain BijCount
open LibRing (castZ)

variable (m : Nat)

local notation "𝔽" => ring (2 * m + 1 + 1)

/-- the box radius used for norm p N. -/
def B (N : Nat) : Nat := 192 * ((2 * m + 1 + 1 + 1) * N)

/-- the count of the ideal I_c at norm p N. -/
def cnt (c : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) (N : Nat) : Int :=
  sumK ZZ (IdealCnt11.P (2 * m + 1 + 1) N (LiftC11.lift m c)) (box4 (B m N))

theorem hbox (N : Nat) (x : P4) (h : ScaleCnt11.qn x = ((2 * m + 1 + 1 + 1 : Nat) : Int) * (N : Int)) :
    inB (B m N) x :=
  Iso11T2z.inB_mono (12 * ((2 * m + 1 + 1 + 1) * N)) (B m N) x (Iso11T2z.qn_inB ((2 * m + 1 + 1 + 1) * N) x h)
    (Iso11T2z.le_mul 12 192 _ (Iso11T2z.cle _ _ rfl))

/-- each admissible c has a type. -/
theorem types (c : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) :
    CountC11.wc m c = 0 ∨ (∀ N, cnt m c N = Iso11T2z.S1 N) ∨ (∀ N, cnt m c N = Iso11T2z.SA N) := by
  by_cases hw : CountC11.wc m c = 0
  · exact Or.inl hw
  · have hn : (𝔽).add (CUnique11.nO m c) (𝔽).one = (𝔽).zero := by
      by_cases k : (𝔽).add (CUnique11.nO m c) (𝔽).one = (𝔽).zero
      · exact k
      · exact absurd (by unfold CountC11.wc; exact Pairs.dg_zero _ _ k) hw
    obtain ⟨A, hA⟩ := LiftC11.norm_lift m c hn
    rcases TypeCnt11.type_count (2 * m + 1 + 1) A (LiftC11.lift m c) hA with h1 | h2
    · exact Or.inr (Or.inl (fun N => h1 N (B m N) (hbox m N)))
    · exact Or.inr (Or.inr (fun N => h2 N (B m N) (hbox m N)))

theorem mz (c : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) :
    CUnique11.mO m c ((𝔽).zero, (𝔽).zero) = ((𝔽).zero, (𝔽).zero) := by
  obtain ⟨c1, c2⟩ := c
  unfold CUnique11.mO
  exact Prod.ext (by show (𝔽).add ((𝔽).mul c1 (𝔽).zero) ((𝔽).neg ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul c2 (𝔽).zero))) = (𝔽).zero; lib_ring)
    (by show (𝔽).add ((𝔽).add ((𝔽).mul c1 (𝔽).zero) ((𝔽).mul c2 (𝔽).zero)) ((𝔽).mul c2 (𝔽).zero) = (𝔽).zero; lib_ring)

theorem n00 : (𝔽).add (CUnique11.nO m ((𝔽).zero, (𝔽).zero)) (CUnique11.nO m ((𝔽).zero, (𝔽).zero)) = (𝔽).zero := by
  show (𝔽).add ((𝔽).add ((𝔽).add ((𝔽).mul (𝔽).zero (𝔽).zero) ((𝔽).mul (𝔽).zero (𝔽).zero))
      ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul (𝔽).zero (𝔽).zero)))
    ((𝔽).add ((𝔽).add ((𝔽).mul (𝔽).zero (𝔽).zero) ((𝔽).mul (𝔽).zero (𝔽).zero))
      ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul (𝔽).zero (𝔽).zero))) = (𝔽).zero
  lib_ring

/-- **Σ_c [N c = −1] = p + 1 at an inert prime.** -/
theorem wsum (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (hin : QChar.chi m ((𝔽).neg (CountP.eleven m)) = -1) :
    sumK ZZ (CountC11.wc m) (Pairs.pL m) = ((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 := by
  have h := InertCnt11.inert_count m hpr hin ((𝔽).zero, (𝔽).zero) ((𝔽).zero, (𝔽).zero) (n00 m)
  rw [ite_pos' _ _ ⟨rfl, rfl⟩] at h
  rw [← h]
  exact sumK_ext ZZ _ _ (fun c => by
    rw [mz m c, Pairs.dg_one _ _ rfl]
    show CountC11.wc m c = CountC11.wc m c * 1
    generalize CountC11.wc m c = t
    lib_int) _

theorem fin (k S Q W P : Int) (hW : W = P + 1) : k * S + (W - k) * Q = k * S + (P + 1 - k) * Q := by
  rw [hW]

/-- **row 1 at an inert prime.** -/
theorem row1 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (hin : QChar.chi m ((𝔽).neg (CountP.eleven m)) = -1) :
    ∃ k : Int, ∀ N : Nat,
      ZZ.add (Iso11T2z.S1 ((2 * m + 1 + 1 + 1) * N))
          (ZZ.mul ((2 * m + 1 + 1 + 1 : Nat) : Int) (sumK ZZ (InertSum11.D m N) (box4 (B m N))))
        = k * Iso11T2z.S1 N + (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 - k) * Iso11T2z.SA N := by
  obtain ⟨k, hk⟩ := TypeSum11.type_sum (CountC11.wc m) (cnt m) Iso11T2z.S1 Iso11T2z.SA (types m) (Pairs.pL m)
  refine ⟨k, fun N => ?_⟩
  have e3 : sumK ZZ (DoubleCnt11.ind m N) (box4 (B m N)) = Iso11T2z.S1 ((2 * m + 1 + 1 + 1) * N) :=
    sumK_ext ZZ _ _ (fun _ => rfl) _
  calc ZZ.add (Iso11T2z.S1 ((2 * m + 1 + 1 + 1) * N))
          (ZZ.mul ((2 * m + 1 + 1 + 1 : Nat) : Int) (sumK ZZ (InertSum11.D m N) (box4 (B m N))))
        = ZZ.add (sumK ZZ (DoubleCnt11.ind m N) (box4 (B m N)))
          (ZZ.mul ((2 * m + 1 + 1 + 1 : Nat) : Int) (sumK ZZ (InertSum11.D m N) (box4 (B m N)))) := by rw [e3]
    _ = sumK ZZ (fun x => ZZ.mul (DoubleCnt11.ind m N x) (DoubleCnt11.cnt m x)) (box4 (B m N)) :=
          (InertSum11.inert_left m hpr hin N (B m N)).symm
    _ = sumK ZZ (fun c => ZZ.mul (CountC11.wc m c) (cnt m c N)) (Pairs.pL m) := DoubleCnt11.double m N (B m N)
    _ = k * Iso11T2z.S1 N + (sumK ZZ (CountC11.wc m) (Pairs.pL m) - k) * Iso11T2z.SA N := hk N
    _ = k * Iso11T2z.S1 N + (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 - k) * Iso11T2z.SA N :=
          fin _ _ _ _ _ (wsum m hpr hin)

end InertRow11

#print axioms InertRow11.B
#print axioms InertRow11.cnt
#print axioms InertRow11.hbox
#print axioms InertRow11.types
#print axioms InertRow11.mz
#print axioms InertRow11.n00
#print axioms InertRow11.wsum
#print axioms InertRow11.fin
#print axioms InertRow11.row1

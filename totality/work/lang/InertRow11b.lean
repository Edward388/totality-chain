/-
  lang/InertRow11b — T51 / G4 (b2), (E1b uniform) row 2 at an inert prime p = 2m + 3 (χ(−11) = −1): **the Brandt
  row of the class A with one integer k for every N**:
    #{x ∈ A : H₂ x = p N} + p · #{x ∈ A : p | x, H₂ x = p N} = k r₁(N) + (p + 1 − k) r_A(N),
  A = (O², H₂ = Hi(2, θ, 2)).  Same assembly as lang/InertRow11 with the conic Q(c) = 0 (lang/DoubleCnt11b,
  lang/InertSum11b, lang/TypeCnt11b, lang/RedQ11.q_lift, lang/TypeSum11) and the box bound lang/H2Bound11.
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.InertSum11b
import lang.TypeCnt11b
import lang.H2Bound11
import lang.TypeSum11
import lib.RingTac
import lib.IntRing

namespace InertRow11b

open FTAChain ZMod YMChain FiniteRecChain BijCount
open LibRing (castZ)

variable (m : Nat)

local notation "𝔽" => ring (2 * m + 1 + 1)

/-- the box radius used for norm p N. -/
def B (N : Nat) : Nat := 192 * ((2 * m + 1 + 1 + 1) * N)

/-- the count of the ideal I_c at norm p N. -/
def cnt (c : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) (N : Nat) : Int :=
  sumK ZZ (IdealCnt11b.P2 (2 * m + 1 + 1) N (LiftC11.lift m c)) (box4 (B m N))

theorem hbox (N : Nat) (x : P4) (h : IdealCnt11b.h2 x = ((2 * m + 1 + 1 + 1 : Nat) : Int) * (N : Int)) :
    inB (B m N) x :=
  Iso11T2z.inB_mono (120 * ((2 * m + 1 + 1 + 1) * N)) (B m N) x (H2Bound11.h2_inB ((2 * m + 1 + 1 + 1) * N) x h)
    (Iso11T2z.le_mul 120 192 _ (Iso11T2z.cle _ _ rfl))

/-- each admissible c has a type. -/
theorem types (c : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) :
    CountC11b.wc2 m c = 0 ∨ (∀ N, cnt m c N = Iso11T2z.S1 N) ∨ (∀ N, cnt m c N = Iso11T2z.SA N) := by
  by_cases hw : CountC11b.wc2 m c = 0
  · exact Or.inl hw
  · have hn : CountC11b.qO m c = (𝔽).zero := by
      by_cases k : CountC11b.qO m c = (𝔽).zero
      · exact k
      · exact absurd (by unfold CountC11b.wc2; exact Pairs.dg_zero _ _ k) hw
    obtain ⟨A, hA⟩ := RedQ11.q_lift m c hn
    rcases TypeCnt11b.type_count2 (2 * m + 1 + 1) A (LiftC11.lift m c) hA with h1 | h2
    · exact Or.inr (Or.inl (fun N => h1 N (B m N) (hbox m N)))
    · exact Or.inr (Or.inr (fun N => h2 N (B m N) (hbox m N)))

theorem mz (c : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) :
    CUnique11.mO m c ((𝔽).zero, (𝔽).zero) = ((𝔽).zero, (𝔽).zero) := by
  obtain ⟨c1, c2⟩ := c
  unfold CUnique11.mO
  exact Prod.ext (by show (𝔽).add ((𝔽).mul c1 (𝔽).zero) ((𝔽).neg ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul c2 (𝔽).zero))) = (𝔽).zero; lib_ring)
    (by show (𝔽).add ((𝔽).add ((𝔽).mul c1 (𝔽).zero) ((𝔽).mul c2 (𝔽).zero)) ((𝔽).mul c2 (𝔽).zero) = (𝔽).zero; lib_ring)

theorem n00 : CountC11b.h2O m ((𝔽).zero, (𝔽).zero) ((𝔽).zero, (𝔽).zero) = (𝔽).zero := by
  rw [InertCnt11b.h2_zero]
  show (𝔽).mul (castZ (𝔽) 2) ((𝔽).add ((𝔽).add ((𝔽).mul (𝔽).zero (𝔽).zero) ((𝔽).mul (𝔽).zero (𝔽).zero))
    ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul (𝔽).zero (𝔽).zero))) = (𝔽).zero
  lib_ring

/-- **Σ_c [Q c = 0] = p + 1 at an inert prime.** -/
theorem wsum (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (hin : QChar.chi m ((𝔽).neg (CountP.eleven m)) = -1) :
    sumK ZZ (CountC11b.wc2 m) (Pairs.pL m) = ((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 := by
  have h := InertCnt11b.inert_count2 m hpr hin ((𝔽).zero, (𝔽).zero) ((𝔽).zero, (𝔽).zero) (n00 m)
  rw [ite_pos' _ _ ⟨rfl, rfl⟩] at h
  rw [← h]
  exact sumK_ext ZZ _ _ (fun c => by
    rw [mz m c, Pairs.dg_one _ _ rfl]
    show CountC11b.wc2 m c = CountC11b.wc2 m c * 1
    generalize CountC11b.wc2 m c = t
    lib_int) _

theorem fin (k S Q W P : Int) (hW : W = P + 1) : k * S + (W - k) * Q = k * S + (P + 1 - k) * Q := by
  rw [hW]

/-- **row 2 at an inert prime** (the left side still in the H₂ coordinates of A = O²). -/
theorem row2 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (hin : QChar.chi m ((𝔽).neg (CountP.eleven m)) = -1) :
    ∃ k : Int, ∀ N : Nat,
      ZZ.add (sumK ZZ (DoubleCnt11b.ind m N) (box4 (B m N)))
          (ZZ.mul ((2 * m + 1 + 1 + 1 : Nat) : Int) (sumK ZZ (InertSum11b.D m N) (box4 (B m N))))
        = k * Iso11T2z.S1 N + (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 - k) * Iso11T2z.SA N := by
  obtain ⟨k, hk⟩ := TypeSum11.type_sum (CountC11b.wc2 m) (cnt m) Iso11T2z.S1 Iso11T2z.SA (types m) (Pairs.pL m)
  refine ⟨k, fun N => ?_⟩
  calc ZZ.add (sumK ZZ (DoubleCnt11b.ind m N) (box4 (B m N)))
          (ZZ.mul ((2 * m + 1 + 1 + 1 : Nat) : Int) (sumK ZZ (InertSum11b.D m N) (box4 (B m N))))
        = sumK ZZ (fun x => ZZ.mul (DoubleCnt11b.ind m N x) (DoubleCnt11b.cnt m x)) (box4 (B m N)) :=
          (InertSum11b.inert_left m hpr hin N (B m N)).symm
    _ = sumK ZZ (fun c => ZZ.mul (CountC11b.wc2 m c) (cnt m c N)) (Pairs.pL m) := DoubleCnt11b.double m N (B m N)
    _ = k * Iso11T2z.S1 N + (sumK ZZ (CountC11b.wc2 m) (Pairs.pL m) - k) * Iso11T2z.SA N := hk N
    _ = k * Iso11T2z.S1 N + (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 - k) * Iso11T2z.SA N :=
          fin _ _ _ _ _ (wsum m hpr hin)

end InertRow11b

#print axioms InertRow11b.B
#print axioms InertRow11b.cnt
#print axioms InertRow11b.hbox
#print axioms InertRow11b.types
#print axioms InertRow11b.mz
#print axioms InertRow11b.n00
#print axioms InertRow11b.wsum
#print axioms InertRow11b.fin
#print axioms InertRow11b.row2

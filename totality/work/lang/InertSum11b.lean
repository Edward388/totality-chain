/-
  lang/InertSum11b — T51 / G4 (b2), (E1b uniform) row 2 (class A, H₂ = Hi(2, θ, 2)), step (L3) at an inert prime
  p = 2m + 3 (χ(−11) = −1): **the left side of the double count is r_A(pN) + p · #{x ≡ 0 (mod p) : H₂ x = p N}**:
    Σ_{x ∈ box4 B} [H₂ x = p N] · cnt(x) = Σ_x [H₂ x = p N] + p · Σ_x [p | x ∧ H₂ x = p N],
  since H₂ x = p N gives H₂(ᾱ, β̄) = 0 in O/p (lang/RedQ11.iso2), so cnt(x) = 1, or p + 1 when x ≡ 0 (lang/InertCnt11b).
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.DoubleCnt11b
import lang.InertCnt11b
import lang.RedQ11
import lib.RingTac
import lib.IntRing

namespace InertSum11b

open FTAChain ZMod YMChain FiniteRecChain BijCount
open LibRing (castZ)
open ScaleCnt11 (dv4)

variable (m : Nat)

local notation "𝔽" => ring (2 * m + 1 + 1)

/-- the indicator of p | x and H₂ x = p N. -/
def D (N : Nat) (x : P4) : Int :=
  if dv4 (2 * m + 1 + 1) x ∧ IdealCnt11b.h2 x = ((2 * m + 1 + 1 + 1 : Nat) : Int) * (N : Int) then 1 else 0

theorem a1 (q : Int) : ZZ.mul 1 1 = ZZ.add 1 (ZZ.mul q 0) := by
  show (1 : Int) * 1 = 1 + q * 0; lib_int
theorem a2 (q : Int) : ZZ.mul 1 (q + 1) = ZZ.add 1 (ZZ.mul q 1) := by
  show (1 : Int) * (q + 1) = 1 + q * 1; lib_int
theorem a0 (q c : Int) : ZZ.mul 0 c = ZZ.add 0 (ZZ.mul q 0) := by
  show (0 : Int) * c = 0 + q * 0; lib_int

/-- x ≡ 0 mod p ⇔ both reductions vanish. -/
theorem dv_of (x : P4) (h : RedO11.red m x.1 = ((𝔽).zero, (𝔽).zero) ∧ RedO11.red m x.2 = ((𝔽).zero, (𝔽).zero)) :
    dv4 (2 * m + 1 + 1) x :=
  ⟨LiftC11.rs_of_cz m _ (congrArg Prod.fst h.1), LiftC11.rs_of_cz m _ (congrArg Prod.snd h.1),
   LiftC11.rs_of_cz m _ (congrArg Prod.fst h.2), LiftC11.rs_of_cz m _ (congrArg Prod.snd h.2)⟩

theorem of_dv (x : P4) (h : dv4 (2 * m + 1 + 1) x) :
    RedO11.red m x.1 = ((𝔽).zero, (𝔽).zero) ∧ RedO11.red m x.2 = ((𝔽).zero, (𝔽).zero) :=
  ⟨Prod.ext (LiftC11.cz_of_rs m _ h.1) (LiftC11.cz_of_rs m _ h.2.1),
   Prod.ext (LiftC11.cz_of_rs m _ h.2.2.1) (LiftC11.cz_of_rs m _ h.2.2.2)⟩

/-- **per vector**: [N x = p N] · cnt(x) = [N x = p N] + p · [p | x ∧ N x = p N]. -/
theorem per_x (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (hin : QChar.chi m ((𝔽).neg (CountP.eleven m)) = -1) (N : Nat) (x : P4) :
    ZZ.mul (DoubleCnt11b.ind m N x) (DoubleCnt11b.cnt m x)
      = ZZ.add (DoubleCnt11b.ind m N x) (ZZ.mul ((2 * m + 1 + 1 + 1 : Nat) : Int) (D m N x)) := by
  unfold DoubleCnt11b.ind D
  by_cases hq : IdealCnt11b.h2 x = ((2 * m + 1 + 1 + 1 : Nat) : Int) * (N : Int)
  · rw [ite_pos' _ _ hq]
    have hc : DoubleCnt11b.cnt m x = if RedO11.red m x.1 = ((𝔽).zero, (𝔽).zero) ∧ RedO11.red m x.2 = ((𝔽).zero, (𝔽).zero)
        then ((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 else 1 :=
      InertCnt11b.inert_count2 m hpr hin (RedO11.red m x.1) (RedO11.red m x.2) (RedQ11.iso2 m N x hq)
    rw [hc]
    by_cases hz : RedO11.red m x.1 = ((𝔽).zero, (𝔽).zero) ∧ RedO11.red m x.2 = ((𝔽).zero, (𝔽).zero)
    · rw [ite_pos' _ _ hz, ite_pos' _ _ ⟨dv_of m x hz, hq⟩]
      exact a2 _
    · rw [ite_neg' _ _ hz, ite_neg' _ _ (fun h => hz (of_dv m x h.1))]
      exact a1 _
  · rw [ite_neg' _ _ hq, ite_neg' _ _ (fun h => hq h.2)]
    exact a0 _ _

/-- **the inert left side (L3).** -/
theorem inert_left (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (hin : QChar.chi m ((𝔽).neg (CountP.eleven m)) = -1) (N B : Nat) :
    sumK ZZ (fun x => ZZ.mul (DoubleCnt11b.ind m N x) (DoubleCnt11b.cnt m x)) (box4 B)
      = ZZ.add (sumK ZZ (DoubleCnt11b.ind m N) (box4 B))
          (ZZ.mul ((2 * m + 1 + 1 + 1 : Nat) : Int) (sumK ZZ (D m N) (box4 B))) := by
  rw [sumK_ext ZZ _ _ (per_x m hpr hin N) (box4 B), sumK_add ZZ _ _ (box4 B), mul_sumK ZZ _ _ (box4 B)]

end InertSum11b

#print axioms InertSum11b.D
#print axioms InertSum11b.a1
#print axioms InertSum11b.a2
#print axioms InertSum11b.a0
#print axioms InertSum11b.dv_of
#print axioms InertSum11b.of_dv
#print axioms InertSum11b.per_x
#print axioms InertSum11b.inert_left

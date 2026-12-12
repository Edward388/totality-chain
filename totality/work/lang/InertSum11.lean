/-
  lang/InertSum11 — T51 / G4 (b2), (E1b uniform) step (L3) at an inert prime p = 2m + 3 (χ(−11) = −1): **the left
  side of the double count is r(pN) + p · #{x ≡ 0 (mod p) : N x = p N}**:
    Σ_{x ∈ box4 B} [N x = p N] · cnt(x) = Σ_x [N x = p N] + p · Σ_x [p | x ∧ N x = p N],
  since a vector of norm p N has N ᾱ + N β̄ = 0 in O/p, so cnt(x) = 1, or p + 1 when x ≡ 0 (lang/InertCnt11).
  The last sum is turned into r(N/p) by lang/ScaleCnt11.
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.DoubleCnt11
import lang.InertCnt11
import lib.RingTac
import lib.IntRing

namespace InertSum11

open FTAChain ZMod YMChain FiniteRecChain BijCount
open LibRing (castZ)
open ScaleCnt11 (qn dv4)

variable (m : Nat)

local notation "𝔽" => ring (2 * m + 1 + 1)

/-- the indicator of p | x and N x = p N. -/
def D (N : Nat) (x : P4) : Int :=
  if dv4 (2 * m + 1 + 1) x ∧ qn x = ((2 * m + 1 + 1 + 1 : Nat) : Int) * (N : Int) then 1 else 0

theorem a1 (q : Int) : ZZ.mul 1 1 = ZZ.add 1 (ZZ.mul q 0) := by
  show (1 : Int) * 1 = 1 + q * 0; lib_int
theorem a2 (q : Int) : ZZ.mul 1 (q + 1) = ZZ.add 1 (ZZ.mul q 1) := by
  show (1 : Int) * (q + 1) = 1 + q * 1; lib_int
theorem a0 (q c : Int) : ZZ.mul 0 c = ZZ.add 0 (ZZ.mul q 0) := by
  show (0 : Int) * c = 0 + q * 0; lib_int

/-- a vector of norm p N reduces to an isotropic pair: N ᾱ + N β̄ = 0. -/
theorem iso (N : Nat) (x : P4) (hq : qn x = ((2 * m + 1 + 1 + 1 : Nat) : Int) * (N : Int)) :
    (𝔽).add (CUnique11.nO m (RedO11.red m x.1)) (CUnique11.nO m (RedO11.red m x.2)) = (𝔽).zero := by
  rw [← RedO11.red_en, ← RedO11.red_en, ← RedO11.cz_add]
  show castZ (𝔽) (qn x) = (𝔽).zero
  rw [hq, RedO11.cz_mul, LiftC11.cz_p]
  lib_ring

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
    ZZ.mul (DoubleCnt11.ind m N x) (DoubleCnt11.cnt m x)
      = ZZ.add (DoubleCnt11.ind m N x) (ZZ.mul ((2 * m + 1 + 1 + 1 : Nat) : Int) (D m N x)) := by
  unfold DoubleCnt11.ind D
  by_cases hq : qn x = ((2 * m + 1 + 1 + 1 : Nat) : Int) * (N : Int)
  · rw [ite_pos' _ _ hq]
    have hc : DoubleCnt11.cnt m x = if RedO11.red m x.1 = ((𝔽).zero, (𝔽).zero) ∧ RedO11.red m x.2 = ((𝔽).zero, (𝔽).zero)
        then ((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 else 1 :=
      InertCnt11.inert_count m hpr hin (RedO11.red m x.1) (RedO11.red m x.2) (iso m N x hq)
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
    sumK ZZ (fun x => ZZ.mul (DoubleCnt11.ind m N x) (DoubleCnt11.cnt m x)) (box4 B)
      = ZZ.add (sumK ZZ (DoubleCnt11.ind m N) (box4 B))
          (ZZ.mul ((2 * m + 1 + 1 + 1 : Nat) : Int) (sumK ZZ (D m N) (box4 B))) := by
  rw [sumK_ext ZZ _ _ (per_x m hpr hin N) (box4 B), sumK_add ZZ _ _ (box4 B), mul_sumK ZZ _ _ (box4 B)]

end InertSum11

#print axioms InertSum11.D
#print axioms InertSum11.a1
#print axioms InertSum11.a2
#print axioms InertSum11.a0
#print axioms InertSum11.iso
#print axioms InertSum11.dv_of
#print axioms InertSum11.of_dv
#print axioms InertSum11.per_x
#print axioms InertSum11.inert_left

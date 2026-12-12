/-
  lang/DoubleCnt11b — T51 / G4 (b2), (E1b uniform) row 2 (class A, H₂ = Hi(2, θ, 2)), step (L2), the double count: **summing the per-vector count of
  admissible c over the vectors of norm p N equals summing, over c, the vectors of the ideal I_c of norm p N**:
    Σ_{x ∈ box4 B} [H₂ x = p N] · Σ_c [Q c = 0] [c β̄ = ᾱ]  =  Σ_c [Q c = 0] · Σ_{x ∈ box4 B} [x ∈ I_ĉ ∧ H₂ x = p N],
  with x = (α, β), bars = reduction mod p (RedO11.red), ĉ = LiftC11.lift c the integer lift, and membership in I_ĉ the
  divisibility test of IdealCnt11b.P2 (read off mod p by LiftC11.mem_red).  Termwise identity, then sumK_swap.
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.CountC11b
import lang.IdealCnt11b
import lang.LiftC11
import lang.IdealCnt11
import lib.IntRing

namespace DoubleCnt11b

open FTAChain ZMod YMChain FiniteRecChain BijCount

variable (m : Nat)

/-- the number of admissible c (Q c = 0) with c β̄ = ᾱ, for x = (α, β). -/
def cnt (x : P4) : Int :=
  sumK ZZ (fun c => ZZ.mul (CountC11b.wc2 m c) (delta ZZ (CUnique11.mO m c (RedO11.red m x.2)) (RedO11.red m x.1)))
    (Pairs.pL m)

/-- the indicator of H₂ x = p N, p = 2m + 3. -/
def ind (N : Nat) (x : P4) : Int := if IdealCnt11b.h2 x = ((2 * m + 1 + 1 + 1 : Nat) : Int) * (N : Int) then 1 else 0

theorem o1 (a : Int) : ZZ.mul 1 (ZZ.mul a 1) = ZZ.mul a 1 := by
  show (1 : Int) * (a * 1) = a * 1; lib_int
theorem o0 (a : Int) : ZZ.mul 1 (ZZ.mul a 0) = ZZ.mul a 0 := by
  show (1 : Int) * (a * 0) = a * 0; lib_int
theorem z1 (a b : Int) : ZZ.mul 0 (ZZ.mul a b) = ZZ.mul a 0 := by
  show (0 : Int) * (a * b) = a * 0; lib_int

/-- **termwise**: [H₂ x = p N] · [Q c = 0][c β̄ = ᾱ] = [Q c = 0] · [x ∈ I_ĉ ∧ H₂ x = p N]. -/
theorem term (N : Nat) (x : P4) (c : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) :
    ZZ.mul (ind m N x) (ZZ.mul (CountC11b.wc2 m c) (delta ZZ (CUnique11.mO m c (RedO11.red m x.2)) (RedO11.red m x.1)))
      = ZZ.mul (CountC11b.wc2 m c) (IdealCnt11b.P2 (2 * m + 1 + 1) N (LiftC11.lift m c) x) := by
  unfold ind IdealCnt11b.P2
  by_cases hq : IdealCnt11b.h2 x = ((2 * m + 1 + 1 + 1 : Nat) : Int) * (N : Int)
  · rw [ite_pos' _ _ hq]
    by_cases hm : RedO11.red m x.1 = CUnique11.mO m c (RedO11.red m x.2)
    · rw [Pairs.dg_one _ _ hm.symm, ite_pos' _ _ ⟨(LiftC11.mem_red m c x).2 hm, hq⟩]
      exact o1 _
    · rw [Pairs.dg_zero _ _ (fun e => hm e.symm), ite_neg' _ _ (fun h => hm ((LiftC11.mem_red m c x).1 h.1))]
      exact o0 _
  · rw [ite_neg' _ _ hq, ite_neg' _ _ (fun h => hq h.2)]
    exact z1 _ _

/-- the summand [Q c = 0] · [x ∈ I_ĉ ∧ H₂ x = p N]. -/
def G (N : Nat) (x : P4) (c : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) : Int :=
  ZZ.mul (CountC11b.wc2 m c) (IdealCnt11b.P2 (2 * m + 1 + 1) N (LiftC11.lift m c) x)

/-- **the double count (L2).** -/
theorem double (N B : Nat) :
    sumK ZZ (fun x => ZZ.mul (ind m N x) (cnt m x)) (box4 B)
      = sumK ZZ (fun c => ZZ.mul (CountC11b.wc2 m c) (sumK ZZ (IdealCnt11b.P2 (2 * m + 1 + 1) N (LiftC11.lift m c)) (box4 B)))
          (Pairs.pL m) := by
  calc sumK ZZ (fun x => ZZ.mul (ind m N x) (cnt m x)) (box4 B)
        = sumK ZZ (fun x => sumK ZZ (fun c => G m N x c) (Pairs.pL m)) (box4 B) :=
          sumK_ext ZZ _ _ (fun x => (mul_sumK ZZ _ _ _).trans (sumK_ext ZZ _ _ (fun c => term m N x c) _)) _
    _ = sumK ZZ (fun c => sumK ZZ (fun x => G m N x c) (box4 B)) (Pairs.pL m) := sumK_swap ZZ (G m N) (Pairs.pL m) (box4 B)
    _ = sumK ZZ (fun c => ZZ.mul (CountC11b.wc2 m c) (sumK ZZ (IdealCnt11b.P2 (2 * m + 1 + 1) N (LiftC11.lift m c)) (box4 B)))
          (Pairs.pL m) := sumK_ext ZZ _ _ (fun c => (mul_sumK ZZ _ _ _).symm) _

end DoubleCnt11b

#print axioms DoubleCnt11b.cnt
#print axioms DoubleCnt11b.ind
#print axioms DoubleCnt11b.o1
#print axioms DoubleCnt11b.o0
#print axioms DoubleCnt11b.z1
#print axioms DoubleCnt11b.term
#print axioms DoubleCnt11b.G
#print axioms DoubleCnt11b.double

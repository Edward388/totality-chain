/-
  lib/acc/AccFieldCost19.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F19: the modulus list
  Ms = msOf Gl Bd D N of the SYM function (AccFieldCost17), computed once in the build. Per layer it computes
  depth (2N) and depth (depth (2N)) by the bit search of AccAmpDepth (charged (bits + 1)² each: one power of 2 per
  step), sqNat (k+1) d (d squarings), 3^d (d products), aN d (5d products) and one power ^D by repeated squaring
  (2·depth D products), plus 4 bookkeeping steps:
      msE D N = (depth (2N) + 1)² + (depth2 N + 1)² + 7·depth2 N + 2·depth D + 4
  msCost follows the recursion of msOf; when every (D, N) it meets has depth (2N), depth2 N, depth D ≤ Z (msOK),
      msCost Gl Bd D N ≤ |Gl|·(2(Z + 1)² + 9Z + 4)                                             (msCost_le)
    msE, msCost, msOK, msE_le, msCost_le
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost18

namespace LibAccFieldCost19
open LibAccAmpDepth LibAccDepth2 LibAccDepthBd LibAccFoldI LibAccTopMajC

/-- the charged cost of one modulus entry. -/
def msE (D N : Nat) : Nat :=
  (depth (2 * N) + 1) * (depth (2 * N) + 1) + (depth2 N + 1) * (depth2 N + 1) + 7 * depth2 N + 2 * depth D + 4

/-- the charged cost of msOf, following its recursion. -/
def msCost : GL → List (Nat × Nat) → Nat → Nat → Nat
  | [], _, _, _ => 0
  | (_, _, _, _) :: Gl, Bd, D, N =>
    msE D N + msCost Gl (tlB Bd) (D * (3 ^ depth2 N * (hdB Bd).1)) (N * aN (depth2 N) (hdB Bd).2 ^ D)

/-- the depth bounds hold along the recursion. -/
def msOK (Z : Nat) : GL → List (Nat × Nat) → Nat → Nat → Prop
  | [], _, _, _ => True
  | (_, _, _, _) :: Gl, Bd, D, N => (depth (2 * N) ≤ Z ∧ depth2 N ≤ Z ∧ depth D ≤ Z) ∧
    msOK Z Gl (tlB Bd) (D * (3 ^ depth2 N * (hdB Bd).1)) (N * aN (depth2 N) (hdB Bd).2 ^ D)

theorem msE_le (Z D N : Nat) (h : depth (2 * N) ≤ Z ∧ depth2 N ≤ Z ∧ depth D ≤ Z) :
    msE D N ≤ 2 * ((Z + 1) * (Z + 1)) + 9 * Z + 4 := by
  obtain ⟨h1, h2, h3⟩ := h
  have a1 := Nat.mul_le_mul (Nat.succ_le_succ h1) (Nat.succ_le_succ h1)
  have a2 := Nat.mul_le_mul (Nat.succ_le_succ h2) (Nat.succ_le_succ h2)
  have a3 := Nat.mul_le_mul_left 7 h2
  have a4 := Nat.mul_le_mul_left 2 h3
  unfold msE
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a1 a2) a3) a4) 4)
    (Nat.le_of_eq ?_)
  generalize (Z + 1) * (Z + 1) = s
  lib_nat

/-- **The modulus list in the build.** -/
theorem msCost_le (Z : Nat) : ∀ (Gl : GL) (Bd : List (Nat × Nat)) (D N : Nat), msOK Z Gl Bd D N →
    msCost Gl Bd D N ≤ Gl.length * (2 * ((Z + 1) * (Z + 1)) + 9 * Z + 4)
  | [], _, _, _, _ => Nat.zero_le _
  | (_, _, _, _) :: Gl, Bd, D, N, h => by
    show msE D N + msCost Gl (tlB Bd) (D * (3 ^ depth2 N * (hdB Bd).1)) (N * aN (depth2 N) (hdB Bd).2 ^ D) ≤
      (Gl.length + 1) * (2 * ((Z + 1) * (Z + 1)) + 9 * Z + 4)
    rw [Nat.succ_mul]
    exact Nat.le_trans (Nat.add_le_add (msE_le Z D N h.1) (msCost_le Z Gl _ _ _ h.2))
      (Nat.le_of_eq (Nat.add_comm _ _))

end LibAccFieldCost19

#print axioms LibAccFieldCost19.msE_le
#print axioms LibAccFieldCost19.msCost_le

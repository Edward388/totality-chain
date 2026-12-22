/-
  lang/ShiftNEq — the iterated roots of lang/TiltShiftN componentwise (LGL P2d-3, K7c): (x^(1/l^i))_j = x_(j+i)
  (shiftN_at), so equal tilt sequences have equal roots (shiftN_eqT) and the sharp value of a root is the l^k-th power
  of the lift of x_(k+i) (sharp_shiftN_at).
    add_succ', shiftN_at, shiftN_eqT, sharp_shiftN_at
  Lean 4 core plus lang/TiltShiftN; proofs by hand (lib_nat), no axioms.
-/
import lang.TiltShiftN
import lib.Semi

namespace ShiftNEq

open LibInt (intR)
open NumField (ZP)
open AlgClos (Tower EltK EqK addK mulK powK)
open PowIterK (cast)
open TiltSharp (sharp)

theorem add_succ' (j i : Nat) : j + 1 + i = j + (i + 1) := by lib_nat

/-- **(x^(1/l^i))_j = x_(j+i).** -/
theorem shiftN_at {l : Nat} (T : Tower l) (x : Nat → EltK T 1) : ∀ i j, TiltShiftN.shiftN T i x j = x (j + i)
  | 0, _ => rfl
  | i + 1, j => (shiftN_at T x i (j + 1)).trans (congrArg x (add_succ' j i))

/-- **equal tilt sequences have equal iterated roots.** -/
theorem shiftN_eqT {l : Nat} (T : Tower l) (x y : Nat → EltK T 1) (h : Tilt.EqT T x y) :
    ∀ i, Tilt.EqT T (TiltShiftN.shiftN T i x) (TiltShiftN.shiftN T i y) := fun i j => by
  rw [shiftN_at T x i j, shiftN_at T y i j]
  exact h (j + i)

/-- **(x^(1/l^i))♯_k is the l^k-th power of the lift of x_(k+i).** -/
theorem sharp_shiftN_at {l : Nat} (T : Tower l) (x : Nat → EltK T 1) (i k : Nat) :
    sharp T (TiltShiftN.shiftN T i x) k = powK T (k + 1) (cast T 1 (k + 1) (x (k + i))) (l ^ k) := by
  show powK T (k + 1) (cast T 1 (k + 1) (TiltShiftN.shiftN T i x k)) (l ^ k) = _
  rw [shiftN_at T x i k]

end ShiftNEq

#print axioms ShiftNEq.add_succ'
#print axioms ShiftNEq.shiftN_at
#print axioms ShiftNEq.shiftN_eqT
#print axioms ShiftNEq.sharp_shiftN_at

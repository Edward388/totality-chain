/-
  lib/TlatUpMul.lean — T46 shared library: the operators U_n f(ω) = Σ_{b<n} f([[1, b], [0, n]] ω)
  (lib/TlatUp2.Uq) are multiplicative: U_p U_l = U_{p l}, hence U_p and U_l commute. No invariance of f is needed:
  [[1, b'], [0, l]] [[1, b], [0, p]] = [[1, p b' + b], [0, p l]] and (b, b') ↦ p b' + b is a bijection
  rng p × rng l → rng (p l).
    sum_blocks    Σ_{c < p l} F c = Σ_{b' < l} Σ_{b < p} F (p b' + b)
    u_mat         the matrix product above
    uq_mul        U_p (U_l f) = U_{p l} f
    uq_comm       U_p (U_l f) = U_l (U_p f)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatUp2

namespace LibTlatUpMul
open DetChain LibRing LibHamSplit LibSL2Z LibSum LibSemi LibHeckeLattice LibHeckeAct LibTlatUp2

theorem u_mat (p l b b' : Nat) : mmul Z (U 1 b' l) (U 1 b p) = U 1 (p * b' + b) (p * l) := by
  apply m2_ext
  · show Z.add (Z.mul Z.one Z.one) (Z.mul (b' : Int) Z.zero) = Z.one; lib_ring
  · show Z.add (Z.mul Z.one (b : Int)) (Z.mul (b' : Int) (p : Int)) = Z.add (Z.mul (p : Int) (b' : Int)) (b : Int)
    lib_ring
  · show Z.add (Z.mul Z.zero Z.one) (Z.mul (l : Int) Z.zero) = Z.zero; lib_ring
  · show Z.add (Z.mul Z.zero (b : Int)) (Z.mul (l : Int) (p : Int)) = Z.mul (p : Int) (l : Int); lib_ring

section
variable {V : Type} (K : CRing V)

theorem sum_blocks (p : Nat) (F : Nat → V) : ∀ l,
    sum (toSemi K) F (rng (p * l)) = sum (toSemi K) (fun b' => sum (toSemi K) (fun b => F (p * b' + b)) (rng p)) (rng l)
  | 0 => rfl
  | l + 1 => by
    rw [show rng (p * (l + 1)) = rng (p * l + p) from rfl, sum_rng_add, sum_blocks p F l, sum_rng_succ]

theorem uq_mul (p l : Nat) (f : V × V → V) (ω : V × V) : Uq K p (Uq K l f) ω = Uq K (p * l) f ω := by
  show sum (toSemi K) (fun b => sum (toSemi K) (fun b' => f (actC K (U 1 b' l) (actC K (U 1 b p) ω))) (rng l)) (rng p)
    = sum (toSemi K) (fun c => f (actC K (U 1 c (p * l)) ω)) (rng (p * l))
  rw [sum_blocks K p _ l, sum_swap (toSemi K)]
  refine sum_ext (toSemi K) _ _ (fun b' => sum_ext (toSemi K) _ _ (fun b => ?_) _) _
  rw [← actC_mul, u_mat]

theorem uq_comm (p l : Nat) (f : V × V → V) (ω : V × V) : Uq K p (Uq K l f) ω = Uq K l (Uq K p f) ω := by
  rw [uq_mul, uq_mul, Nat.mul_comm]
end

end LibTlatUpMul

#print axioms LibTlatUpMul.u_mat
#print axioms LibTlatUpMul.sum_blocks
#print axioms LibTlatUpMul.uq_mul
#print axioms LibTlatUpMul.uq_comm

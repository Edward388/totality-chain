/-
  lib/FpNormSolve.lean — T46 shared library: in F_p (p = 2m + 1; every element fixed by the Frobenius, no zero
  divisors, 1 ≠ 0) every element is x² − α y² for any α ≠ 0:
    shift_inj    s ≠ 0 ⇒ x ↦ c + s x² is injective on castN 0, …, castN m
    norm_solve   α ≠ 0 ⇒ ∀ β, ∃ x y, x² − α y² = β
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.QuatSym

namespace LibFpNormSolve
open DetChain LibRing

variable {R : Type} [DecidableEq R] (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

omit [DecidableEq R] in
include hp hc in
theorem shift_inj (hK : NoZD K) (h10 : K.one ≠ K.zero) (m : Nat) (hk : k = 2 * m) (c s : R) (hs : s ≠ K.zero)
    (i j : Nat) (hij : i < j) (hj : j ≤ m) :
    K.add c (K.mul s (K.mul (castN K i) (castN K i))) ≠ K.add c (K.mul s (K.mul (castN K j) (castN K j))) := by
  intro e
  apply LibSqList.sq_inj K k hp hc hK h10 m hk i j hij hj
  have e2 : K.mul s (K.add (K.mul (castN K i) (castN K i)) (K.neg (K.mul (castN K j) (castN K j)))) = K.zero := by
    calc K.mul s (K.add (K.mul (castN K i) (castN K i)) (K.neg (K.mul (castN K j) (castN K j))))
        = K.add (K.add c (K.mul s (K.mul (castN K i) (castN K i)))) (K.neg (K.add c (K.mul s (K.mul (castN K j) (castN K j))))) := by
          generalize K.mul (castN K i) (castN K i) = u; generalize K.mul (castN K j) (castN K j) = v; lib_ring
      _ = K.zero := by rw [e]; generalize K.add c (K.mul s (K.mul (castN K j) (castN K j))) = u; lib_ring
  cases hK _ _ e2 with
  | inl h => exact absurd h hs
  | inr h =>
    calc K.mul (castN K i) (castN K i)
        = K.add (K.add (K.mul (castN K i) (castN K i)) (K.neg (K.mul (castN K j) (castN K j)))) (K.mul (castN K j) (castN K j)) := by
          generalize K.mul (castN K i) (castN K i) = u; generalize K.mul (castN K j) (castN K j) = v; lib_ring
      _ = K.mul (castN K j) (castN K j) := by rw [h]; generalize K.mul (castN K j) (castN K j) = v; lib_ring

include hp hc in
/-- **Every element of F_p is x² − α y² (α ≠ 0).** -/
theorem norm_solve (hK : NoZD K) (h10 : K.one ≠ K.zero) (m : Nat) (hk : k = 2 * m)
    (hall : ∀ x : R, pw K x (k + 1) = x) (α : R) (hα : α ≠ K.zero) (β : R) :
    ∃ x y : R, K.add (K.mul x x) (K.neg (K.mul α (K.mul y y))) = β :=
  match LibSqMeet.meet K k hp hc hK h10 m hk hall (fun x => K.mul x x) (fun x => K.add β (K.mul α (K.mul x x)))
      (fun i j hij hj => LibSqList.sq_inj K k hp hc hK h10 m hk i j hij hj)
      (fun i j hij hj => shift_inj K k hp hc hK h10 m hk β α hα i j hij hj) with
  | ⟨i, j, _, _, e⟩ => ⟨castN K i, castN K j, by
      have e' : K.mul (castN K i) (castN K i) = K.add β (K.mul α (K.mul (castN K j) (castN K j))) := e
      rw [e']; generalize K.mul α (K.mul (castN K j) (castN K j)) = u; lib_ring⟩

end LibFpNormSolve

#print axioms LibFpNormSolve.shift_inj
#print axioms LibFpNormSolve.norm_solve

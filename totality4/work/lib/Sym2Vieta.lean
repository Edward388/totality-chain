/-
  lib/Sym2Vieta.lean — T46 shared library, cycle 461 (G123): root version of the symmetric-square Satake polynomial.

  Field, α, β such that λ₀ = α², λ₁ = αβ, λ₂ = β² are distinct, u = α² + αβ + β², d = αβ:
    sym2_root      λ_i is a root of x³ − u x² + d u x − d³             (polynomial identity)
    sym2_vieta     its coefficients (c₂ = −u, c₁ = du, c₀ = −d³) are the coefficients of Π(x − λ_i) (VietaFull.pl)
  (u = t² − d (t = α + β), so these agree with the coefficients of Sym2Satake·Sym2Euler.)
  Lean 4 core only, no axioms.
-/
import lib.Sym2Rec

namespace LibSym2Vieta
open DetChain LibRing LibSum LibSemi LibLegSum LibVietaFull

variable {R : Type} (K : CRing R) (α β : R)

def lam (i : Nat) : R := Nat.casesOn i (K.mul α α) (fun i' => Nat.casesOn i' (K.mul α β) (fun _ => K.mul β β))

def cs (i : Nat) : R :=
  let d := K.mul α β
  let u := K.add (K.add (K.mul α α) (K.mul α β)) (K.mul β β)
  Nat.casesOn i (K.neg (K.mul (K.mul d d) d)) (fun i' => Nat.casesOn i' (K.mul d u) (fun _ => K.neg u))

theorem sym2_root (i : Nat) (hi : i < 3) :
    K.add (pw K (lam K α β i) 3) (sum (toSemi K) (fun l => K.mul (cs K α β l) (pw K (lam K α β i) l)) (rng 3)) = K.zero := by
  rw [sum_rng_succ, sum_rng_succ, sum_rng_succ]
  rcases LibSym2.three i hi with rfl | rfl | rfl
  · show K.add (K.mul (K.mul (K.mul K.one (K.mul α α)) (K.mul α α)) (K.mul α α)) (K.add (K.add (K.add K.zero (K.mul (K.neg (K.mul (K.mul (K.mul α β) (K.mul α β)) (K.mul α β))) K.one)) (K.mul (K.mul (K.mul α β) (K.add (K.add (K.mul α α) (K.mul α β)) (K.mul β β))) (K.mul K.one (K.mul α α)))) (K.mul (K.neg (K.add (K.add (K.mul α α) (K.mul α β)) (K.mul β β))) (K.mul (K.mul K.one (K.mul α α)) (K.mul α α)))) = K.zero
    lib_ring
  · show K.add (K.mul (K.mul (K.mul K.one (K.mul α β)) (K.mul α β)) (K.mul α β)) (K.add (K.add (K.add K.zero (K.mul (K.neg (K.mul (K.mul (K.mul α β) (K.mul α β)) (K.mul α β))) K.one)) (K.mul (K.mul (K.mul α β) (K.add (K.add (K.mul α α) (K.mul α β)) (K.mul β β))) (K.mul K.one (K.mul α β)))) (K.mul (K.neg (K.add (K.add (K.mul α α) (K.mul α β)) (K.mul β β))) (K.mul (K.mul K.one (K.mul α β)) (K.mul α β)))) = K.zero
    lib_ring
  · show K.add (K.mul (K.mul (K.mul K.one (K.mul β β)) (K.mul β β)) (K.mul β β)) (K.add (K.add (K.add K.zero (K.mul (K.neg (K.mul (K.mul (K.mul α β) (K.mul α β)) (K.mul α β))) K.one)) (K.mul (K.mul (K.mul α β) (K.add (K.add (K.mul α α) (K.mul α β)) (K.mul β β))) (K.mul K.one (K.mul β β)))) (K.mul (K.neg (K.add (K.add (K.mul α α) (K.mul α β)) (K.mul β β))) (K.mul (K.mul K.one (K.mul β β)) (K.mul β β)))) = K.zero
    lib_ring

/-- **Sym² Satake coefficients = coefficients of Π(x − λ_i)** (λ distinct, field). -/
theorem sym2_vieta (hK : NoZD K) (h10 : K.one ≠ K.zero) (hinv : ∀ x : R, x ≠ K.zero → ∃ y, K.mul x y = K.one)
    (hdist : ∀ i j, i < 3 → j < 3 → i ≠ j → lam K α β i ≠ lam K α β j) (j : Nat) (hj : j < 3) :
    cs K α β j = pl K (lam K α β) 3 j :=
  vieta_full K hK h10 hinv (cs K α β) 2 (lam K α β) (fun i hi => sym2_root K α β i hi) hdist j hj

end LibSym2Vieta

#print axioms LibSym2Vieta.sym2_root
#print axioms LibSym2Vieta.sym2_vieta

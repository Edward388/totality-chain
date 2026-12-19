/-
  lib/PolWTeichS.lean — T46 shared library: the Teichmüller lift for window 1's polynomial Witt product over a
  commutative ring up to equivalence (lib/PolWSR, lib/WittMapS).
    teichO S x            (x, 0, 0, …) in the form of teichA of lang/ThetaL (if i == 0 then x else 0)
    teichO_eq             teichO = teich_s coordinatewise
    teichO_congr          equivalent x give equivalent lifts
    teichO_mul            [a] · [b] ≈ [a b] for the polynomial product
    teichO_one            [1] · x ≈ x
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolWSRing
import lib.WittMapS

namespace LibPolWTeichS
open DetChain LibRing LibZp LibCReal LibWittSR LibWittMapS LibPolWSR LibPolWSRing

variable {T : Type} (S : SRing T)

/-- (x, 0, 0, …) (as teichA in lang/ThetaL). -/
def teichO (x : T) : Nat → T := fun i => if i == 0 then x else S.zero

theorem teichO_eq (x : T) : ∀ i, teichO S x i = teich_s S x i
  | 0 => rfl
  | _ + 1 => rfl

theorem teichO_congr {a b : T} (h : S.eqv a b) : ∀ i, S.eqv (teichO S a i) (teichO S b i)
  | 0 => h
  | _ + 1 => S.refl _

variable {k : Nat} (hp : Prime1 (k + 1))

include hp in
/-- **[a] · [b] ≈ [a b].** -/
theorem teichO_mul (a b : T) (n : Nat) :
    S.eqv (wMulO S (k + 2) (teichO S a) (teichO S b) n) (teichO S (S.mul a b) n) := by
  refine S.trans (wMulO_eq hp S _ _ n) (S.trans (wmul_congr_s hp S (fun j => S.refl _) (fun j => S.refl _) n) ?_)
  rw [teichO_eq S (S.mul a b) n]
  refine S.trans ?_ (teich_mul_s hp S a b n)
  exact wmul_congr_s hp S (fun j => by rw [teichO_eq]; exact S.refl _) (fun j => by rw [teichO_eq]; exact S.refl _) n

include hp in
/-- **[1] · x ≈ x.** -/
theorem teichO_one (x : Nat → T) (n : Nat) : S.eqv (wMulO S (k + 2) (teichO S S.one) x n) (x n) := by
  refine S.trans (wMulO_eq hp S _ _ n) (S.trans (wmul_congr_s hp S (b' := x) (fun j => ?_) (fun j => S.refl _) n)
    (ws_one_mul hp S x n))
  cases j with
  | zero => exact S.refl _
  | succ j => exact S.refl _

end LibPolWTeichS

#print axioms LibPolWTeichS.teichO
#print axioms LibPolWTeichS.teichO_eq
#print axioms LibPolWTeichS.teichO_congr
#print axioms LibPolWTeichS.teichO_mul
#print axioms LibPolWTeichS.teichO_one

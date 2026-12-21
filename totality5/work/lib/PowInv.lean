/-
  lib/PowInv.lean — T46 shared library, cycle 241: inverse exponents (a·e ≡ 1 mod q − 1).

  If in a commutative ring K every nonzero x satisfies x^(n+1) = 1 (Fermat for finite-field data) and a·e = (n+1)t + 1, then
    pow_inv        (x^a)^e = x                       (all x)
    pow_inj        x^a = y^a ⇒ x = y
    pow_surj       ∀ y, ∃ x, x^a = y                 (x = y^e)
    sum_pow        Σ_x f(x^a) = Σ_x f(x)              (list els, LegSum.reindex_bij)
  (General version of agent1 lang/InertOdd3.cube_inv (3e = 4h + 1), agent2 bsd/CubeRoot.cube_inv (p = 6j + 5): cubing is a bijection for q ≡ 2 mod 3.)
  Lean 4 core only, no axioms.
-/
import lib.LegHasse

namespace LibPowInv
open DetChain LibRing LibSum LibSemi LibFFSum LibDist LibFFPoly LibPoly LibLegSum

variable {R : Type} (K : CRing R) (n : Nat) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one)

include hfer in
theorem pow_inv [DecidableEq R] (a e t : Nat) (hae : a * e = (n + 1) * t + 1) (x : R) : pw K (pw K x a) e = x := by
  rw [← LibEuler.pw_mul_r, hae]
  by_cases hx : x = K.zero
  · rw [hx]; show K.mul (pw K K.zero ((n + 1) * t)) K.zero = K.zero; lib_ring
  · show K.mul (pw K x ((n + 1) * t)) x = x
    rw [LibEuler.pw_mul_r, hfer x hx, LibFermat.pw_one]; exact K.one_mul x

include hfer in
theorem pow_inj [DecidableEq R] (a e t : Nat) (hae : a * e = (n + 1) * t + 1) (x y : R) (h : pw K x a = pw K y a) : x = y := by
  rw [← pow_inv K n hfer a e t hae x, h, pow_inv K n hfer a e t hae y]

include hfer in
theorem pow_surj [DecidableEq R] (a e t : Nat) (hae : a * e = (n + 1) * t + 1) (y : R) : ∃ x, pw K x a = y :=
  ⟨pw K y e, by rw [← LibEuler.pw_mul_r, Nat.mul_comm, LibEuler.pw_mul_r]; exact pow_inv K n hfer a e t hae y⟩

include hfer in
theorem sum_pow [DecidableEq R] (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els)
    (a e t : Nat) (hae : a * e = (n + 1) * t + 1) (f : R → R) :
    sum (toSemi K) (fun x => f (pw K x a)) els = sum (toSemi K) f els :=
  reindex_bij (toSemi K) els (fun z => onehot_dist_K K z els hd (hall z)) (fun x => pw K x a) (fun x => pw K x e)
    (fun x => by rw [← LibEuler.pw_mul_r, Nat.mul_comm, LibEuler.pw_mul_r]; exact pow_inv K n hfer a e t hae x)
    (fun x => pow_inv K n hfer a e t hae x) f

end LibPowInv

#print axioms LibPowInv.pow_inv
#print axioms LibPowInv.pow_inj
#print axioms LibPowInv.pow_surj
#print axioms LibPowInv.sum_pow

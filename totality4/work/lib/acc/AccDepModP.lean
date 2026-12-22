/-
  lib/acc/AccDepModP.lean — T46 shared library, P vs NP cell 5' (round 451, wall W60: linear Davenport over F_p).
  r + 1 vectors of length r over Z/p (p = k + 1 prime, given as Nat vectors A i j read mod p) have a nontrivial
  linear dependency with coefficients c i < p (dep_modp): LibVecDep.dep_of_more over the field LibMod.znR k, with an
  explicit inverse by bounded search (invZ, inv_spec) and the value bridge sum_val (the field sum of x i * A i j has
  value md p of the Nat sum natS). For p = 2 this is D(Z_2^r) <= r + 1; for p = 3 the coefficients 1, 2 are signs.
    natS, sum_val, invZ, inv_spec, one_ne, dep_modp
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.VecDep
import lib.ZpField
import lib.EulerCrit
import lib.acc.AccSpanLe
namespace LibAccDepModP
set_option autoImplicit false
open LibMod

/-- Nat sum over a list of indices. -/
def natS (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | a :: as => f a + natS f as

/-- The value of a field sum is the Nat sum mod p. -/
theorem sum_val (k : Nat) (x : Nat → ZN k) (a : Nat → Nat) : ∀ l : List Nat,
    (LibSum.sum (LibSum.toSemi (znR k)) (fun i => (znR k).mul (x i) (mk k (a i))) l).val
      = md (k + 1) (natS (fun i => (x i).val * a i) l)
  | [] => rfl
  | i :: l => by
    show md (k + 1) (md (k + 1) ((x i).val * md (k + 1) (a i))
        + (LibSum.sum (LibSum.toSemi (znR k)) (fun i => (znR k).mul (x i) (mk k (a i))) l).val)
      = md (k + 1) ((x i).val * a i + natS (fun i => (x i).val * a i) l)
    rw [sum_val k x a l, md_add_l (pos k), md_add_r (pos k),
      ← md_add_l (pos k) ((x i).val * md (k + 1) (a i)), md_mul_r (pos k), md_add_l (pos k)]

/-- An inverse by bounded search. -/
def invZ (k : Nat) (a : ZN k) : ZN k := mk k (LibAccSpanLe.fnd (fun y => md (k + 1) (a.val * y)) 1 (k + 1))

theorem one_val (k : Nat) (hk : 1 ≤ k) : ((znR k).one).val = 1 :=
  (md_of_lt (pos k) (Nat.succ_le_succ hk) : md (k + 1) 1 = 1)

theorem one_ne (k : Nat) (hk : 1 ≤ k) : (znR k).one ≠ (znR k).zero := fun h => by
  have e : ((znR k).one).val = ((znR k).zero).val := congrArg Subtype.val h
  rw [one_val k hk, LibZp.zero_val k] at e
  exact absurd e (by decide)

theorem inv_spec (k : Nat) (hk : 1 ≤ k) (hp : LibZp.Prime1 k) (a : ZN k) (ha : a ≠ (znR k).zero) :
    (znR k).mul a (invZ k a) = (znR k).one := by
  obtain ⟨y, hy⟩ := LibZp.zp_inv k hp a ha
  have e1 : md (k + 1) (a.val * y.val) = 1 := by
    have t : ((znR k).mul a y).val = ((znR k).one).val := congrArg Subtype.val hy
    rw [one_val k hk] at t; exact t
  have fs := LibAccSpanLe.fnd_spec (fun y => md (k + 1) (a.val * y)) 1 (k + 1) ⟨y.val, y.property, e1⟩
  apply ext k
  show md (k + 1) (a.val * md (k + 1) (LibAccSpanLe.fnd (fun y => md (k + 1) (a.val * y)) 1 (k + 1))) = ((znR k).one).val
  rw [md_mul_r (pos k), one_val k hk]
  exact fs.2

/-- **r + 1 vectors of length r over Z/p are dependent** (coefficients c i < p, not all zero). -/
theorem dep_modp (k : Nat) (hk : 1 ≤ k) (hp : LibZp.Prime1 k) (r : Nat) (A : Nat → Nat → Nat) :
    ∃ c : Nat → Nat, (∀ i, c i < k + 1) ∧ (∃ i, i < r + 1 ∧ c i ≠ 0) ∧
      ∀ j, j < r → md (k + 1) (natS (fun i => c i * A i j) (LibSum.rng (r + 1))) = 0 := by
  have dep := @LibVecDep.dep_of_more (ZN k) (LibEulerCrit.decZN k) (znR k) (LibZp.zp_noZD k hp) (one_ne k hk)
    (invZ k) (inv_spec k hk hp) r (fun i j => mk k (A i j))
  obtain ⟨x, ⟨i0, hi0, hx0⟩, hx⟩ := dep
  refine ⟨fun i => (x i).val, fun i => (x i).property, ⟨i0, hi0, fun h => hx0 (LibZp.eq_zero_of_val k h)⟩, ?_⟩
  intro j hj
  have e := congrArg Subtype.val (hx j hj)
  rw [sum_val k x (fun i => A i j)] at e
  exact e

end LibAccDepModP

#print axioms LibAccDepModP.sum_val
#print axioms LibAccDepModP.one_val
#print axioms LibAccDepModP.one_ne
#print axioms LibAccDepModP.inv_spec
#print axioms LibAccDepModP.dep_modp

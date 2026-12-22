/-
  lib/acc/AccTwistCap.lean — T46 shared library, P vs NP cell 5' (round 66): the Shannon cap for shared-variable
  constructions. Every function O of b variables has an ACC0 formula of size szA ≤ 5·2^b − 4 (Shannon expansion
  over the variables, AccMagDnf.sh with sumSz 0): twist_cap. So a "lower bound" principle for a target that lives on
  b shared variables (round 64 twist_ds: AND_i g(π_i x)) can never claim more than 5·2^b gates (no_lb_above);
  for twist_ds to give n^{2+δ} it must be used at t·L(g) ≤ 5·2^b, i.e. with b ≥ (2+δ) log n — the small-b data of
  round 64 sits below that point by construction.
    vsFrom, sum_vs, len_vs, map_vs   the variable list and its facts
    twist_cap, no_lb_above           the cap and its contrapositive
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMagDnf

namespace LibAccTwistCap
open Found.Pnp815 LibAccMagDnf

/-- the variables a, a+1, ..., a+k-1. -/
def vsFrom (a : Nat) : Nat → List AF
  | 0 => []
  | k + 1 => .var a :: vsFrom (a + 1) k

theorem sum_vs : ∀ (k a : Nat), sumSz (vsFrom a k) = 0
  | 0, _ => rfl
  | k + 1, a => by
    show szA (.var a) + sumSz (vsFrom (a + 1) k) = 0
    rw [sum_vs k (a + 1)]; rfl

theorem len_vs : ∀ (k a : Nat), (vsFrom a k).length = k
  | 0, _ => rfl
  | k + 1, a => congrArg Nat.succ (len_vs k (a + 1))

/-- the values of the variables a .. a+k-1. -/
def vals (x : Nat → Bool) (a : Nat) : Nat → List Bool
  | 0 => []
  | k + 1 => x a :: vals x (a + 1) k

theorem map_vs (x : Nat → Bool) : ∀ (k a : Nat), (vsFrom a k).map (evA x) = vals x a k
  | 0, _ => rfl
  | k + 1, a => by
    show evA x (.var a) :: (vsFrom (a + 1) k).map (evA x) = x a :: vals x (a + 1) k
    rw [map_vs x k (a + 1)]; rfl

/-- **Shannon cap.** Every function of b variables has a formula with szA + 4 ≤ 5·2^b. -/
theorem twist_cap (b : Nat) (O : List Bool → Bool) :
    ∃ f : AF, (∀ x, evA x f = O (vals x 0 b)) ∧ szA f + 4 ≤ 2 ^ b * 5 := by
  refine ⟨sh O (vsFrom 0 b), fun x => ?_, ?_⟩
  · rw [ev_sh, map_vs]
  · have h := sz_sh (vsFrom 0 b) O
    rw [len_vs, sum_vs] at h
    exact h

/-- **No lower bound above the cap.** No principle can show that every formula for a b-variable function has
    szA + 4 > 5·2^b. -/
theorem no_lb_above (b : Nat) (O : List Bool → Bool) :
    ¬ (∀ f : AF, (∀ x, evA x f = O (vals x 0 b)) → 2 ^ b * 5 < szA f + 4) :=
  fun h => match twist_cap b O with
    | ⟨f, hf, hs⟩ => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (h f hf) hs)

end LibAccTwistCap

#print axioms LibAccTwistCap.sum_vs
#print axioms LibAccTwistCap.len_vs
#print axioms LibAccTwistCap.map_vs
#print axioms LibAccTwistCap.twist_cap
#print axioms LibAccTwistCap.no_lb_above

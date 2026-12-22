/-
  lib/acc/AccProjClose.lean — T46 shared library, P vs NP cell 5' (round 219, route A of work/PNP_MAG.md: projection
  completeness towards Sig3Lang ∉ InAccD): ACC0 formulas of found/Pnp815 are closed under projections. A projection
  pr sends each variable i to a constant or a literal (pv). substA (sgm pr) f computes f at the projected input
  (proj_ev), its size is at most szA f + lvA f (proj_sz), its depth at most dpA f + 1 (proj_dp), and its MOD gates
  keep modulus ≤ M (proj_mod). So L ≤_proj L' with a formula for L' gives a formula for L of the same depth and
  modulus bound and at most twice the size: a lower bound for a language that projects to Sig3Lang transfers to
  Sig3Lang with the size composed with the projection length.
    PL, pv, sgm, ev_sgm, proj_ev, sz_sgm, proj_sz, dp_sgm, proj_dp, mod_sgm, proj_mod
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccCompose

namespace LibAccProjClose
open Found.Pnp815 LibAccModelTr LibAccCompose

/-- a projection value: a constant or a literal (sign, variable). -/
inductive PL where
  | cst : Bool → PL
  | lit : Bool → Nat → PL

/-- the value of a projection value at x. -/
def pv (x : Nat → Bool) : PL → Bool
  | .cst b => b
  | .lit true j => x j
  | .lit false j => !(x j)

/-- the formula of a projection value. -/
def sgm (pr : Nat → PL) (i : Nat) : AF :=
  match pr i with
  | .cst true => .andG .nil
  | .cst false => .orG .nil
  | .lit true j => .var j
  | .lit false j => .neg (.var j)

theorem ev_sgm (pr : Nat → PL) (x : Nat → Bool) (i : Nat) : evA x (sgm pr i) = pv x (pr i) := by
  unfold sgm
  match pr i with
  | .cst true => rfl
  | .cst false => rfl
  | .lit true _ => rfl
  | .lit false _ => rfl

/-- **The projected formula computes f at the projected input.** -/
theorem proj_ev (pr : Nat → PL) (x : Nat → Bool) (f : AF) :
    evA x (substA (sgm pr) f) = evA (fun i => pv x (pr i)) f := by
  rw [ev_sub]
  exact ev_congr _ _ (fun i => ev_sgm pr x i) f

theorem sz_sgm (pr : Nat → PL) (i : Nat) : szA (sgm pr i) ≤ 1 := by
  unfold sgm
  match pr i with
  | .cst true => exact Nat.le_refl 1
  | .cst false => exact Nat.le_refl 1
  | .lit true _ => exact Nat.zero_le 1
  | .lit false _ => exact Nat.le_refl 1

/-- **Size at most szA f + lvA f.** -/
theorem proj_sz (pr : Nat → PL) (f : AF) : szA (substA (sgm pr) f) ≤ szA f + lvA f := by
  have t := sz_sub (sgm pr) 1 (sz_sgm pr) f
  rw [Nat.mul_one] at t
  exact t

theorem dp_sgm (pr : Nat → PL) (i : Nat) : dpA (sgm pr i) ≤ 1 := by
  unfold sgm
  match pr i with
  | .cst true => exact Nat.le_refl 1
  | .cst false => exact Nat.le_refl 1
  | .lit true _ => exact Nat.zero_le 1
  | .lit false _ => exact Nat.zero_le 1

/-- **Depth at most dpA f + 1.** -/
theorem proj_dp (pr : Nat → PL) (f : AF) : dpA (substA (sgm pr) f) ≤ dpA f + 1 :=
  dp_sub (sgm pr) 1 (dp_sgm pr) f

theorem mod_sgm (pr : Nat → PL) (M i : Nat) : ModLe M (sgm pr i) := by
  unfold sgm
  match pr i with
  | .cst true => exact trivial
  | .cst false => exact trivial
  | .lit true _ => exact trivial
  | .lit false _ => exact trivial

/-- **MOD gates keep modulus ≤ M.** -/
theorem proj_mod (pr : Nat → PL) (M : Nat) (f : AF) (h : ModLe M f) : ModLe M (substA (sgm pr) f) :=
  mod_sub (sgm pr) M (mod_sgm pr M) f h

end LibAccProjClose

#print axioms LibAccProjClose.ev_sgm
#print axioms LibAccProjClose.proj_ev
#print axioms LibAccProjClose.sz_sgm
#print axioms LibAccProjClose.proj_sz
#print axioms LibAccProjClose.dp_sgm
#print axioms LibAccProjClose.proj_dp
#print axioms LibAccProjClose.mod_sgm
#print axioms LibAccProjClose.proj_mod

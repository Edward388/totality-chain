/-
  lib/acc/AccDepRed2.lean — T46 shared library, P vs NP cell 5' (round 1549, Q2d step 2 of form_of_comp). Weighted
  sums of AF formulas. For a list ps of (weight, formula) pairs, wsum x ps = sum of the weights of the true formulas.
  repL M ps repeats each formula (weight mod M) times, so its true count is wsum mod M (md_repL); zL ps lists the
  negations of the formulas with nonzero weight, so their AND is [wsum = 0] (ev_zero); clsT M r b ps tests
  (wsum mod M, [wsum = 0]) = (r, b) (ev_clsT). A CompG gate value g (s mod M, [s = 0]) is fixed by which clsT holds.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDepRed1
namespace LibAccDepRed2
set_option autoImplicit false
open Found.Pnp815 (AF AFL evA allA)
open LibMod (md md_lt md_add md_add_l md_add_r md_md md_mul_l)
open LibAccMod9 (cntN)
open LibAccDepRed1 (tt rep cnt_rep_t cnt_rep_f resT ev_resT)

/-- the weight of f if f is true, else 0. -/
def wv (x : Nat → Bool) (c : Nat) (f : AF) : Nat := match evA x f with
  | true => c
  | false => 0

def wsum (x : Nat → Bool) : List (Nat × AF) → Nat
  | [] => 0
  | (c, f) :: ps => wv x c f + wsum x ps

def repL (M : Nat) : List (Nat × AF) → AFL
  | [] => .nil
  | (c, f) :: ps => rep (md M c) f (repL M ps)

theorem cnt_rep (x : Nat → Bool) (f : AF) (l : AFL) (c : Nat) : cntN x (rep c f l) = wv x c f + cntN x l := by
  unfold wv
  cases hf : evA x f
  · rw [cnt_rep_f x f hf l c, Nat.zero_add]
  · exact cnt_rep_t x f hf l c

theorem wv_md (x : Nat → Bool) (M c : Nat) (f : AF) (hM : 0 < M) : md M (wv x (md M c) f) = md M (wv x c f) := by
  unfold wv
  cases evA x f
  · rfl
  · exact md_md hM c

/-- **md_repL**: the true count of repL M ps is wsum mod M. -/
theorem md_repL (x : Nat → Bool) (M : Nat) (hM : 0 < M) : ∀ ps : List (Nat × AF),
    md M (cntN x (repL M ps)) = md M (wsum x ps)
  | [] => rfl
  | (c, f) :: ps => by
    show md M (cntN x (rep (md M c) f (repL M ps))) = md M (wv x c f + wsum x ps)
    rw [cnt_rep, md_add hM, md_repL x M hM ps, wv_md x M c f hM, ← md_add hM]

/-- negations of the formulas with nonzero weight. -/
def zL : List (Nat × AF) → AFL
  | [] => .nil
  | (0, _) :: ps => zL ps
  | (_ + 1, f) :: ps => .cons (.neg f) (zL ps)

/-- **ev_zero**: the AND of zL ps is [wsum = 0]. -/
theorem ev_zero (x : Nat → Bool) : ∀ ps : List (Nat × AF), allA x (zL ps) = Nat.beq (wsum x ps) 0
  | [] => rfl
  | (0, f) :: ps => by
    show allA x (zL ps) = Nat.beq (wv x 0 f + wsum x ps) 0
    have e : wv x 0 f = 0 := by unfold wv; cases evA x f <;> rfl
    rw [e, Nat.zero_add]
    exact ev_zero x ps
  | (c + 1, f) :: ps => by
    show (!(evA x f) && allA x (zL ps)) = Nat.beq (wv x (c + 1) f + wsum x ps) 0
    rw [ev_zero x ps]
    unfold wv
    cases evA x f
    · show Nat.beq (wsum x ps) 0 = Nat.beq (0 + wsum x ps) 0
      rw [Nat.zero_add]
    · show false = Nat.beq (c + 1 + wsum x ps) 0
      rw [Nat.add_right_comm]
      rfl

def zsel (ps : List (Nat × AF)) : Bool → AF
  | true => .andG (zL ps)
  | false => .neg (.andG (zL ps))

/-- the class test: (wsum mod M, [wsum = 0]) = (r, b). -/
def clsT (M r : Nat) (b : Bool) (ps : List (Nat × AF)) : AF :=
  .andG (.cons (resT M r (repL M ps)) (.cons (zsel ps b) .nil))

theorem bq (a b : Bool) : (match b with | true => a | false => !a) = (a == b) := by
  cases a <;> cases b <;> rfl

/-- **ev_clsT**: clsT M r b ps is true exactly when wsum mod M is r and [wsum = 0] is b. -/
theorem ev_clsT (x : Nat → Bool) (M r : Nat) (hr : r < M) (b : Bool) (ps : List (Nat × AF)) :
    evA x (clsT M r b ps) = (Nat.beq (md M (wsum x ps)) r && (Nat.beq (wsum x ps) 0 == b)) := by
  have hM : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le r) hr
  have e1 : evA x (resT M r (repL M ps)) = Nat.beq (md M (wsum x ps)) r := by
    rw [ev_resT x M r hr, md_repL x M hM ps]
  have e2 : evA x (zsel ps b) = (Nat.beq (wsum x ps) 0 == b) := by
    rw [← bq]
    cases b
    · show (!(allA x (zL ps))) = !(Nat.beq (wsum x ps) 0)
      rw [ev_zero]
    · exact ev_zero x ps
  show (evA x (resT M r (repL M ps)) && (evA x (zsel ps b) && true)) = _
  rw [e1, e2]
  cases (Nat.beq (wsum x ps) 0 == b) <;> rfl

end LibAccDepRed2

#print axioms LibAccDepRed2.cnt_rep
#print axioms LibAccDepRed2.wv_md
#print axioms LibAccDepRed2.md_repL
#print axioms LibAccDepRed2.ev_zero
#print axioms LibAccDepRed2.bq
#print axioms LibAccDepRed2.ev_clsT

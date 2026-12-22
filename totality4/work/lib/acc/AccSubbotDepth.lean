/-
  lib/acc/AccSubbotDepth.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 180 (wall W35, attack W35b):
  depth for De Morgan formulas. DB F d says F has depth at most d; then lv F ≤ 2^d (lv_le_pow). The Karchmer-Wigderson
  walk kw x y F descends from the root to a leaf, keeping an input that F accepts on one side and one it rejects on the
  other, and returns a variable where they differ (kw_spec) after at most d steps (kw_steps). With the parity and
  Andreev bounds this gives depth lower bounds: (m+1)^3 ≤ 4^d for parity (par_depth) and Y^2 m^3 ≤ 4·4^d·(m−k)^3 for
  the Andreev family (andreev_depth).
    DB, pick, kw, kwS, pow_pos2, and_l, and_r, or_l, or_r, lv_le_pow, kw_spec, kw_steps, par_depth, andreev_depth
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccAndreevClean
import lib.acc.AccSubbotLb

namespace LibAccSubbotDepth
open LibAccBitSearch LibAccSubbot LibAccSubbotNf LibAccSubbotPar LibAccSubbotLb LibAccSubbotIter LibAccAndreevFam
open LibAccAndreevCount LibAccAndreevKD LibAccAndreevClean

/-- F has depth at most d. -/
def DB : BF → Nat → Prop
  | .lit _ _, _ => True
  | .and f g, d => match d with
    | 0 => False
    | e + 1 => DB f e ∧ DB g e
  | .or f g, d => match d with
    | 0 => False
    | e + 1 => DB f e ∧ DB g e

def pick (c : Bool) (a b : Nat) : Nat := match c with
  | true => b
  | false => a

/-- the Karchmer-Wigderson walk: x is accepted, y rejected. -/
def kw (x y : Nat → Bool) : BF → Nat
  | .lit j _ => j
  | .and f g => pick (ev y f) (kw x y f) (kw x y g)
  | .or f g => pick (ev x f) (kw x y g) (kw x y f)

/-- number of steps of the walk. -/
def kwS (x y : Nat → Bool) : BF → Nat
  | .lit _ _ => 0
  | .and f g => pick (ev y f) (kwS x y f) (kwS x y g) + 1
  | .or f g => pick (ev x f) (kwS x y g) (kwS x y f) + 1

theorem and_l : ∀ a b : Bool, (a && b) = true → a = true
  | true, _, _ => rfl
  | false, _, h => Bool.noConfusion h

theorem and_r : ∀ a b : Bool, (a && b) = true → b = true
  | true, _, h => h
  | false, _, h => Bool.noConfusion h

theorem or_l : ∀ a b : Bool, (a || b) = false → a = false
  | false, _, _ => rfl
  | true, _, h => Bool.noConfusion h

theorem or_r : ∀ a b : Bool, (a || b) = false → b = false
  | false, _, h => h
  | true, _, h => Bool.noConfusion h

theorem pow_pos2 : ∀ d : Nat, 1 ≤ 2 ^ d
  | 0 => Nat.le_refl 1
  | e + 1 => by
    show 1 ≤ 2 ^ e * 2
    exact Nat.le_trans (pow_pos2 e) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ (Nat.le_succ 1)))

theorem lv_le_pow : ∀ (F : BF) (d : Nat), DB F d → lv F ≤ 2 ^ d
  | .lit _ _, d, _ => pow_pos2 d
  | .and f g, 0, h => False.elim h
  | .or f g, 0, h => False.elim h
  | .and f g, e + 1, h => by
    show lv f + lv g ≤ 2 ^ e * 2
    have e2 : 2 ^ e * 2 = 2 ^ e + 2 ^ e := by
      generalize 2 ^ e = q
      lib_nat
    rw [e2]
    exact Nat.add_le_add (lv_le_pow f e h.1) (lv_le_pow g e h.2)
  | .or f g, e + 1, h => by
    show lv f + lv g ≤ 2 ^ e * 2
    have e2 : 2 ^ e * 2 = 2 ^ e + 2 ^ e := by
      generalize 2 ^ e = q
      lib_nat
    rw [e2]
    exact Nat.add_le_add (lv_le_pow f e h.1) (lv_le_pow g e h.2)

/-- the walk ends at a variable where x and y differ. -/
theorem kw_spec (x y : Nat → Bool) : ∀ F : BF, ev x F = true → ev y F = false → x (kw x y F) ≠ y (kw x y F)
  | .lit j b, hx, hy => by
    show x j ≠ y j
    intro h
    match b, hx, hy with
    | true, hx, hy =>
      have hx' : x j = true := hx
      have hy' : y j = false := hy
      rw [h, hy'] at hx'
      exact Bool.noConfusion hx'
    | false, hx, hy =>
      have hx' : (!x j) = true := hx
      have hy' : (!y j) = false := hy
      rw [h] at hx'
      rw [hx'] at hy'
      exact Bool.noConfusion hy'
  | .and f g, hx, hy => by
    have hxf := and_l _ _ hx
    have hxg := and_r _ _ hx
    show x (pick (ev y f) (kw x y f) (kw x y g)) ≠ y (pick (ev y f) (kw x y f) (kw x y g))
    match hyf : ev y f with
    | false => exact kw_spec x y f hxf hyf
    | true =>
      have hy' : (ev y f && ev y g) = false := hy
      rw [hyf] at hy'
      exact kw_spec x y g hxg hy'
  | .or f g, hx, hy => by
    have hyf := or_l _ _ hy
    have hyg := or_r _ _ hy
    show x (pick (ev x f) (kw x y g) (kw x y f)) ≠ y (pick (ev x f) (kw x y g) (kw x y f))
    match hxf : ev x f with
    | true => exact kw_spec x y f hxf hyf
    | false =>
      have hx' : (ev x f || ev x g) = true := hx
      rw [hxf] at hx'
      exact kw_spec x y g hx' hyg

/-- the walk takes at most depth-many steps. -/
theorem kw_steps (x y : Nat → Bool) : ∀ (F : BF) (d : Nat), DB F d → kwS x y F ≤ d
  | .lit _ _, d, _ => Nat.zero_le d
  | .and f g, 0, h => False.elim h
  | .or f g, 0, h => False.elim h
  | .and f g, e + 1, h => by
    show pick (ev y f) (kwS x y f) (kwS x y g) + 1 ≤ e + 1
    refine Nat.succ_le_succ ?_
    match ev y f with
    | false => exact kw_steps x y f e h.1
    | true => exact kw_steps x y g e h.2
  | .or f g, e + 1, h => by
    show pick (ev x f) (kwS x y g) (kwS x y f) + 1 ≤ e + 1
    refine Nat.succ_le_succ ?_
    match ev x f with
    | true => exact kw_steps x y f e h.1
    | false => exact kw_steps x y g e h.2

/-- parity of m+1 variables needs depth d with (m+1)^3 ≤ 4^d. -/
theorem par_depth (m d : Nat) (S : List Nat) (F : BF) (p : Bool) (hS : nd S) (hl : S.length = m + 1)
    (hF : ∀ x, ev x F = xr p (par x S)) (hd : DB F d) :
    (m + 1) * (m + 1) * (m + 1) ≤ 2 ^ d * 2 ^ d :=
  Nat.le_trans (par_lb m S F p hS hl hF) (Nat.mul_le_mul (lv_le_pow F d hd) (lv_le_pow F d hd))

/-- Andreev's bound for depth. -/
theorem andreev_depth (f : List Bool → Bool) (blk : Nat → Nat) (J : List Nat) (X : Nat)
    (H : ∀ (R : List Nat) (p : Nat → Bool) (r : Sum Bool BF), nd R → (∀ j, memB j J = true → (blkL blk j R).length = 1) →
      (∀ x, evR x r = gf f blk J R p x) → X ≤ lvR r)
    (k r b : Nat) (S : List Nat) (p : Nat → Bool) (F : BF) (hS : nd S) (hlen : S.length = k + r + 1)
    (ho : outVar S F = none) (hF : ∀ x, ev x F = gf f blk J S p x)
    (hb : ∀ j, memB j J = true → (blkL blk j S).length = b) (hpos : 1 ≤ ff S.length b)
    (hdens : 2 * J.length * ff k b ≤ ff S.length b) (Y : Nat) (hY : Y + 2 * k ≤ X) (d : Nat) (hd : DB F d) :
    Y * Y * ((k + r + 1) * (k + r + 1) * (k + r + 1)) ≤ 4 * (2 ^ d * 2 ^ d) * ((r + 1) * (r + 1) * (r + 1)) :=
  Nat.le_trans (andreev_clean f blk J X H k r b S p F hS hlen ho hF hb hpos hdens Y hY)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.mul_le_mul (lv_le_pow F d hd) (lv_le_pow F d hd))))

end LibAccSubbotDepth

#print axioms LibAccSubbotDepth.and_l
#print axioms LibAccSubbotDepth.and_r
#print axioms LibAccSubbotDepth.or_l
#print axioms LibAccSubbotDepth.or_r
#print axioms LibAccSubbotDepth.pow_pos2
#print axioms LibAccSubbotDepth.lv_le_pow
#print axioms LibAccSubbotDepth.kw_spec
#print axioms LibAccSubbotDepth.kw_steps
#print axioms LibAccSubbotDepth.par_depth
#print axioms LibAccSubbotDepth.andreev_depth

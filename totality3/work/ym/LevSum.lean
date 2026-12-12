/-
  ym/LevSum — T45C-CL1-G-b: the sum over levels of the bond-moving weight splits into a finite part and a
  geometric tail.  With low(j, k) = 1 for j ≤ k (else 0) and tl(j, k) = x^{j − k} for j > k (else 0), both defined
  by structural recursion (no truncated subtraction), for 0 ≤ x, 2x ≤ 1 and every truncation L:
      Σ_{j<L} low(j, k) ≤ k + 1,      Σ_{j<L} tl(j, k) ≤ 2x.
    low, tl              the two weights
    low_le, low_gt       values of low
    tl_le, tl_val        values of tl
    sum_low              the finite part
    geo                  Σ_{e<d} x^{e+1} + 2x^{d+1} ≤ 2x
    sum_tl               the tail
  Lean 4 core only, no axioms.
-/
import ym.FusionCone
import ym.GaussMom
import ym.AreaLower

namespace LevSum

open YMChain LinkIntegral ExpProdE SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def low : Nat → Nat → R
  | 0, _ => K.one
  | _ + 1, 0 => K.zero
  | j + 1, k + 1 => low j k

def tl (x : R) : Nat → Nat → R
  | 0, _ => K.zero
  | j + 1, 0 => pwR K x (j + 1)
  | j + 1, k + 1 => tl x j k

theorem low_le : ∀ j k, j ≤ k → low K j k = K.one
  | 0, _, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | j + 1, k + 1, h => low_le j k (Nat.le_of_succ_le_succ h)

theorem low_gt : ∀ j k, k < j → low K j k = K.zero
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | j + 1, k + 1, h => low_gt j k (Nat.lt_of_succ_lt_succ h)

theorem tl_le (x : R) : ∀ j k, j ≤ k → tl K x j k = K.zero
  | 0, _, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | j + 1, k + 1, h => tl_le x j k (Nat.le_of_succ_le_succ h)

theorem tl_val (x : R) : ∀ k e, tl K x (k + e + 1) k = pwR K x (e + 1)
  | 0, e => by rw [Nat.zero_add]; rfl
  | k + 1, e => by
    show tl K x (k + 1 + e + 1) (k + 1) = _
    rw [show k + 1 + e + 1 = (k + e + 1) + 1 by lib_nat]
    exact tl_val x k e

theorem sum_low_le (k : Nat) : ∀ m, m ≤ k + 1 → sumR K (fun j => low K j k) m = cN K m
  | 0, _ => rfl
  | m + 1, h => by
    show K.add (sumR K (fun j => low K j k) m) (low K m k) = cN K (m + 1)
    rw [sum_low_le k m (Nat.le_of_succ_le h), low_le K m k (Nat.le_of_succ_le_succ h), cN_add K m 1,
      SU2CharExp.cN_one]

theorem sum_low_hi (k : Nat) : ∀ d, sumR K (fun j => low K j k) (k + 1 + d) = cN K (k + 1)
  | 0 => sum_low_le K k (k + 1) (Nat.le_refl _)
  | d + 1 => by
    show K.add (sumR K (fun j => low K j k) (k + 1 + d)) (low K (k + 1 + d) k) = _
    rw [sum_low_hi k d, low_gt K (k + 1 + d) k (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_add_right _ _)),
      DetChain.add_zero']

theorem sum_low (h1 : O.le K.zero K.one) (k L : Nat) : O.le (sumR K (fun j => low K j k) L) (cN K (k + 1)) := by
  cases Nat.lt_or_ge (k + 1) L with
  | inl h =>
    obtain ⟨d, hd⟩ := Nat.le.dest (Nat.le_of_lt h)
    rw [← hd, sum_low_hi K k d]; exact O.le_refl _
  | inr h =>
    rw [sum_low_le K k L h]; exact GaussMom.cN_mono K O h1 L (k + 1) h

theorem sum_tl_le (x : R) (k : Nat) : ∀ m, m ≤ k + 1 → sumR K (fun j => tl K x j k) m = K.zero
  | 0, _ => rfl
  | m + 1, h => by
    show K.add (sumR K (fun j => tl K x j k) m) (tl K x m k) = K.zero
    rw [sum_tl_le x k m (Nat.le_of_succ_le h), tl_le K x m k (Nat.le_of_succ_le_succ h), K.zero_add]

theorem sum_tl_hi (x : R) (k : Nat) : ∀ d, sumR K (fun j => tl K x j k) (k + 1 + d) = sumR K (fun e => pwR K x (e + 1)) d
  | 0 => sum_tl_le K x k (k + 1) (Nat.le_refl _)
  | d + 1 => by
    show K.add (sumR K (fun j => tl K x j k) (k + 1 + d)) (tl K x (k + 1 + d) k) =
      K.add (sumR K (fun e => pwR K x (e + 1)) d) (pwR K x (d + 1))
    rw [sum_tl_hi x k d, show k + 1 + d = k + d + 1 by lib_nat, tl_val K x k d]

theorem geo (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) (hx : O.le (K.add x x) K.one) : ∀ d,
    O.le (K.add (sumR K (fun e => pwR K x (e + 1)) d) (K.add (pwR K x (d + 1)) (pwR K x (d + 1)))) (K.add x x)
  | 0 => by
    show O.le (K.add K.zero (K.add (K.mul K.one x) (K.mul K.one x))) (K.add x x)
    rw [K.zero_add, K.one_mul]; exact O.le_refl _
  | d + 1 => by
    have ih := geo h1 x hx0 hx d
    refine O.le_trans _ _ _ ?_ ih
    show O.le (K.add (K.add (sumR K (fun e => pwR K x (e + 1)) d) (pwR K x (d + 1)))
      (K.add (K.mul (pwR K x (d + 1)) x) (K.mul (pwR K x (d + 1)) x))) _
    have p := AreaLower.pw_nn K O x hx0 h1 (d + 1)
    have m := O.mul_le_mul_right _ _ _ hx p
    -- (x + x) x^{d+1} ≤ x^{d+1}
    have e1 : K.mul (K.add x x) (pwR K x (d + 1)) = K.add (K.mul (pwR K x (d + 1)) x) (K.mul (pwR K x (d + 1)) x) := by
      lib_ring
    rw [e1, K.one_mul] at m
    have s := O.add_le_add _ _ _ _ (O.le_refl (K.add (sumR K (fun e => pwR K x (e + 1)) d) (pwR K x (d + 1)))) m
    have e2 : K.add (K.add (sumR K (fun e => pwR K x (e + 1)) d) (pwR K x (d + 1))) (pwR K x (d + 1)) =
        K.add (sumR K (fun e => pwR K x (e + 1)) d) (K.add (pwR K x (d + 1)) (pwR K x (d + 1))) := by lib_ring
    rw [e2] at s; exact s

theorem sum_tl (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) (hx : O.le (K.add x x) K.one) (k L : Nat) :
    O.le (sumR K (fun j => tl K x j k) L) (K.add x x) := by
  have xx : O.le K.zero (K.add x x) := by
    have := O.add_le_add _ _ _ _ hx0 hx0; rw [K.zero_add] at this; exact this
  cases Nat.lt_or_ge (k + 1) L with
  | inl h =>
    obtain ⟨d, hd⟩ := Nat.le.dest (Nat.le_of_lt h)
    rw [← hd, sum_tl_hi K x k d]
    have g := geo K O h1 x hx0 hx d
    have p := AreaLower.pw_nn K O x hx0 h1 (d + 1)
    have pp : O.le K.zero (K.add (pwR K x (d + 1)) (pwR K x (d + 1))) := by
      have := O.add_le_add _ _ _ _ p p; rw [K.zero_add] at this; exact this
    have s := O.add_le_add _ _ _ _ (O.le_refl (sumR K (fun e => pwR K x (e + 1)) d)) pp
    rw [DetChain.add_zero'] at s
    exact O.le_trans _ _ _ s g
  | inr h => rw [sum_tl_le K x k L h]; exact xx

end LevSum

#print axioms LevSum.low_le
#print axioms LevSum.low_gt
#print axioms LevSum.tl_le
#print axioms LevSum.tl_val
#print axioms LevSum.sum_low_le
#print axioms LevSum.sum_low_hi
#print axioms LevSum.sum_low
#print axioms LevSum.sum_tl_le
#print axioms LevSum.sum_tl_hi
#print axioms LevSum.geo
#print axioms LevSum.sum_tl

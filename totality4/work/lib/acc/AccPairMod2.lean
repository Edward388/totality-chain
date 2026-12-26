/-
  lib/acc/AccPairMod2.lean — T46 shared library, P vs NP cell 5' (round 631, for window 5's W53s r2-small case).
  Weighted counts lsum a x N = sum of a j over the j < N with x j (the same recursion as window 5's Pnp2578.lsum).
  Switching on one input i (0 at x, i < N) adds a i (lsum_on); switching on two distinct inputs i, j whose weights
  agree mod 2 leaves the count unchanged mod 2 (pair_mod2), for every weight vector at once when the two inputs lie
  in the same mod-2 column class of all forms (pair_mod2_all). This is the pairing step of route (a) of Y9.
    lsum, upd, bself, bne, lsum_below, lsum_above, lsum_on, md2_pair, pair_mod2, pair_mod2_all
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ModN
namespace LibAccPairMod2
set_option autoImplicit false
open LibMod (md)

/-- Weighted count of x below N. -/
def lsum (a : Nat → Nat) (x : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => lsum a x n + cond (x n) (a n) 0

def upd (x : Nat → Bool) (i : Nat) (v : Bool) : Nat → Bool := fun j => cond (Nat.beq j i) v (x j)

theorem bself : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => bself n

theorem bne : ∀ a b : Nat, a ≠ b → Nat.beq a b = false
  | 0, 0, h => absurd rfl h
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => bne a b (fun e => h (congrArg (· + 1) e))

theorem lsum_below (a : Nat → Nat) (x : Nat → Bool) (i : Nat) : ∀ n, n ≤ i → lsum a (upd x i true) n = lsum a x n
  | 0, _ => rfl
  | n + 1, h => by
    show lsum a (upd x i true) n + cond (cond (Nat.beq n i) true (x n)) (a n) 0 = lsum a x n + cond (x n) (a n) 0
    rw [lsum_below a x i n (Nat.le_of_succ_le h), bne n i (Nat.ne_of_lt h)]
    rfl

theorem lsum_above (a : Nat → Nat) (x : Nat → Bool) (i : Nat) (hx : x i = false) :
    ∀ d, lsum a (upd x i true) (i + 1 + d) = lsum a x (i + 1 + d) + a i
  | 0 => by
    show lsum a (upd x i true) i + cond (cond (Nat.beq i i) true (x i)) (a i) 0 = lsum a x i + cond (x i) (a i) 0 + a i
    rw [lsum_below a x i i (Nat.le_refl i), bself i, hx]
    rfl
  | d + 1 => by
    show lsum a (upd x i true) (i + 1 + d) + cond (cond (Nat.beq (i + 1 + d) i) true (x (i + 1 + d))) (a (i + 1 + d)) 0
      = lsum a x (i + 1 + d) + cond (x (i + 1 + d)) (a (i + 1 + d)) 0 + a i
    have hne : i + 1 + d ≠ i :=
      Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_add_right (i + 1) d))
    rw [lsum_above a x i hx d, bne (i + 1 + d) i hne]
    exact Nat.add_right_comm _ _ _

/-- **Switching on one input adds its weight.** -/
theorem lsum_on (a : Nat → Nat) (x : Nat → Bool) (i N : Nat) (hx : x i = false) (hi : i < N) :
    lsum a (upd x i true) N = lsum a x N + a i := by
  obtain ⟨d, hd⟩ := Nat.le.dest hi
  rw [← hd]
  exact lsum_above a x i hx d

theorem md2_pair (s p q : Nat) (h : md 2 p = md 2 q) : md 2 (s + p + q) = md 2 s := by
  have two : 0 < 2 := Nat.succ_pos 1
  rw [LibMod.md_add two (s + p) q, ← h, ← LibMod.md_add two (s + p) p, Nat.add_assoc, ← Nat.two_mul,
    LibMod.md_add_mul two s p]

/-- **Switching on a pair with weights equal mod 2 keeps the count mod 2.** -/
theorem pair_mod2 (a : Nat → Nat) (x : Nat → Bool) (i j N : Nat) (hxi : x i = false) (hxj : x j = false)
    (hij : j ≠ i) (hi : i < N) (hj : j < N) (h : md 2 (a i) = md 2 (a j)) :
    md 2 (lsum a (upd (upd x i true) j true) N) = md 2 (lsum a x N) := by
  have hj' : upd x i true j = false := by
    show cond (Nat.beq j i) true (x j) = false
    rw [bne j i hij]; exact hxj
  rw [lsum_on a (upd x i true) j N hj' hj, lsum_on a x i N hxi hi]
  exact md2_pair _ _ _ h

/-- **For every form at once**, when i and j lie in the same mod-2 column class. -/
theorem pair_mod2_all (A : Nat → Nat → Nat) (x : Nat → Bool) (i j N : Nat) (hxi : x i = false) (hxj : x j = false)
    (hij : j ≠ i) (hi : i < N) (hj : j < N) (h : ∀ g, md 2 (A g i) = md 2 (A g j)) :
    ∀ g, md 2 (lsum (A g) (upd (upd x i true) j true) N) = md 2 (lsum (A g) x N) :=
  fun g => pair_mod2 (A g) x i j N hxi hxj hij hi hj (h g)

end LibAccPairMod2

#print axioms LibAccPairMod2.lsum
#print axioms LibAccPairMod2.upd
#print axioms LibAccPairMod2.bself
#print axioms LibAccPairMod2.bne
#print axioms LibAccPairMod2.lsum_below
#print axioms LibAccPairMod2.lsum_above
#print axioms LibAccPairMod2.lsum_on
#print axioms LibAccPairMod2.md2_pair
#print axioms LibAccPairMod2.pair_mod2
#print axioms LibAccPairMod2.pair_mod2_all

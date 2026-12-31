/-
  lib/acc/AccPSimple.lean — T46 shared library, P vs NP cell 5' (round 1612, first half of Grolmusz–Tardos Lemma 3.6,
  SIAM J. Comput. 29 (2000) p. 1215). altS g n is the signed sum of g over {0,1}^n, each word weighted by (-1)^(its
  weight), defined by splitting on the first bit. A function that does not depend on one coordinate has signed sum 0
  (alt_indep), so the signed sum is linear (alt_add, alt_smul, alt_sumF) and vanishes modulo p on every "p-simple"
  function, that is, on every function that is congruent modulo p to a sum of functions each missing one coordinate
  (alt_psimple). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.IntRing

namespace LibAccPSimple

/-- the signed sum of g over {0,1}^n: words starting with true count with a minus sign. -/
def altS (g : List Bool → Int) : Nat → Int
  | 0 => g []
  | n + 1 => altS (fun y => g (false :: y)) n - altS (fun y => g (true :: y)) n

/-- flip coordinate i. -/
def flipAt : Nat → List Bool → List Bool
  | _, [] => []
  | 0, b :: y => (!b) :: y
  | i + 1, b :: y => b :: flipAt i y

/-- g does not depend on coordinate i. -/
def Indep (i : Nat) (g : List Bool → Int) : Prop := ∀ y, g (flipAt i y) = g y

theorem alt_congr : ∀ (n : Nat) (f g : List Bool → Int), (∀ y, f y = g y) → altS f n = altS g n
  | 0, _, _, h => h []
  | n + 1, f, g, h => by
    show altS (fun y => f (false :: y)) n - altS (fun y => f (true :: y)) n =
      altS (fun y => g (false :: y)) n - altS (fun y => g (true :: y)) n
    rw [alt_congr n (fun y => f (false :: y)) (fun y => g (false :: y)) (fun y => h _),
      alt_congr n (fun y => f (true :: y)) (fun y => g (true :: y)) (fun y => h _)]

/-- **a function missing coordinate i < n has signed sum 0.** -/
theorem alt_indep : ∀ (n i : Nat) (g : List Bool → Int), i < n → Indep i g → altS g n = 0
  | 0, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | n + 1, 0, g, _, hg => by
    show altS (fun y => g (false :: y)) n - altS (fun y => g (true :: y)) n = 0
    rw [alt_congr n (fun y => g (true :: y)) (fun y => g (false :: y)) (fun y => hg (false :: y))]
    generalize altS (fun y => g (false :: y)) n = a
    lib_int
  | n + 1, j + 1, g, hi, hg => by
    show altS (fun y => g (false :: y)) n - altS (fun y => g (true :: y)) n = 0
    rw [alt_indep n j (fun y => g (false :: y)) (Nat.lt_of_succ_lt_succ hi) (fun y => hg (false :: y)),
      alt_indep n j (fun y => g (true :: y)) (Nat.lt_of_succ_lt_succ hi) (fun y => hg (true :: y))]
    rfl

theorem alt_add : ∀ (n : Nat) (f g : List Bool → Int), altS (fun y => f y + g y) n = altS f n + altS g n
  | 0, _, _ => rfl
  | n + 1, f, g => by
    show altS (fun y => f (false :: y) + g (false :: y)) n - altS (fun y => f (true :: y) + g (true :: y)) n =
      (altS (fun y => f (false :: y)) n - altS (fun y => f (true :: y)) n) +
      (altS (fun y => g (false :: y)) n - altS (fun y => g (true :: y)) n)
    rw [alt_add n (fun y => f (false :: y)) (fun y => g (false :: y)),
      alt_add n (fun y => f (true :: y)) (fun y => g (true :: y))]
    generalize altS (fun y => f (false :: y)) n = a
    generalize altS (fun y => f (true :: y)) n = b
    generalize altS (fun y => g (false :: y)) n = c
    generalize altS (fun y => g (true :: y)) n = d
    lib_int

theorem alt_smul (c : Int) : ∀ (n : Nat) (f : List Bool → Int), altS (fun y => c * f y) n = c * altS f n
  | 0, _ => rfl
  | n + 1, f => by
    show altS (fun y => c * f (false :: y)) n - altS (fun y => c * f (true :: y)) n =
      c * (altS (fun y => f (false :: y)) n - altS (fun y => f (true :: y)) n)
    rw [alt_smul c n (fun y => f (false :: y)), alt_smul c n (fun y => f (true :: y))]
    generalize altS (fun y => f (false :: y)) n = a
    generalize altS (fun y => f (true :: y)) n = b
    lib_int

/-- G 0 + G 1 + … + G (S − 1), pointwise. -/
def sumF (G : Nat → List Bool → Int) : Nat → List Bool → Int
  | 0, _ => 0
  | S + 1, y => sumF G S y + G S y

theorem alt_sumF (G : Nat → List Bool → Int) (n : Nat) (I : Nat → Nat) :
    ∀ S, (∀ j, j < S → I j < n ∧ Indep (I j) (G j)) → altS (sumF G S) n = 0
  | 0, _ => by
    rw [alt_congr n (sumF G 0) (fun y => 0 * sumF G 0 y) (fun y => by show (0 : Int) = 0 * 0; rfl), alt_smul]
    lib_int
  | S + 1, h => by
    rw [alt_congr n (sumF G (S + 1)) (fun y => sumF G S y + G S y) (fun _ => rfl), alt_add,
      alt_sumF G n I S (fun j hj => h j (Nat.lt_succ_of_lt hj)),
      alt_indep n (I S) (G S) (h S (Nat.lt_succ_self S)).1 (h S (Nat.lt_succ_self S)).2]
    rfl

/-- **p-simple functions have signed sum ≡ 0 (mod p)**: if f = (sum of S functions, each missing a coordinate
  below n) + p·k pointwise, then the signed sum of f is p times that of k. -/
theorem alt_psimple (p : Int) (n S : Nat) (G : Nat → List Bool → Int) (I : Nat → Nat)
    (hG : ∀ j, j < S → I j < n ∧ Indep (I j) (G j)) (f k : List Bool → Int)
    (hf : ∀ y, f y = sumF G S y + p * k y) : altS f n = p * altS k n := by
  rw [alt_congr n f (fun y => sumF G S y + p * k y) hf, alt_add, alt_sumF G n I S hG, alt_smul]
  lib_int

end LibAccPSimple

#print axioms LibAccPSimple.alt_congr
#print axioms LibAccPSimple.alt_indep
#print axioms LibAccPSimple.alt_add
#print axioms LibAccPSimple.alt_smul
#print axioms LibAccPSimple.alt_sumF
#print axioms LibAccPSimple.alt_psimple

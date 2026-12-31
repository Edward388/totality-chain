/-
  lib/acc/AccPSimSym.lean — T46 shared library, P vs NP cell 5' (round 1613, toward the second half of Grolmusz–Tardos
  Lemma 3.6): the signed sum of a symmetric function. For f y = F (c + weight y), the signed sum altS over {0,1}^n is
  the n-th finite difference symS F c n, defined by symS F c 0 = F c and symS F c (n+1) = symS F c n - symS F (c+1) n
  (alt_sym). The finite difference splits along n = a + b (sym_split: Delta^(a+b) = Delta^a Delta^b), is linear
  (sym_add, sym_smul) and respects pointwise equality (sym_congr).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPSimple

namespace LibAccPSimSym
open LibAccPSimple

/-- the weight (number of true bits) of a word. -/
def wt : List Bool → Nat
  | [] => 0
  | false :: y => wt y
  | true :: y => wt y + 1

/-- the n-th finite difference of F at c (signs as in altS). -/
def symS (F : Nat → Int) (c : Nat) : Nat → Int
  | 0 => F c
  | n + 1 => symS F c n - symS F (c + 1) n

theorem sym_congr : ∀ (n : Nat) (F G : Nat → Int) (c : Nat), (∀ i, F i = G i) → symS F c n = symS G c n
  | 0, _, _, c, h => h c
  | n + 1, F, G, c, h => by
    show symS F c n - symS F (c + 1) n = symS G c n - symS G (c + 1) n
    rw [sym_congr n F G c h, sym_congr n F G (c + 1) h]

/-- **the signed sum of a symmetric function is a finite difference.** -/
theorem alt_sym (F : Nat → Int) : ∀ (n c : Nat), altS (fun y => F (c + wt y)) n = symS F c n
  | 0, _ => rfl
  | n + 1, c => by
    show altS (fun y => F (c + wt y)) n - altS (fun y => F (c + (wt y + 1))) n = symS F c n - symS F (c + 1) n
    rw [alt_congr n (fun y => F (c + (wt y + 1))) (fun y => F ((c + 1) + wt y))
      (fun y => by rw [Nat.add_succ, Nat.succ_add]), alt_sym F n c, alt_sym F n (c + 1)]

theorem sym_add : ∀ (n : Nat) (F G : Nat → Int) (c : Nat), symS (fun i => F i + G i) c n = symS F c n + symS G c n
  | 0, _, _, _ => rfl
  | n + 1, F, G, c => by
    show symS (fun i => F i + G i) c n - symS (fun i => F i + G i) (c + 1) n =
      (symS F c n - symS F (c + 1) n) + (symS G c n - symS G (c + 1) n)
    rw [sym_add n F G c, sym_add n F G (c + 1)]
    generalize symS F c n = a
    generalize symS F (c + 1) n = b
    generalize symS G c n = e
    generalize symS G (c + 1) n = d
    lib_int

theorem sym_smul (k : Int) : ∀ (n : Nat) (F : Nat → Int) (c : Nat), symS (fun i => k * F i) c n = k * symS F c n
  | 0, _, _ => rfl
  | n + 1, F, c => by
    show symS (fun i => k * F i) c n - symS (fun i => k * F i) (c + 1) n = k * (symS F c n - symS F (c + 1) n)
    rw [sym_smul k n F c, sym_smul k n F (c + 1)]
    generalize symS F c n = a
    generalize symS F (c + 1) n = b
    lib_int

/-- **Delta^(a+b) = Delta^a Delta^b.** -/
theorem sym_split (F : Nat → Int) : ∀ (a b c : Nat), symS F c (b + a) = symS (fun j => symS F j b) c a
  | 0, _, _ => rfl
  | a + 1, b, c => by
    show symS F c (b + a) - symS F (c + 1) (b + a) =
      symS (fun j => symS F j b) c a - symS (fun j => symS F j b) (c + 1) a
    rw [sym_split F a b c, sym_split F a b (c + 1)]

end LibAccPSimSym

#print axioms LibAccPSimSym.sym_congr
#print axioms LibAccPSimSym.alt_sym
#print axioms LibAccPSimSym.sym_add
#print axioms LibAccPSimSym.sym_smul
#print axioms LibAccPSimSym.sym_split

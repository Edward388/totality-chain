/-
  lib/acc/AccBlockXs.lean — T46 shared library, P vs NP cell 5' (round 911, toward W65pand). **Exact block gates
  have both blocks of size at most 2 — functional form.** Call a MOD_6 gate an exact block gate on index lists A, B
  (with affine part L and constant c) when for every input y its value is c + xs y L + (xs y A)(xs y B) over F_2,
  where xs y L is the XOR of y over L. If some index i occurs an odd number of times in A and not in B, and three
  distinct indices j1, j2, j3 occur an odd number of times in B and not in A, and these four inputs have weights
  in {1, 2, 4, 5}, this is impossible (no_big_block). Proof: on the points pt that are 0 outside i, j1, j2, j3,
  xs pt L is the XOR of the switched-on inputs with odd multiplicity in L (xs_pt), so the gate would be an exact
  1 x 3 block product there, against AccBlockGen.block_gen. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccBlockGen
namespace LibAccBlockXs
set_option autoImplicit false
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccBlockRule (wt)
open LibAccBlockGen (okG pt)

/-- XOR of y over the index list L. -/
def xs (y : Nat → Bool) : List Nat → Bool
  | [] => false
  | k :: L => xor (y k) (xs y L)

/-- Parity of the number of occurrences of p in L. -/
def par (p : Nat) : List Nat → Bool
  | [] => false
  | k :: L => xor (Nat.beq k p) (par p L)

theorem two_true {k p q : Nat} (hp : Nat.beq k p = true) (hq : Nat.beq k q = true) (ne : q ≠ p) : False :=
  ne ((Nat.eq_of_beq_eq_true hq).symm.trans (Nat.eq_of_beq_eq_true hp))

theorem pt_val (i j1 j2 j3 : Nat) (e1 : j1 ≠ i) (e2 : j2 ≠ i) (e3 : j3 ≠ i) (e12 : j2 ≠ j1) (e13 : j3 ≠ j1)
    (e23 : j3 ≠ j2) (x b1 b2 b3 : Bool) (k : Nat) :
    pt i j1 j2 j3 x b1 b2 b3 k
      = xor (xor (xor (x && Nat.beq k i) (b1 && Nat.beq k j1)) (b2 && Nat.beq k j2)) (b3 && Nat.beq k j3) := by
  show cond (Nat.beq k j3) b3 (cond (Nat.beq k j2) b2 (cond (Nat.beq k j1) b1 (cond (Nat.beq k i) x false)))
    = xor (xor (xor (x && Nat.beq k i) (b1 && Nat.beq k j1)) (b2 && Nat.beq k j2)) (b3 && Nat.beq k j3)
  generalize h0 : Nat.beq k i = c0
  generalize h1 : Nat.beq k j1 = c1
  generalize h2 : Nat.beq k j2 = c2
  generalize h3 : Nat.beq k j3 = c3
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;>
    first
    | (cases x <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl)
    | exact (two_true h0 h1 e1).elim
    | exact (two_true h0 h2 e2).elim
    | exact (two_true h0 h3 e3).elim
    | exact (two_true h1 h2 e12).elim
    | exact (two_true h1 h3 e13).elim
    | exact (two_true h2 h3 e23).elim

theorem and_xor (x a b : Bool) : (x && xor a b) = xor (x && a) (x && b) := by
  cases x <;> rfl

theorem shuffle (a b c d p q r s : Bool) :
    xor (xor (xor (xor a b) c) d) (xor (xor (xor p q) r) s)
      = xor (xor (xor (xor a p) (xor b q)) (xor c r)) (xor d s) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases p <;> cases q <;> cases r <;> cases s <;> rfl

theorem xs_pt (i j1 j2 j3 : Nat) (e1 : j1 ≠ i) (e2 : j2 ≠ i) (e3 : j3 ≠ i) (e12 : j2 ≠ j1) (e13 : j3 ≠ j1)
    (e23 : j3 ≠ j2) (x b1 b2 b3 : Bool) :
    ∀ L, xs (pt i j1 j2 j3 x b1 b2 b3) L
      = xor (xor (xor (x && par i L) (b1 && par j1 L)) (b2 && par j2 L)) (b3 && par j3 L)
  | [] => by cases x <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl
  | k :: L => by
    show xor (pt i j1 j2 j3 x b1 b2 b3 k) (xs (pt i j1 j2 j3 x b1 b2 b3) L)
      = xor (xor (xor (x && xor (Nat.beq k i) (par i L)) (b1 && xor (Nat.beq k j1) (par j1 L)))
          (b2 && xor (Nat.beq k j2) (par j2 L))) (b3 && xor (Nat.beq k j3) (par j3 L))
    rw [pt_val i j1 j2 j3 e1 e2 e3 e12 e13 e23, xs_pt i j1 j2 j3 e1 e2 e3 e12 e13 e23 x b1 b2 b3 L,
      and_xor x, and_xor b1, and_xor b2, and_xor b3, shuffle]

/-- The exact 1 x 3 block product with constant c and affine coefficients l0..l3 passes the block test. -/
theorem okG_block (c l0 l1 l2 l3 : Bool) :
    okG (fun x b1 b2 b3 => xor (xor c (xor (xor (xor (x && l0) (b1 && l1)) (b2 && l2)) (b3 && l3)))
      (x && xor (xor b1 b2) b3)) = true := by
  cases c <;> cases l0 <;> cases l1 <;> cases l2 <;> cases l3 <;> rfl

/-- **no_big_block: an exact block gate cannot have one A-index and three B-indices of weights in {1, 2, 4, 5}.** -/
theorem no_big_block (h : Nat → Bool) (a : Nat → Nat) (n : Nat) (A B L : List Nat) (c : Bool)
    (hg : ∀ y : Nat → Bool, h (md 6 (sw a y n)) = xor (xor c (xs y L)) (xs y A && xs y B))
    (i j1 j2 j3 : Nat) (hi : i < n) (h1 : j1 < n) (h2 : j2 < n) (h3 : j3 < n)
    (e1 : j1 ≠ i) (e2 : j2 ≠ i) (e3 : j3 ≠ i) (e12 : j2 ≠ j1) (e13 : j3 ≠ j1) (e23 : j3 ≠ j2)
    (k0 k1 k2 k3 : Nat) (c0 : k0 < 4) (c1 : k1 < 4) (c2 : k2 < 4) (c3 : k3 < 4)
    (w0 : a i = wt k0) (w1 : a j1 = wt k1) (w2 : a j2 = wt k2) (w3 : a j3 = wt k3)
    (pAi : par i A = true) (pA1 : par j1 A = false) (pA2 : par j2 A = false) (pA3 : par j3 A = false)
    (pBi : par i B = false) (pB1 : par j1 B = true) (pB2 : par j2 B = true) (pB3 : par j3 B = true) : False := by
  have hz := LibAccBlockGen.block_gen h a n i j1 j2 j3 hi h1 h2 h3 e1 e2 e3 e12 e13 e23 k0 k1 k2 k3 c0 c1 c2 c3
    w0 w1 w2 w3
  have pw : ∀ x b1 b2 b3 : Bool, h (md 6 (sw a (pt i j1 j2 j3 x b1 b2 b3) n))
      = xor (xor c (xor (xor (xor (x && par i L) (b1 && par j1 L)) (b2 && par j2 L)) (b3 && par j3 L)))
          (x && xor (xor b1 b2) b3) := by
    intro x b1 b2 b3
    rw [hg, xs_pt i j1 j2 j3 e1 e2 e3 e12 e13 e23, xs_pt i j1 j2 j3 e1 e2 e3 e12 e13 e23,
      xs_pt i j1 j2 j3 e1 e2 e3 e12 e13 e23, pAi, pA1, pA2, pA3, pBi, pB1, pB2, pB3]
    cases x <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl
  rw [LibAccBlockGen.okG_congr _ _ pw, okG_block] at hz
  exact Bool.noConfusion hz

end LibAccBlockXs

#print axioms LibAccBlockXs.xs
#print axioms LibAccBlockXs.par
#print axioms LibAccBlockXs.two_true
#print axioms LibAccBlockXs.pt_val
#print axioms LibAccBlockXs.and_xor
#print axioms LibAccBlockXs.shuffle
#print axioms LibAccBlockXs.xs_pt
#print axioms LibAccBlockXs.okG_block
#print axioms LibAccBlockXs.no_big_block

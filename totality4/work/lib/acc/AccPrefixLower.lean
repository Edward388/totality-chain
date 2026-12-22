/-
  lib/acc/AccPrefixLower.lean — T46 shared library, P vs NP cell 5' (round 527). The prefix circuit of AccPairPrefix is
  optimal among XORs of gates "x_(t_g) and parity of x on S_g": if such an XOR is false on every weight-1 input and
  true on every weight-2 input (as the second count bit b2 is), then the sets satisfy n*n <= n + 2*sum_g |S_g|, so
  sum_g |S_g| >= n(n-1)/2 (prod_lower). Key step: for i /= l, XOR_g [t_g = i, l in S_g] xor XOR_g [t_g = l, i in S_g]
  is true (pair_odd).
    e1, ev, XG, QX, QN, cor_split, ab_split, and_xor_l, beq_both, xs_one, xs_two, xs_pos, xg_one, xg_two, pair_odd, pair_one, ind_and_r, row_le, prod_lower
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPairPrefix
namespace LibAccPrefixLower
set_option autoImplicit false
open LibMod
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashSum (gsum_add gsum_swap)
open LibAccHashCnt (ind gsum_const)
open LibAccHashAvg (gsum_le gsum_mul)
open LibAccPairCount (sum_diag)
open LibAccPairCol (xs xs_xor)
open LibAccPairColE (xs_single)
open LibAccPairSymAndUpper (xs_congr)

def e1 (i : Nat) : Nat → Bool := fun j => Nat.beq j i
def ev (i l : Nat) : Nat → Bool := fun j => Nat.beq j i || Nat.beq j l

/-- XOR over gates g < r of x_(t g) and parity of x on S g (inputs below n). -/
def XG (n r : Nat) (t : Nat → Nat) (S : Nat → Nat → Bool) (x : Nat → Bool) : Bool :=
  xs (fun g => x (t g) && xs (fun j => S g j && x j) n) r

def QX (r : Nat) (t : Nat → Nat) (S : Nat → Nat → Bool) (i l : Nat) : Bool := xs (fun g => Nat.beq (t g) i && S g l) r
def QN (r : Nat) (t : Nat → Nat) (S : Nat → Nat → Bool) (i l : Nat) : Nat := gsum (fun g => ind (Nat.beq (t g) i && S g l)) r

theorem cor_split (c a b : Bool) (h : (a && b) = false) : (c && (a || b)) = xor (c && a) (c && b) := by
  cases a <;> cases b <;> cases c <;> first | rfl | exact absurd h (by decide)

theorem ab_split (a b c : Bool) (h : (a && b) = false) : ((a || b) && c) = xor (a && c) (b && c) := by
  cases a <;> cases b <;> cases c <;> first | rfl | exact absurd h (by decide)

theorem and_xor_l (a b c : Bool) : (a && xor b c) = xor (a && b) (a && c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem beq_both (j i l : Nat) (h : i ≠ l) : (Nat.beq j i && Nat.beq j l) = false := by
  cases e : Nat.beq j i
  · rfl
  · rw [LibMod.beq_true e]; exact (by rw [LibAccMod2Affine.beq_ne h]; rfl)

theorem xs_one (f : Nat → Bool) (i N : Nat) (hi : i < N) : xs (fun j => f j && Nat.beq j i) N = f i := by
  rw [xs_single _ i N (fun s _ hne => by rw [LibAccMod2Affine.beq_ne hne]; cases f s <;> rfl) hi, LibMod.beq_self,
    Bool.and_true]

theorem xs_two (f : Nat → Bool) (i l N : Nat) (hil : i ≠ l) (hi : i < N) (hl : l < N) :
    xs (fun j => f j && (Nat.beq j i || Nat.beq j l)) N = xor (f i) (f l) := by
  rw [xs_congr _ (fun j => xor (f j && Nat.beq j i) (f j && Nat.beq j l)) N
    (fun j _ => cor_split _ _ _ (beq_both j i l hil)), xs_xor, xs_one f i N hi, xs_one f l N hl]

theorem xs_pos (F : Nat → Bool) : ∀ r, xs F r = true → 1 ≤ gsum (fun g => ind (F g)) r
  | 0, h => Bool.noConfusion h
  | r + 1, h => by
    show 1 ≤ gsum (fun g => ind (F g)) r + ind (F r)
    cases e : F r
    · have h' : xor (xs F r) false = true := by rw [← e]; exact h
      rw [LibAccPairSymAndUpper.xor_f] at h'
      exact Nat.le_trans (xs_pos F r h') (Nat.le_add_right _ _)
    · exact Nat.le_add_left 1 _

theorem xg_one (n r : Nat) (t : Nat → Nat) (S : Nat → Nat → Bool) (i : Nat) (hi : i < n) :
    XG n r t S (e1 i) = xs (fun g => Nat.beq (t g) i && S g i) r :=
  xs_congr _ _ r (fun g _ => by
    show (Nat.beq (t g) i && xs (fun j => S g j && Nat.beq j i) n) = _
    rw [xs_one _ i n hi])

theorem xg_two (n r : Nat) (t : Nat → Nat) (S : Nat → Nat → Bool) (i l : Nat) (hil : i ≠ l) (hi : i < n) (hl : l < n) :
    XG n r t S (ev i l) = xor (xor (xs (fun g => Nat.beq (t g) i && S g i) r) (QX r t S i l))
      (xor (QX r t S l i) (xs (fun g => Nat.beq (t g) l && S g l) r)) := by
  have e : ∀ g, (ev i l (t g) && xs (fun j => S g j && ev i l j) n)
      = xor (xor (Nat.beq (t g) i && S g i) (Nat.beq (t g) i && S g l))
        (xor (Nat.beq (t g) l && S g i) (Nat.beq (t g) l && S g l)) := by
    intro g
    show ((Nat.beq (t g) i || Nat.beq (t g) l) && xs (fun j => S g j && (Nat.beq j i || Nat.beq j l)) n) = _
    rw [xs_two _ i l n hil hi hl, ab_split _ _ _ (beq_both (t g) i l hil), and_xor_l, and_xor_l]
  show xs (fun g => ev i l (t g) && xs (fun j => S g j && ev i l j) n) r = _
  rw [xs_congr _ _ r (fun g _ => e g), xs_xor, xs_xor, xs_xor]
  rfl

theorem pair_odd (n r : Nat) (t : Nat → Nat) (S : Nat → Nat → Bool)
    (h1 : ∀ i, i < n → XG n r t S (e1 i) = false) (h2 : ∀ i l, i < n → l < n → i ≠ l → XG n r t S (ev i l) = true)
    (i l : Nat) (hi : i < n) (hl : l < n) (hil : i ≠ l) : xor (QX r t S i l) (QX r t S l i) = true := by
  have w := h2 i l hi hl hil
  rw [xg_two n r t S i l hil hi hl, ← xg_one n r t S i hi, ← xg_one n r t S l hl, h1 i hi, h1 l hl] at w
  revert w
  cases QX r t S i l <;> cases QX r t S l i <;> exact fun w => w

theorem pair_one (n r : Nat) (t : Nat → Nat) (S : Nat → Nat → Bool)
    (h1 : ∀ i, i < n → XG n r t S (e1 i) = false) (h2 : ∀ i l, i < n → l < n → i ≠ l → XG n r t S (ev i l) = true)
    (i l : Nat) (hi : i < n) (hl : l < n) : 1 ≤ ind (Nat.beq i l) + (QN r t S i l + QN r t S l i) := by
  cases q : Nat.beq i l
  · have hil : i ≠ l := fun e => by rw [e, LibMod.beq_self] at q; exact Bool.noConfusion q
    have p := pair_odd n r t S h1 h2 i l hi hl hil
    have k : QX r t S i l = true ∨ QX r t S l i = true := by
      revert p; cases QX r t S i l <;> cases QX r t S l i <;> intro p
      · exact Bool.noConfusion p
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
    show 1 ≤ 0 + _
    rw [Nat.zero_add]
    match k with
    | .inl a => exact Nat.le_trans (xs_pos _ r a) (Nat.le_add_right _ _)
    | .inr b => exact Nat.le_trans (xs_pos _ r b) (Nat.le_add_left _ _)
  · exact Nat.le_add_right 1 _

theorem ind_and_r (a b : Bool) : ind (a && b) = ind b * ind a := by cases a <;> cases b <;> rfl

theorem row_le (r n : Nat) (t : Nat → Nat) (S : Nat → Nat → Bool) :
    gsum (fun i => gsum (fun l => QN r t S i l) n) n ≤ gsum (fun g => gsum (fun l => ind (S g l)) n) r := by
  have e1' : gsum (fun i => gsum (fun l => QN r t S i l) n) n
      = gsum (fun g => gsum (fun l => gsum (fun i => ind (Nat.beq (t g) i && S g l)) n) n) r := by
    have a1 : gsum (fun i => gsum (fun l => QN r t S i l) n) n
        = gsum (fun i => gsum (fun g => gsum (fun l => ind (Nat.beq (t g) i && S g l)) n) r) n :=
      gsum_congr _ _ n (fun i _ => gsum_swap (fun l g => ind (Nat.beq (t g) i && S g l)) r n)
    rw [a1, gsum_swap (fun i g => gsum (fun l => ind (Nat.beq (t g) i && S g l)) n) r n]
    apply gsum_congr
    intro g _
    exact gsum_swap (fun i l => ind (Nat.beq (t g) i && S g l)) n n
  rw [e1']
  apply gsum_le
  intro g _
  apply gsum_le
  intro l _
  show gsum (fun i => ind (Nat.beq (t g) i && S g l)) n ≤ ind (S g l)
  rw [gsum_congr _ (fun i => ind (S g l) * ind (Nat.beq (t g) i)) n (fun i _ => ind_and_r _ _), gsum_mul]
  have := Nat.mul_le_mul_left (ind (S g l)) (sum_diag (t g) n)
  rw [Nat.mul_one] at this; exact this

/-- **XORs of "x_t and parity of S" gates computing the second count bit need sum_g |S_g| >= n(n-1)/2.** -/
theorem prod_lower (n r : Nat) (t : Nat → Nat) (S : Nat → Nat → Bool)
    (h1 : ∀ i, i < n → XG n r t S (e1 i) = false) (h2 : ∀ i l, i < n → l < n → i ≠ l → XG n r t S (ev i l) = true) :
    n * n ≤ n + 2 * gsum (fun g => gsum (fun l => ind (S g l)) n) r := by
  have s1 : gsum (fun _ => gsum (fun _ => 1) n) n
      ≤ gsum (fun i => gsum (fun l => ind (Nat.beq i l) + (QN r t S i l + QN r t S l i)) n) n :=
    gsum_le _ _ n (fun i hi => gsum_le _ _ n (fun l hl => pair_one n r t S h1 h2 i l hi hl))
  have c1 : gsum (fun _ => gsum (fun _ => 1) n) n = n * n := by
    rw [gsum_const 1 n, gsum_const, Nat.mul_one]
  have s2 : gsum (fun i => gsum (fun l => ind (Nat.beq i l) + (QN r t S i l + QN r t S l i)) n) n
      = gsum (fun i => gsum (fun l => ind (Nat.beq i l)) n) n
        + (gsum (fun i => gsum (fun l => QN r t S i l) n) n + gsum (fun i => gsum (fun l => QN r t S l i) n) n) := by
    rw [← gsum_add, ← gsum_add]
    apply gsum_congr
    intro i _
    rw [gsum_add, gsum_add]
  have s3 : gsum (fun i => gsum (fun l => ind (Nat.beq i l)) n) n ≤ n := by
    have w := gsum_le (fun i => gsum (fun l => ind (Nat.beq i l)) n) (fun _ => 1) n (fun i _ => sum_diag i n)
    rw [gsum_const, Nat.mul_one] at w; exact w
  have s4 : gsum (fun i => gsum (fun l => QN r t S l i) n) n = gsum (fun i => gsum (fun l => QN r t S i l) n) n :=
    gsum_swap (fun i l => QN r t S l i) n n
  have s5 := row_le r n t S
  rw [c1, s2, s4] at s1
  have two : ∀ a : Nat, a + a = 2 * a := fun a => (Nat.two_mul a).symm
  rw [two] at s1
  exact Nat.le_trans s1 (Nat.add_le_add s3 (Nat.mul_le_mul_left 2 s5))

end LibAccPrefixLower

#print axioms LibAccPrefixLower.cor_split
#print axioms LibAccPrefixLower.ab_split
#print axioms LibAccPrefixLower.and_xor_l
#print axioms LibAccPrefixLower.beq_both
#print axioms LibAccPrefixLower.xs_one
#print axioms LibAccPrefixLower.xs_two
#print axioms LibAccPrefixLower.xs_pos
#print axioms LibAccPrefixLower.xg_one
#print axioms LibAccPrefixLower.xg_two
#print axioms LibAccPrefixLower.pair_odd
#print axioms LibAccPrefixLower.pair_one
#print axioms LibAccPrefixLower.ind_and_r
#print axioms LibAccPrefixLower.row_le
#print axioms LibAccPrefixLower.prod_lower

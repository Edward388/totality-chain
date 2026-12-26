/-
  lib/acc/AccFE3.lean — T46 shared library, P vs NP cell 5' (round 880, ladder FE). **The exponential-sum energy grows
  by at most 15/4 per input.** For weight columns W i (digit lists over Z_6^r), N k v s counts the 0/1 assignments of
  the first k inputs whose weighted sum is v (digitwise mod 6) and whose number of ones is s mod 4, by the recursion
  N (k+1) v s = N k v s + N k (v - W k) (s - 1). With A = N0 - N2, B = N1 - N3 (Phi = A + i B, the sum of i^|x| over
  the fiber) the energy E k = sum over v of A^2 + B^2 satisfies E 0 = 1 (e_zero) and 4 E (k+1) <= 15 E k (e_step,
  from AccFE2.fe_step), hence 4^k E k <= 15^k (e_bound). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFE2
namespace LibAccFE3
set_option autoImplicit false
open LibMod (md)
open LibAccFE1 (s6 sumV shL sumV_congr sumV_add sumV_nonneg)
open LibAccFE2 (mulL shK Ep En fe_step nn_of_le0 le0_of_nn)

/-- All digits zero. -/
def isZ : List Nat → Bool
  | [] => true
  | u :: v => Nat.beq u 0 && isZ v

/-- s - 1 mod 4. -/
def pr : Nat → Nat
  | 0 => 3
  | 1 => 0
  | 2 => 1
  | _ => 2

section
variable (W : Nat → List Nat)

/-- Fiber counts by weighted sum v and number of ones mod 4. -/
def N : Nat → List Nat → Nat → Int
  | 0, v, s => cond (isZ v && Nat.beq s 0) 1 0
  | k + 1, v, s => N k v s + N k (shK 5 (W k) v) (pr s)

def A (k : Nat) (v : List Nat) : Int := N W k v 0 - N W k v 2
def B (k : Nat) (v : List Nat) : Int := N W k v 1 - N W k v 3

theorem A_succ (k : Nat) (v : List Nat) : A W (k + 1) v = A W k v - B W k (shK 5 (W k) v) := by
  show N W k v 0 + N W k (shK 5 (W k) v) 3 - (N W k v 2 + N W k (shK 5 (W k) v) 1) =
    N W k v 0 - N W k v 2 - (N W k (shK 5 (W k) v) 1 - N W k (shK 5 (W k) v) 3)
  lib_int

theorem B_succ (k : Nat) (v : List Nat) : B W (k + 1) v = B W k v + A W k (shK 5 (W k) v) := by
  show N W k v 1 + N W k (shK 5 (W k) v) 0 - (N W k v 3 + N W k (shK 5 (W k) v) 2) =
    N W k v 1 - N W k v 3 + (N W k (shK 5 (W k) v) 0 - N W k (shK 5 (W k) v) 2)
  lib_int

/-- The energy. -/
def E (r k : Nat) : Int := En r (A W k) (B W k)

theorem mul1 : ∀ w : List Nat, mulL 1 (mulL 5 w) = mulL 5 w
  | [] => rfl
  | a :: w => by
    show md 6 (1 * md 6 (5 * a)) :: mulL 1 (mulL 5 w) = md 6 (5 * a) :: mulL 5 w
    rw [Nat.one_mul, LibMod.md_md LibAccFE1.six_pos, mul1 w]

theorem sh5 (w v : List Nat) : shK 1 (mulL 5 w) v = shK 5 w v := by
  show shL (mulL 1 (mulL 5 w)) v = shL (mulL 5 w) v
  rw [mul1]

/-- **One more input: 4 E (k+1) <= 15 E k.** -/
theorem e_step (r k : Nat) : 4 * E W r (k + 1) ≤ 15 * E W r k := by
  have h := fe_step r (mulL 5 (W k)) (A W k) (B W k)
  have e : E W r (k + 1) = Ep r (mulL 5 (W k)) (A W k) (B W k) := by
    unfold E En Ep
    apply sumV_congr; intro v
    rw [A_succ, B_succ, sh5]
  rw [e]; exact h
end

theorem sumV_zero : ∀ r : Nat, sumV r (fun _ => (0 : Int)) = 0
  | 0 => rfl
  | r + 1 => by
    show s6 (fun _ => sumV r (fun _ => (0 : Int))) = 0
    rw [sumV_zero r]; rfl

theorem sumV_indZ : ∀ r : Nat, sumV r (fun v => cond (isZ v) (1 : Int) 0) = 1
  | 0 => rfl
  | r + 1 => by
    show s6 (fun u => sumV r (fun v => cond (Nat.beq u 0 && isZ v) (1 : Int) 0)) = 1
    dsimp only [s6]
    show sumV r (fun v => cond (isZ v) (1 : Int) 0) + sumV r (fun _ => (0 : Int)) + sumV r (fun _ => (0 : Int))
      + sumV r (fun _ => (0 : Int)) + sumV r (fun _ => (0 : Int)) + sumV r (fun _ => (0 : Int)) = 1
    rw [sumV_indZ r, sumV_zero r]; rfl

theorem e_zero (W : Nat → List Nat) (r : Nat) : E W r 0 = 1 := by
  unfold E En
  rw [← sumV_indZ r]
  apply sumV_congr; intro v
  show (cond (isZ v && true) 1 0 - cond (isZ v && false) 1 0) * (cond (isZ v && true) 1 0 - cond (isZ v && false) 1 0)
    + (cond (isZ v && false) 1 0 - cond (isZ v && false) 1 0) * (cond (isZ v && false) 1 0 - cond (isZ v && false) 1 0)
    = cond (isZ v) 1 0
  cases isZ v <;> rfl

theorem nn_comb (a b : Int) (c d : Nat) (ha : Int.NonNeg a) (hb : Int.NonNeg b) : Int.NonNeg ((c : Int) * a + (d : Int) * b) := by
  cases ha with | mk x => cases hb with | mk y => exact Int.NonNeg.mk (c * x + d * y)

/-- **4^k E k <= 15^k.** -/
theorem e_bound (W : Nat → List Nat) (r : Nat) : ∀ k, ((4 ^ k : Nat) : Int) * E W r k ≤ ((15 ^ k : Nat) : Int)
  | 0 => by
    rw [e_zero]; show Int.NonNeg (((15 ^ 0 : Nat) : Int) - ((4 ^ 0 : Nat) : Int) * 1); exact Int.NonNeg.mk 0
  | k + 1 => by
    have ih : Int.NonNeg (((15 ^ k : Nat) : Int) - ((4 ^ k : Nat) : Int) * E W r k) := e_bound W r k
    have st : Int.NonNeg (15 * E W r k - 4 * E W r (k + 1)) := e_step W r k
    show Int.NonNeg (((15 ^ (k + 1) : Nat) : Int) - ((4 ^ (k + 1) : Nat) : Int) * E W r (k + 1))
    have q := nn_comb _ _ 15 (4 ^ k) ih st
    have e1 : ((15 ^ (k + 1) : Nat) : Int) = ((15 ^ k : Nat) : Int) * 15 := by
      rw [Nat.pow_succ]; rfl
    have e2 : ((4 ^ (k + 1) : Nat) : Int) = ((4 ^ k : Nat) : Int) * 4 := by
      rw [Nat.pow_succ]; rfl
    rw [e1, e2]
    have e3 : ((15 : Nat) : Int) * (((15 ^ k : Nat) : Int) - ((4 ^ k : Nat) : Int) * E W r k)
        + ((4 ^ k : Nat) : Int) * (15 * E W r k - 4 * E W r (k + 1))
        = ((15 ^ k : Nat) : Int) * 15 - ((4 ^ k : Nat) : Int) * 4 * E W r (k + 1) := by
      show (15 : Int) * _ + _ = _
      lib_int
    rw [← e3]; exact q

end LibAccFE3

#print axioms LibAccFE3.isZ
#print axioms LibAccFE3.pr
#print axioms LibAccFE3.N
#print axioms LibAccFE3.A
#print axioms LibAccFE3.B
#print axioms LibAccFE3.A_succ
#print axioms LibAccFE3.B_succ
#print axioms LibAccFE3.E
#print axioms LibAccFE3.mul1
#print axioms LibAccFE3.sh5
#print axioms LibAccFE3.e_step
#print axioms LibAccFE3.sumV_zero
#print axioms LibAccFE3.sumV_indZ
#print axioms LibAccFE3.e_zero
#print axioms LibAccFE3.nn_comb
#print axioms LibAccFE3.e_bound

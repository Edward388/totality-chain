/-
  lib/acc/AccGTPowZ.lean — T46 shared library, P vs NP cell 5' (round 1645, MixLB route (f2), step 1): integer sums
  and the multinomial expansion by base-n digits over Int (powZ_expand: (Σ_{j<n} u j)^e = Σ_{i<n^e} Π_{q<e}
  u (digit q of i)), and congruences raised to a power with an explicit quotient (pow_shift: (W + p K)^e = W^e +
  p powQ W p K e). These carry a MOD_p gate over gates that are themselves mod-p sums of terms (layered MOD_p
  circuits, Grolmusz–Tardos Lemma 3.2, SIAM J. Comput. 29 (2000), p. 1213). Lean 4 core only, proofs by hand,
  no axioms.
-/
import lib.acc.AccGTPow
import lib.IntRing

namespace LibAccGTPowZ
open LibMod
open LibAccBlkSum (blk_md blk_dv)

/-- Σ_{i<M} f i over Int. -/
def sumZ (f : Nat → Int) : Nat → Int
  | 0 => 0
  | M + 1 => sumZ f M + f M

theorem sumZ_shift (f : Nat → Int) (a : Nat) : ∀ b, sumZ f (a + b) = sumZ f a + sumZ (fun j => f (a + j)) b
  | 0 => (show sumZ f a = sumZ f a + 0 by lib_int)
  | b + 1 => by
    show sumZ f (a + b) + f (a + b) = sumZ f a + (sumZ (fun j => f (a + j)) b + f (a + b))
    rw [sumZ_shift f a b]
    generalize sumZ f a = A
    generalize sumZ (fun j => f (a + j)) b = B
    generalize f (a + b) = C
    lib_int

theorem sumZ_blocks (f : Nat → Int) (n : Nat) : ∀ M,
    sumZ f (n * M) = sumZ (fun i => sumZ (fun j => f (n * i + j)) n) M
  | 0 => rfl
  | M + 1 => by
    show sumZ f (n * M + n) = sumZ (fun i => sumZ (fun j => f (n * i + j)) n) M + sumZ (fun j => f (n * M + j)) n
    rw [sumZ_shift, sumZ_blocks f n M]

theorem sumZ_congr (f g : Nat → Int) : ∀ M, (∀ i, i < M → f i = g i) → sumZ f M = sumZ g M
  | 0, _ => rfl
  | M + 1, h => by
    show sumZ f M + f M = sumZ g M + g M
    rw [sumZ_congr f g M (fun i hi => h i (Nat.lt_succ_of_lt hi)), h M (Nat.lt_succ_self M)]

theorem sumZ_mulR (f : Nat → Int) (c : Int) : ∀ M, sumZ f M * c = sumZ (fun i => f i * c) M
  | 0 => (show (0 : Int) * c = 0 by lib_int)
  | M + 1 => by
    show (sumZ f M + f M) * c = sumZ (fun i => f i * c) M + f M * c
    rw [← sumZ_mulR f c M]
    generalize sumZ f M = s
    generalize f M = y
    lib_int

theorem sumZ_mulL (f : Nat → Int) (c : Int) : ∀ M, c * sumZ f M = sumZ (fun i => c * f i) M
  | 0 => (show c * (0 : Int) = 0 by lib_int)
  | M + 1 => by
    show c * (sumZ f M + f M) = sumZ (fun i => c * f i) M + c * f M
    rw [← sumZ_mulL f c M]
    generalize sumZ f M = s
    generalize f M = y
    lib_int

/-- W^e over Int, by recursion. -/
def pwZ (W : Int) : Nat → Int
  | 0 => 1
  | e + 1 => pwZ W e * W

/-- Π of u over the first e base-n digits of i (Int). -/
def prodZ (u : Nat → Int) (n : Nat) (i : Nat) : Nat → Int
  | 0 => 1
  | e + 1 => u (md n i) * prodZ u n (dv n i) e

theorem prodZ_step (u : Nat → Int) (n i j e : Nat) (hj : j < n) :
    prodZ u n (n * i + j) (e + 1) = u j * prodZ u n i e := by
  show u (md n (n * i + j)) * prodZ u n (dv n (n * i + j)) e = u j * prodZ u n i e
  rw [blk_md n i j hj, blk_dv n i j hj]

/-- **multinomial expansion by digits, Int.** -/
theorem powZ_expand (u : Nat → Int) (n : Nat) : ∀ e, pwZ (sumZ u n) e = sumZ (fun i => prodZ u n i e) (n ^ e)
  | 0 => (show (1 : Int) = 0 + 1 by lib_int)
  | e + 1 => by
    show pwZ (sumZ u n) e * sumZ u n = sumZ (fun i => prodZ u n i (e + 1)) (n ^ e * n)
    rw [powZ_expand u n e, Nat.mul_comm (n ^ e) n, sumZ_blocks, sumZ_mulR]
    refine sumZ_congr _ _ (n ^ e) (fun i _ => ?_)
    show prodZ u n i e * sumZ u n = sumZ (fun j => prodZ u n (n * i + j) (e + 1)) n
    rw [sumZ_mulL]
    exact sumZ_congr _ _ n (fun j hj => by
      rw [prodZ_step u n i j e hj]
      generalize prodZ u n i e = A
      generalize u j = B
      lib_int)

/-- the quotient of (W + p K)^e - W^e by p. -/
def powQ (W p K : Int) : Nat → Int
  | 0 => 0
  | e + 1 => powQ W p K e * (W + p * K) + pwZ W e * K

/-- **a congruence raised to a power.** -/
theorem pow_shift (W p K : Int) : ∀ e, pwZ (W + p * K) e = pwZ W e + p * powQ W p K e
  | 0 => (show (1 : Int) = 1 + p * 0 by lib_int)
  | e + 1 => by
    show pwZ (W + p * K) e * (W + p * K) = pwZ W e * W + p * (powQ W p K e * (W + p * K) + pwZ W e * K)
    rw [pow_shift W p K e]
    generalize pwZ W e = A
    generalize powQ W p K e = Q
    lib_int

theorem pwZ_cast (v : Nat) : ∀ e, ((v ^ e : Nat) : Int) = pwZ (v : Int) e
  | 0 => rfl
  | e + 1 => by
    show ((v ^ e * v : Nat) : Int) = pwZ (v : Int) e * (v : Int)
    rw [← pwZ_cast v e]; rfl

end LibAccGTPowZ

#print axioms LibAccGTPowZ.sumZ_shift
#print axioms LibAccGTPowZ.sumZ_blocks
#print axioms LibAccGTPowZ.sumZ_congr
#print axioms LibAccGTPowZ.sumZ_mulR
#print axioms LibAccGTPowZ.sumZ_mulL
#print axioms LibAccGTPowZ.prodZ_step
#print axioms LibAccGTPowZ.powZ_expand
#print axioms LibAccGTPowZ.pow_shift
#print axioms LibAccGTPowZ.pwZ_cast

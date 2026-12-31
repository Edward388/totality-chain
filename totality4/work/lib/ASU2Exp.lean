/-
  lib/ASU2Exp.lean — T46 shared library (G2530–G2532, for agent3 (SU(2) Haar moments for every n)):
    sr, sr_shift, sr_add, sr_mul, sr_congr   finite sums Σ_{m < N} f m
    chiDown, t_chi                           t χ_m = χ_{m+1} + χ_{m−1}  (χ_{−1} := 0)
    expand                                   tⁿ = Σ_{m ≤ n} ballot(n, m) χ_m    (every n)
    odd, odd_two, ballot_par                 n + m odd ⇒ ballot(n, m) = 0        (odd Haar moments vanish)
    ballot_diag                              ballot(n, n) = 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASU2Mom

namespace LibASU2Exp
open LibInt LibAVPoly LibAWeil LibASU2 LibASU2Mom

def sr (f : Nat → Int) : Nat → Int
  | 0 => 0
  | N + 1 => sr f N + f N

theorem sr_shift (f : Nat → Int) : ∀ N, sr f (N + 1) = f 0 + sr (fun m => f (m + 1)) N
  | 0 => by show 0 + f 0 = f 0 + 0; lib_int
  | N + 1 => by
    show sr f (N + 1) + f (N + 1) = f 0 + (sr (fun m => f (m + 1)) N + f (N + 1))
    rw [sr_shift f N]
    generalize sr (fun m => f (m + 1)) N = A
    lib_int

theorem sr_add (f g : Nat → Int) : ∀ N, sr (fun m => f m + g m) N = sr f N + sr g N
  | 0 => by show (0 : Int) = 0 + 0; lib_int
  | N + 1 => by
    show sr (fun m => f m + g m) N + (f N + g N) = sr f N + f N + (sr g N + g N)
    rw [sr_add f g N]
    generalize sr f N = A
    generalize sr g N = B
    lib_int

theorem sr_mul (t : Int) (f : Nat → Int) : ∀ N, t * sr f N = sr (fun m => t * f m) N
  | 0 => by show t * 0 = 0; lib_int
  | N + 1 => by
    show t * (sr f N + f N) = sr (fun m => t * f m) N + t * f N
    rw [← sr_mul t f N]
    generalize sr f N = A
    lib_int

theorem sr_congr (f g : Nat → Int) (h : ∀ m, f m = g m) : ∀ N, sr f N = sr g N
  | 0 => rfl
  | N + 1 => by show sr f N + f N = sr g N + g N; rw [sr_congr f g h N, h N]

def chiDown (t : Int) : Nat → Int
  | 0 => 0
  | m + 1 => chi t m

theorem t_chi (t : Int) : ∀ m, t * chi t m = chi t (m + 1) + chiDown t m
  | 0 => by show t * 1 = t + 0; lib_int
  | m + 1 => by
    show t * chi t (m + 1) = t * chi t (m + 1) - 1 * chi t m + chi t m
    generalize t * chi t (m + 1) = A
    generalize chi t m = B
    lib_int

def S (t : Int) (n : Nat) : Int := sr (fun m => (ballot n m : Int) * chi t m) (n + 1)

/-- **Character expansion of tⁿ, every n.** -/
theorem expand (t : Int) : ∀ n, powZ t n = S t n
  | 0 => rfl
  | n + 1 => by
    show t * powZ t n = S t (n + 1)
    rw [expand t n]
    show t * sr (fun m => (ballot n m : Int) * chi t m) (n + 1) = sr (fun m => (ballot (n + 1) m : Int) * chi t m) (n + 2)
    rw [sr_mul]
    -- t c χ_m = c χ_{m+1} + c χ_{m-1}
    have e1 : ∀ m, t * ((ballot n m : Int) * chi t m) =
        (ballot n m : Int) * chi t (m + 1) + (ballot n m : Int) * chiDown t m := fun m => by
      have h := t_chi t m
      calc t * ((ballot n m : Int) * chi t m) = (ballot n m : Int) * (t * chi t m) := by lib_int
        _ = (ballot n m : Int) * (chi t (m + 1) + chiDown t m) := by rw [h]
        _ = _ := by lib_int
    rw [sr_congr _ _ e1, sr_add]
    -- right side
    rw [sr_shift (fun m => (ballot (n + 1) m : Int) * chi t m) (n + 1)]
    have e2 : ∀ m, (fun m => (ballot (n + 1) m : Int) * chi t m) (m + 1) =
        (ballot n m : Int) * chi t (m + 1) + (ballot n (m + 2) : Int) * chi t (m + 1) := fun m => by
      show ((ballot n m + ballot n (m + 2) : Nat) : Int) * chi t (m + 1) = _
      show ((ballot n m : Int) + (ballot n (m + 2) : Int)) * chi t (m + 1) = _
      lib_int
    rw [sr_congr _ _ e2, sr_add]
    -- the down part
    rw [sr_shift (fun m => (ballot n m : Int) * chiDown t m) n]
    have e3 : ∀ m, (fun m => (ballot n m : Int) * chiDown t m) (m + 1) = (ballot n (m + 1) : Int) * chi t m :=
      fun _ => rfl
    rw [sr_congr _ _ e3]
    -- boundary: sr (c(n, m+1) χ_m) n = c(n,1) χ_0 + sr (c(n, m+2) χ_{m+1}) (n + 1)
    have hz1 : ballot n (n + 1) = 0 := ballot_zero n (n + 1) (Nat.lt_succ_self n)
    have hz2 : ballot n (n + 2) = 0 := ballot_zero n (n + 2) (Nat.lt_succ_of_lt (Nat.lt_succ_self n))
    have b1 : sr (fun m => (ballot n (m + 1) : Int) * chi t m) n =
        sr (fun m => (ballot n (m + 1) : Int) * chi t m) (n + 1) := by
      show _ = sr _ n + (ballot n (n + 1) : Int) * chi t n
      rw [hz1]; show _ = _ + (0 : Int) * _; lib_int
    have b2 : sr (fun m => (ballot n (m + 2) : Int) * chi t (m + 1)) (n + 1) =
        sr (fun m => (ballot n (m + 2) : Int) * chi t (m + 1)) n := by
      show sr _ n + (ballot n (n + 2) : Int) * chi t (n + 1) = _
      rw [hz2]; show _ + (0 : Int) * _ = _; lib_int
    rw [b1, sr_shift (fun m => (ballot n (m + 1) : Int) * chi t m) n, b2]
    show _ = (ballot (n + 1) 0 : Int) * chi t 0 + _
    have e4 : (ballot (n + 1) 0 : Int) = (ballot n 1 : Int) := rfl
    rw [e4]
    show sr (fun m => (ballot n m : Int) * chi t (m + 1)) (n + 1) + ((ballot n 0 : Int) * 0 +
      ((ballot n 1 : Int) * chi t 0 + sr (fun m => (ballot n (m + 2) : Int) * chi t (m + 1)) n)) = _
    generalize (ballot n 0 : Int) = Z
    generalize sr (fun m => (ballot n m : Int) * chi t (m + 1)) (n + 1) = A
    generalize sr (fun m => (ballot n (m + 2) : Int) * chi t (m + 1)) n = B
    generalize (ballot n 1 : Int) * chi t 0 = C
    lib_int

def odd : Nat → Bool
  | 0 => false
  | n + 1 => !odd n

theorem odd_two (n : Nat) : odd (n + 2) = odd n := by
  show (!(!odd n)) = odd n
  cases odd n <;> rfl

theorem ballot_par_pair : ∀ n, (∀ m, odd (n + m) = true → ballot n m = 0)
  | 0 => fun m h => by
    cases m with
    | zero => exact Bool.noConfusion h
    | succ m => rfl
  | n + 1 => fun m h => by
    cases m with
    | zero =>
      show ballot n 1 = 0
      exact ballot_par_pair n 1 h
    | succ m =>
      show ballot n m + ballot n (m + 2) = 0
      have h1 : odd (n + m) = true := by
        rw [show n + 1 + (m + 1) = n + m + 2 by lib_nat, odd_two] at h
        exact h
      have h2 : odd (n + (m + 2)) = true := by
        show odd (n + m + 2) = true
        rw [odd_two]; exact h1
      rw [ballot_par_pair n m h1, ballot_par_pair n (m + 2) h2]

/-- **Odd Haar moments vanish.** -/
theorem ballot_par (n m : Nat) (h : odd (n + m) = true) : ballot n m = 0 := ballot_par_pair n m h

theorem ballot_diag : ∀ n, ballot n n = 1
  | 0 => rfl
  | n + 1 => by
    show ballot n n + ballot n (n + 2) = 1
    rw [ballot_diag n, ballot_zero n (n + 2) (Nat.lt_succ_of_lt (Nat.lt_succ_self n))]

end LibASU2Exp

#print axioms LibASU2Exp.sr_shift
#print axioms LibASU2Exp.t_chi
#print axioms LibASU2Exp.expand
#print axioms LibASU2Exp.ballot_par
#print axioms LibASU2Exp.ballot_diag

#print axioms LibASU2Exp.sr_add
#print axioms LibASU2Exp.sr_mul
#print axioms LibASU2Exp.sr_congr
#print axioms LibASU2Exp.odd_two
#print axioms LibASU2Exp.ballot_par_pair

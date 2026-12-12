/-
  ns/TailTime — G859c2-s6g-sum / G795-C2: the time-integrated high-frequency tail is controlled by the H² time sum.
  If at every step the tail beyond the cutoff satisfies c·tail_t ≤ A_t (ns/ShellTail, c = 4^J for the enstrophy tail
  beyond 2^J) and the step h is nonnegative, then
      c·Σ_{t<n} h·tail_t ≤ Σ_{t<n} h·A_t,
  so a cutoff-uniform bound Σ h·A_t ≤ S_A (the single open bound of G795-C2) makes the time-integrated tail at most
  S_A/4^J, uniformly in the larger cutoff and in n. Over any cone.
    mul_sum     c·Σ f = Σ c·f
    time_tail   the bound above
  Lean 4 core plus ns/ShellBudget.
-/
import ns.ShellBudget

namespace TailTime
open DetChain NSChain LibRing DyadicLarge

variable {R : Type} (K : CRing R)

theorem mul_sum (c : R) (f : Nat → R) : ∀ n, K.mul c (sumN K f n) = sumN K (fun j => K.mul c (f j)) n
  | 0 => by
    show K.mul c K.zero = K.zero
    lib_ring
  | n + 1 => by
    show K.mul c (K.add (sumN K f n) (f n)) = K.add (sumN K (fun j => K.mul c (f j)) n) (K.mul c (f n))
    rw [← mul_sum c f n]
    generalize sumN K f n = s
    generalize f n = a
    lib_ring

theorem time_tail (P : Cone K) (c h : R) (tl A : Nat → R) (hh : P.nn h)
    (ht : ∀ t, Le K P (K.mul c (tl t)) (A t)) (n : Nat) :
    Le K P (K.mul c (sumN K (fun t => K.mul h (tl t)) n)) (sumN K (fun t => K.mul h (A t)) n) := by
  have s := ShellBudget.sum_le K P (fun t => K.mul h (K.mul c (tl t))) (fun t => K.mul h (A t))
    (fun t => le_mul_nn K P h _ _ hh (ht t)) n
  have e : K.mul c (sumN K (fun t => K.mul h (tl t)) n) = sumN K (fun t => K.mul h (K.mul c (tl t))) n := by
    rw [mul_sum K c (fun t => K.mul h (tl t)) n]
    have q : ∀ m, sumN K (fun t => K.mul c (K.mul h (tl t))) m = sumN K (fun t => K.mul h (K.mul c (tl t))) m := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        show K.add (sumN K (fun t => K.mul c (K.mul h (tl t))) m) (K.mul c (K.mul h (tl m)))
          = K.add (sumN K (fun t => K.mul h (K.mul c (tl t))) m) (K.mul h (K.mul c (tl m)))
        rw [ih]
        generalize sumN K (fun t => K.mul h (K.mul c (tl t))) m = s
        generalize tl m = a
        lib_ring
    exact q n
  rw [e]
  exact s

end TailTime

#print axioms TailTime.mul_sum
#print axioms TailTime.time_tail

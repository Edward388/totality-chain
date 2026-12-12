/-
  ns/SumConst.lean — T37 (goal G859c2-s3i, piece): partial sums of a sequence bounded by a constant on an interval
  grow at most linearly: Y_{m+t} ≤ c for t < n ⇒ Σ_{t<n} Y_{m+t} ≤ n·c. Used for the A part of Σ Q on windows where
  the local H² bound (ns/H2LocalUniform) holds: h·ν²·Σ A over a window of length n is at most n·h·ν²·Aa, so the
  open bound G859c2-s3i holds on any finite time interval covered by such windows, with a constant growing with time.
    sum_le_const
  Lean 4 core plus ns/BadRun.
-/
import ns.BadRun

namespace SumConst
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGronwall BadCount BadRun

section Ring
variable {R : Type} (K : CRing R) (O : OrdR K)

/-- **Σ_{t<n} Y_{m+t} ≤ n·c from Y_{m+t} ≤ c.** -/
theorem sum_le_const (Y : Nat → R) (c : R) (m : Nat) :
    ∀ n, (∀ t, t < n → Le K O.toCone (Y (m + t)) c) →
      Le K O.toCone (sumN K (fun t => Y (m + t)) n) (K.mul (castN K n) c)
  | 0, _ => ⟨K.zero, O.nn_zero, by show K.add K.zero K.zero = K.mul K.zero c; lib_ring⟩
  | n + 1, h => by
    have ih := sum_le_const Y c m n (fun t ht => h t (Nat.lt_succ_of_lt ht))
    have hn := h n (Nat.lt_succ_self n)
    have s := le_add' K O.toCone _ _ _ _ ih hn
    refine le_trans' K O.toCone _ _ _ s (le_of_eq'' K O.toCone _ _ ?_)
    show K.add (K.mul (castN K n) c) c = K.mul (K.add K.one (castN K n)) c
    lib_ring

end Ring

end SumConst

#print axioms SumConst.sum_le_const

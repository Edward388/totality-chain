/-
  ns/ShellSplit — G859c2-s6g-sum: a finite sum over 0 ≤ i < 2^J regrouped by dyadic shells,
    Σ_{i < 2^J} f i = f 0 + Σ_{j < J} Σ_{i < 2^j} f (2^j + i)      (shell j = [2^j, 2^(j+1)))
  in any commutative ring (exact identity, used to write a band budget as a sum of shell budgets).

    sum_split    Σ_{i < t + k} A i = Σ_{i < t} A i + Σ_{i < k} A (t + i)
    shell_split  the identity above

  Lean 4 core only, proofs by hand, no axioms.
-/
import NSChain
import lib.RingTac
import ns.ShellCouple

namespace ShellSplit
open DetChain NSChain LibRing ShellCouple

variable {R : Type} (K : CRing R)

theorem sum_split (A : Nat → R) (t : Nat) :
    ∀ k, sumN K A (t + k) = K.add (sumN K A t) (sumN K (fun j => A (t + j)) k)
  | 0 => by
    show sumN K A t = K.add (sumN K A t) K.zero
    generalize sumN K A t = s
    lib_ring
  | k + 1 => by
    show K.add (sumN K A (t + k)) (A (t + k)) = K.add (sumN K A t) (K.add (sumN K (fun j => A (t + j)) k) (A (t + k)))
    rw [sum_split A t k]
    generalize sumN K A t = s
    generalize sumN K (fun j => A (t + j)) k = u
    generalize A (t + k) = x
    lib_ring

/-- **Shell decomposition of a dyadic sum.** -/
theorem shell_split (f : Nat → R) :
    ∀ J, sumN K f (2 ^ J) = K.add (f 0) (sumN K (fun j => sumN K (fun i => f (2 ^ j + i)) (2 ^ j)) J)
  | 0 => by
    show K.add K.zero (f 0) = K.add (f 0) K.zero
    generalize f 0 = x
    lib_ring
  | J + 1 => by
    rw [pow2_succ J, sum_split K f (2 ^ J) (2 ^ J), shell_split f J]
    show K.add (K.add (f 0) (sumN K (fun j => sumN K (fun i => f (2 ^ j + i)) (2 ^ j)) J))
        (sumN K (fun j => f (2 ^ J + j)) (2 ^ J))
      = K.add (f 0) (K.add (sumN K (fun j => sumN K (fun i => f (2 ^ j + i)) (2 ^ j)) J)
        (sumN K (fun i => f (2 ^ J + i)) (2 ^ J)))
    generalize f 0 = x
    generalize sumN K (fun j => sumN K (fun i => f (2 ^ j + i)) (2 ^ j)) J = s
    generalize sumN K (fun j => f (2 ^ J + j)) (2 ^ J) = u
    lib_ring

end ShellSplit

#print axioms ShellSplit.sum_split
#print axioms ShellSplit.shell_split

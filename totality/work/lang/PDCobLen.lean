/-
  lang/PDCobLen — SC_MAP step S4d (Poincaré duality by Mayer–Vietoris induction): the coboundary cob m of
  lang/SimpCob on words shorter than m + 1. Deleting a position past the end of a word leaves it unchanged
  (del_out), so for a word σ of length j with j + k = m + 1
      cob m θ σ = Σ_(i<j) (−1)^i θ(del σ i) + (Σ_(i<k) (−1)^(j+i)) θ(σ)                          (cob_short)
  (sum_split, tail_const), and the sign sum vanishes for even k (tail_even), so then cob m θ σ is the honest
  alternating sum over the j letters of σ (cob_even); for odd k it adds ±θ(σ). This isolates how the degree-free
  functionals of lang/PDRel mix degrees, next to the degree parts of lang/PDDeg.
    del_out, tailS, sum_split, tail_const, cob_short, tail_even, cob_even
  Lean 4 core plus lang/PDDeg; proofs by hand (lib_ring), no axioms.
-/
import lang.PDDeg
import lib.RingTac

namespace PDCobLen

open DetChain LibRing LibSum SimpCob

/-- deleting a position past the end leaves the word unchanged. -/
theorem del_out : ∀ (σ : List Nat) (i : Nat), σ.length ≤ i → del σ i = σ
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | x :: l, i + 1, h => congrArg (x :: ·) (del_out l i (Nat.le_of_succ_le_succ h))

section
variable {R : Type} (K : CRing R)

/-- Σ_(i<k) f (j + i). -/
def tailS (f : Nat → R) (j : Nat) : Nat → R
  | 0 => K.zero
  | k + 1 => K.add (tailS f j k) (f (j + k))

theorem sum_split (f : Nat → R) (j : Nat) :
    ∀ k, sum (toSemi K) f (rng (j + k)) = K.add (sum (toSemi K) f (rng j)) (tailS K f j k)
  | 0 => (add_zero' K _).symm
  | k + 1 => by
    show sum (toSemi K) f (rng (j + k + 1)) = K.add (sum (toSemi K) f (rng j)) (K.add (tailS K f j k) (f (j + k)))
    rw [show sum (toSemi K) f (rng (j + k + 1)) = K.add (sum (toSemi K) f (rng (j + k))) (f (j + k)) from
      sum_rng_succ (toSemi K) f (j + k), sum_split f j k]
    lib_ring

theorem tail_const (f c : Nat → R) (j : Nat) (x : R) (hf : ∀ i, f (j + i) = K.mul (c (j + i)) x) :
    ∀ k, tailS K f j k = K.mul (tailS K c j k) x
  | 0 => by
    show K.zero = K.mul K.zero x
    lib_ring
  | k + 1 => by
    show K.add (tailS K f j k) (f (j + k)) = K.mul (K.add (tailS K c j k) (c (j + k))) x
    rw [tail_const f c j x hf k, hf k]
    lib_ring

/-- **cob m on a word of length j with j + k = m + 1.** -/
theorem cob_short (m : Nat) (θ : List Nat → R) (σ : List Nat) (k : Nat) (hk : σ.length + k = m + 1) :
    cob K m θ σ = K.add (sum (toSemi K) (fun i => K.mul (sg K i) (θ (del σ i))) (rng σ.length))
      (K.mul (tailS K (sg K) σ.length k) (θ σ)) := by
  show sum (toSemi K) (fun i => K.mul (sg K i) (θ (del σ i))) (rng (m + 1)) = _
  rw [← hk, sum_split K _ σ.length k,
    tail_const K _ (sg K) σ.length (θ σ) (fun i => by
      show K.mul (sg K (σ.length + i)) (θ (del σ (σ.length + i))) = K.mul (sg K (σ.length + i)) (θ σ)
      rw [del_out σ (σ.length + i) (Nat.le_add_right _ _)]) k]

/-- the alternating signs over an even stretch cancel. -/
theorem tail_even (j : Nat) : ∀ q : Nat, tailS K (sg K) j (2 * q) = K.zero
  | 0 => rfl
  | q + 1 => by
    show K.add (K.add (tailS K (sg K) j (2 * q)) (sg K (j + 2 * q))) (sg K (j + (2 * q + 1))) = K.zero
    rw [tail_even j q]
    show K.add (K.add K.zero (sg K (j + 2 * q))) (K.neg (sg K (j + 2 * q))) = K.zero
    lib_ring

/-- **for an even gap, cob m is the alternating sum over the letters of σ.** -/
theorem cob_even (m : Nat) (θ : List Nat → R) (σ : List Nat) (q : Nat) (hk : σ.length + 2 * q = m + 1) :
    cob K m θ σ = sum (toSemi K) (fun i => K.mul (sg K i) (θ (del σ i))) (rng σ.length) := by
  rw [cob_short K m θ σ (2 * q) hk, tail_even K σ.length q]
  lib_ring

end

end PDCobLen

#print axioms PDCobLen.del_out
#print axioms PDCobLen.tailS
#print axioms PDCobLen.sum_split
#print axioms PDCobLen.tail_const
#print axioms PDCobLen.cob_short
#print axioms PDCobLen.tail_even
#print axioms PDCobLen.cob_even

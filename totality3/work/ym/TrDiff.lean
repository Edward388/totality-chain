/-
  ym/TrDiff — T45, G56e-4b5f (a), pair route (4b5f-6e, step e8b-I): the alternating binomial truncations BonfK.Tr
  term by term, for every order (replaces the cumulative closed forms TrPoly*, whose size overflows ring_z past k = 8):
      Ch            Pascal binomials in R:  Ch n 0 = 1,  Ch 0 (k+1) = 0,  Ch (n+1) (k+1) = Ch n (k+1) + Ch n k
      tr_diff       Tr n (k+1) = Tr n k + (−1)^{k+1}·Ch n (k+1)·x^{k+1}       (x = 1 − y)
  Lean 4 core only, no axioms.
-/
import ym.BonfK
import ym.AltSplit

namespace TrDiff

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R)

/-- binomial coefficients by Pascal's rule -/
def Ch : Nat → Nat → R
  | 0 => fun k => match k with
    | 0 => K.one
    | _ + 1 => K.zero
  | n + 1 => fun k => match k with
    | 0 => K.one
    | k + 1 => K.add (Ch n (k + 1)) (Ch n k)

theorem ch_zero (n : Nat) : Ch K n 0 = K.one := by
  cases n with
  | zero => rfl
  | succ n => rfl

theorem ch_succ (n k : Nat) : Ch K (n + 1) (k + 1) = K.add (Ch K n (k + 1)) (Ch K n k) := rfl

/-- **one term of the alternating binomial truncation** -/
theorem tr_diff (y : R) : ∀ n k, BonfK.Tr K y n (k + 1)
    = K.add (BonfK.Tr K y n k)
        (K.mul (AltSplit.sgn K (k + 1)) (K.mul (Ch K n (k + 1)) (pwR K (K.add K.one (K.neg y)) (k + 1))))
  | 0, k => by
    show K.one = K.add K.one (K.mul (AltSplit.sgn K (k + 1)) (K.mul K.zero (pwR K (K.add K.one (K.neg y)) (k + 1))))
    generalize AltSplit.sgn K (k + 1) = s
    generalize pwR K (K.add K.one (K.neg y)) (k + 1) = p
    lib_ring
  | n + 1, 0 => by
    have ih := tr_diff y n 0
    rw [BonfK.tr_succ, ih, BonfK.tr_zero, BonfK.tr_zero, ch_succ, ch_zero]
    have e1 : AltSplit.sgn K (0 + 1) = K.mul K.one (K.neg K.one) := rfl
    have e2 : pwR K (K.add K.one (K.neg y)) (0 + 1) = K.mul K.one (K.add K.one (K.neg y)) := rfl
    rw [e1, e2]
    generalize Ch K n (0 + 1) = c
    generalize K.add K.one (K.neg y) = x
    lib_ring
  | n + 1, k + 1 => by
    have ih1 := tr_diff y n (k + 1)
    have ih0 := tr_diff y n k
    rw [BonfK.tr_succ, BonfK.tr_succ, ih1, ch_succ, ih0]
    have e1 : AltSplit.sgn K (k + 1 + 1) = K.mul (AltSplit.sgn K (k + 1)) (K.neg K.one) := rfl
    have e2 : pwR K (K.add K.one (K.neg y)) (k + 1 + 1)
        = K.mul (pwR K (K.add K.one (K.neg y)) (k + 1)) (K.add K.one (K.neg y)) := rfl
    rw [e1, e2]
    generalize BonfK.Tr K y n k = t
    generalize AltSplit.sgn K (k + 1) = s
    generalize Ch K n (k + 1 + 1) = c2
    generalize Ch K n (k + 1) = c1
    generalize pwR K (K.add K.one (K.neg y)) (k + 1) = p
    generalize K.add K.one (K.neg y) = x
    lib_ring

end TrDiff

#print axioms TrDiff.ch_zero
#print axioms TrDiff.ch_succ
#print axioms TrDiff.tr_diff

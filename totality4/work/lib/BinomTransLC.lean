/-
  lib/BinomTransLC.lean — T46 shared library (G1343): the binomial transform preserves log-concavity.

  Ordered commutative ring (YMChain.ORing) with 1 ≠ 0; a with a_k > 0 and a_k a_(k+2) ≤ a_(k+1)²:
    btr n a            z_n = Σ_j C(n,j) a_j            (= cv (bw n 1 a) 1 n)
    btr_rec            z_n = bx n 1 a  (binomial convolution with the constant sequence 1)
    btr_lc             z_n z_(n+2) ≤ z_(n+1)²
    btr_shift_lc       the same for z_n(t) = Σ_j C(n,j) a_(j+t)  (shifted sequence)
  (Special case b = 1 of LibDavenportPolya.davenport_polya.) Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DavenportPolya

namespace LibBinomTransLC
open DetChain LibRing LibNewton YMChain LibLCBinomConv LibLCBinom LibLCHeat LibDavenportPolya

variable {R : Type} (K : CRing R) (O : ORing K)

/-- Binomial transform z_n = Σ_j C(n,j) a_j. -/
def btr (n : Nat) (a : Nat → R) : R := cv K (bw K n K.one a) (fun _ => K.one) n

theorem btr_rec (n : Nat) (a : Nat → R) : btr K n a = bx K n (fun _ => K.one) a := by
  unfold btr; rw [bx_closed]

include O in
theorem one_lc (h10 : K.one ≠ K.zero) :
    (∀ _k : Nat, Pos K O K.one) ∧ ∀ _k : Nat, O.le (K.mul K.one K.one) (K.mul K.one K.one) :=
  ⟨fun _ => one_pos K O h10, fun _ => O.le_refl _⟩

/-- **Binomial transform of a positive log-concave sequence is log-concave.** -/
theorem btr_lc (h10 : K.one ≠ K.zero) (a : Nat → R)
    (ha : ∀ k, Pos K O (a k)) (hla : ∀ k, O.le (K.mul (a k) (a (k + 2))) (K.mul (a (k + 1)) (a (k + 1)))) (n : Nat) :
    O.le (K.mul (btr K n a) (btr K (n + 2) a)) (K.mul (btr K (n + 1) a) (btr K (n + 1) a)) := by
  rw [btr_rec, btr_rec, btr_rec]
  exact davenport_polya K O h10 (fun _ => K.one) a (one_lc K O h10).1 (one_lc K O h10).2 ha hla n

/-- Shifted sequences stay positive log-concave, so z_n(t) = Σ_j C(n,j) a_(j+t) is log-concave in n. -/
theorem btr_shift_lc (h10 : K.one ≠ K.zero) (a : Nat → R)
    (ha : ∀ k, Pos K O (a k)) (hla : ∀ k, O.le (K.mul (a k) (a (k + 2))) (K.mul (a (k + 1)) (a (k + 1)))) (t n : Nat) :
    O.le (K.mul (btr K n (fun j => a (j + t))) (btr K (n + 2) (fun j => a (j + t))))
      (K.mul (btr K (n + 1) (fun j => a (j + t))) (btr K (n + 1) (fun j => a (j + t)))) := by
  apply btr_lc K O h10 (fun j => a (j + t)) (fun k => ha (k + t))
  intro k
  have h := hla (k + t)
  rw [show k + t + 2 = k + 2 + t by lib_nat, show k + t + 1 = k + 1 + t by lib_nat] at h
  exact h

end LibBinomTransLC

#print axioms LibBinomTransLC.btr_rec
#print axioms LibBinomTransLC.btr_lc
#print axioms LibBinomTransLC.btr_shift_lc

#print axioms LibBinomTransLC.one_lc

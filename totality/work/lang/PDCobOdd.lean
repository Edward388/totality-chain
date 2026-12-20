/-
  lang/PDCobOdd — SC_MAP step S4d (Poincaré duality by Mayer–Vietoris induction): the odd gap left open by
  lang/PDCobLen. For a word σ of length j with j + (2q + 1) = m + 1 the sign sum over the gap is (−1)^j (tail_odd), so
      cob m θ σ = Σ_(i<j) (−1)^i θ(del σ i) + (−1)^j θ(σ)                                          (cob_odd),
  and a θ whose coboundary vanishes at σ is determined there by its values on the words with one letter deleted:
      θ(σ) = −(−1)^j Σ_(i<j) (−1)^i θ(del σ i)                                                     (odd_solve).
    sg_shift, sg_self, tail_odd, cob_odd, solve, odd_solve
  Lean 4 core plus lang/PDCobLen; proofs by hand (lib_ring), no axioms.
-/
import lang.PDCobLen
import lib.RingTac

namespace PDCobOdd

open DetChain LibRing LibSum SimpCob
open PDCobLen (tailS tail_even cob_short)

section
variable {R : Type} (K : CRing R)

/-- the sign does not change under an even shift. -/
theorem sg_shift (j : Nat) : ∀ q : Nat, sg K (j + 2 * q) = sg K j
  | 0 => rfl
  | q + 1 => by
    show K.neg (K.neg (sg K (j + 2 * q))) = sg K j
    rw [sg_shift j q]
    lib_ring

theorem sg_self : ∀ j : Nat, K.mul (sg K j) (sg K j) = K.one
  | 0 => by
    show K.mul K.one K.one = K.one
    lib_ring
  | j + 1 => by
    show K.mul (K.neg (sg K j)) (K.neg (sg K j)) = K.one
    rw [show K.mul (K.neg (sg K j)) (K.neg (sg K j)) = K.mul (sg K j) (sg K j) from by lib_ring]
    exact sg_self j

/-- the alternating signs over an odd stretch leave the first one. -/
theorem tail_odd (j q : Nat) : tailS K (sg K) j (2 * q + 1) = sg K j := by
  show K.add (tailS K (sg K) j (2 * q)) (sg K (j + 2 * q)) = sg K j
  rw [tail_even K j q, sg_shift K j q]
  lib_ring

/-- **for an odd gap, cob m adds (−1)^j θ(σ) to the alternating sum over the letters of σ.** -/
theorem cob_odd (m : Nat) (θ : List Nat → R) (σ : List Nat) (q : Nat) (hk : σ.length + (2 * q + 1) = m + 1) :
    cob K m θ σ = K.add (sum (toSemi K) (fun i => K.mul (sg K i) (θ (del σ i))) (rng σ.length))
      (K.mul (sg K σ.length) (θ σ)) := by
  rw [cob_short K m θ σ (2 * q + 1) hk, tail_odd K σ.length q]

theorem solve (s S t : R) (hs : K.mul s s = K.one) (h : K.add S (K.mul s t) = K.zero) :
    t = K.neg (K.mul s S) := by
  have h1 : t = K.mul K.one t := by lib_ring
  have h2 : K.mul (K.mul s s) t = K.add (K.mul s (K.add S (K.mul s t))) (K.neg (K.mul s S)) := by lib_ring
  have h3 : K.add (K.mul s K.zero) (K.neg (K.mul s S)) = K.neg (K.mul s S) := by lib_ring
  rw [← hs, h2, h, h3] at h1
  exact h1

/-- **a cochain with vanishing coboundary at an odd-gap word is determined there by its shorter words.** -/
theorem odd_solve (m : Nat) (θ : List Nat → R) (σ : List Nat) (q : Nat) (hk : σ.length + (2 * q + 1) = m + 1)
    (h : cob K m θ σ = K.zero) :
    θ σ = K.neg (K.mul (sg K σ.length)
      (sum (toSemi K) (fun i => K.mul (sg K i) (θ (del σ i))) (rng σ.length))) := by
  rw [cob_odd K m θ σ q hk] at h
  exact solve K _ _ _ (sg_self K σ.length) h

end

end PDCobOdd

#print axioms PDCobOdd.sg_shift
#print axioms PDCobOdd.sg_self
#print axioms PDCobOdd.tail_odd
#print axioms PDCobOdd.cob_odd
#print axioms PDCobOdd.solve
#print axioms PDCobOdd.odd_solve

/-
  lib/LeibnizTest.lean — T46 shared library: the alternating series test (ordered field, 1 ≠ 0).
    sgn n                   (−1)^n
    sgn_cases               (−1)^n = 1 or −1
    alt a                   the partial sums Σ_{k<n} (−1)^k a_k
    tail a n j              Σ_{i<j} (−1)^i a_{n+i}, by the recursion tail a n (j+1) = a_n − tail a (n+1) j
    tail_bound              a decreasing and ≥ 0 ⇒ 0 ≤ tail a n j ≤ a_n
    alt_shift               alt a (n + j) = alt a n + (−1)^n tail a n j
    alt_close               |alt a (n + j) − alt a n| ≤ a_n
    leibniz_cauchy          moreover a_n → 0 ⇒ the partial sums are Cauchy
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SeqCont
import lib.SConvPoly

namespace LibLeibnizTest
open DetChain LibRing LibCS LibGron LibCauchy LibMetricTop LibSeqCont LibSConvPoly

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P)

def sgn : Nat → R
  | 0 => K.one
  | n + 1 => K.neg (sgn n)

theorem sgn_cases : ∀ n, sgn K n = K.one ∨ sgn K n = K.neg K.one
  | 0 => Or.inl rfl
  | n + 1 => by
    cases sgn_cases n with
    | inl h => exact Or.inr (by show K.neg (sgn K n) = _; rw [h])
    | inr h => exact Or.inl (by show K.neg (sgn K n) = _; rw [h]; lib_ring)

def alt (a : Nat → R) : Nat → R := fsum K (fun k => K.mul (sgn K k) (a k))

def tail (a : Nat → R) : Nat → Nat → R
  | _, 0 => K.zero
  | n, j + 1 => sub K (a n) (tail a (n + 1) j)

theorem tail_bound (a : Nat → R) (hnn : ∀ k, P.nn (a k)) (hdec : ∀ k, le K P (a (k + 1)) (a k)) :
    ∀ j n, P.nn (tail K a n j) ∧ le K P (tail K a n j) (a n)
  | 0, n => ⟨P.nn_zero, by
      show P.nn (sub K (a n) K.zero)
      rw [show sub K (a n) K.zero = a n by unfold sub; lib_ring]; exact hnn n⟩
  | j + 1, n => by
    obtain ⟨h1, h2⟩ := tail_bound a hnn hdec j (n + 1)
    constructor
    · -- a_n − T ≥ a_n − a_{n+1} + (a_{n+1} − T) ≥ 0
      show P.nn (sub K (a n) (tail K a (n + 1) j))
      have t := P.nn_add _ _ (hdec n) h2
      rw [show K.add (sub K (a n) (a (n + 1))) (sub K (a (n + 1)) (tail K a (n + 1) j))
        = sub K (a n) (tail K a (n + 1) j) by unfold sub; lib_ring] at t
      exact t
    · show P.nn (sub K (a n) (sub K (a n) (tail K a (n + 1) j)))
      rw [show sub K (a n) (sub K (a n) (tail K a (n + 1) j)) = tail K a (n + 1) j by unfold sub; lib_ring]
      exact h1

theorem alt_shift (a : Nat → R) : ∀ j n, alt K a (n + j) = K.add (alt K a n) (K.mul (sgn K n) (tail K a n j))
  | 0, n => by
    show alt K a n = K.add (alt K a n) (K.mul (sgn K n) K.zero)
    lib_ring
  | j + 1, n => by
    have q : n + (j + 1) = n + 1 + j := by lib_nat
    rw [q, alt_shift a j (n + 1)]
    show K.add (K.add (alt K a n) (K.mul (sgn K n) (a n))) (K.mul (K.neg (sgn K n)) (tail K a (n + 1) j))
      = K.add (alt K a n) (K.mul (sgn K n) (sub K (a n) (tail K a (n + 1) j)))
    unfold sub; lib_ring

theorem alt_close (a : Nat → R) (hnn : ∀ k, P.nn (a k)) (hdec : ∀ k, le K P (a (k + 1)) (a k)) (n j : Nat) :
    Close K P (a n) (alt K a (n + j)) (alt K a n) := by
  obtain ⟨h1, h2⟩ := tail_bound K P a hnn hdec j n
  have c : Close K P (a n) (tail K a n j) K.zero := by
    constructor
    · show P.nn (sub K (a n) (sub K (tail K a n j) K.zero))
      rw [show sub K (a n) (sub K (tail K a n j) K.zero) = sub K (a n) (tail K a n j) by unfold sub; lib_ring]
      exact h2
    · show P.nn (sub K (a n) (sub K K.zero (tail K a n j)))
      rw [show sub K (a n) (sub K K.zero (tail K a n j)) = K.add (a n) (tail K a n j) by unfold sub; lib_ring]
      exact P.nn_add _ _ (hnn n) h1
  have c' : Close K P (a n) (K.mul (sgn K n) (tail K a n j)) K.zero := by
    cases sgn_cases K n with
    | inl h => rw [h, show K.mul K.one (tail K a n j) = tail K a n j by lib_ring]; exact c
    | inr h =>
      have t := close_neg K P c
      rw [h, show K.mul (K.neg K.one) (tail K a n j) = K.neg (tail K a n j) by lib_ring]
      rw [show K.neg K.zero = K.zero by lib_ring] at t
      exact t
  apply close_of_sub K P
  rw [alt_shift K a j n, show sub K (K.add (alt K a n) (K.mul (sgn K n) (tail K a n j))) (alt K a n)
    = K.mul (sgn K n) (tail K a n j) by unfold sub; lib_ring]
  exact c'

include F in
/-- **Alternating series test.** -/
theorem leibniz_cauchy (a : Nat → R) (hnn : ∀ k, P.nn (a k)) (hdec : ∀ k, le K P (a (k + 1)) (a k))
    (h0 : SConv K P (kSp K P) a K.zero) : Cauchy K P (alt K a) := fun e he => by
  have hh := half_pos K P F he
  obtain ⟨N, hN⟩ := h0 _ hh
  refine ⟨N, fun m n hm hn => ?_⟩
  have bN : le K P (a N) (half K P F e) := by
    have t := (hN N (Nat.le_refl N)).1
    show P.nn (sub K (half K P F e) (a N))
    have q : sub K (half K P F e) (sub K (a N) K.zero) = sub K (half K P F e) (a N) := by unfold sub; lib_ring
    rw [← q]; exact t
  obtain ⟨i, hi⟩ := Nat.le.dest hm
  obtain ⟨j, hj⟩ := Nat.le.dest hn
  have c1 := close_mono K P bN (alt_close K P a hnn hdec N i)
  have c2 := close_mono K P bN (alt_close K P a hnn hdec N j)
  rw [hi] at c1; rw [hj] at c2
  have c := close_tri K P c1 (close_symm K P c2)
  rw [half_add K P F he] at c
  exact c

end LibLeibnizTest

#print axioms LibLeibnizTest.sgn_cases
#print axioms LibLeibnizTest.tail_bound
#print axioms LibLeibnizTest.alt_shift
#print axioms LibLeibnizTest.alt_close
#print axioms LibLeibnizTest.leibniz_cauchy

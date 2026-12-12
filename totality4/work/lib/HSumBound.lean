/-
  lib/HSumBound.lean — T46 shared library: partial sums of h_k against Π (1 − x_i).

    hsumTo l N     Σ_{k ≤ N} h_k(l)
    hsumTo_nil     hsumTo [] N = 1
    hsumTo_cons    hsumTo (a :: l) (N + 1) = hsumTo l (N + 1) + a · hsumTo (a :: l) N     (any commutative ring)
    hsumTo_nn      x_i ≥ 0 ⇒ 0 ≤ hsumTo l N
    hsum_bound     0 ≤ x_i ≤ 1:  Π (1 − x_i) · Σ_{k ≤ N} h_k ≤ 1      (partial sums of 1/Π(1 − x))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Weierstrass
import lib.HHIneq

namespace LibHSumBound
open DetChain LibRing LibNewton YMChain LibPascalLC LibHDual LibHHIneq LibWeierstrass

variable {R : Type} (K : CRing R) (O : ORing K)

def hsumTo (l : List R) : Nat → R
  | 0 => hh K l 0
  | N + 1 => K.add (hsumTo l N) (hh K l (N + 1))

theorem hsumTo_nil : ∀ N, hsumTo K ([] : List R) N = K.one
  | 0 => rfl
  | N + 1 => by
    show K.add (hsumTo K [] N) K.zero = K.one
    rw [hsumTo_nil N]; lib_ring

theorem hsumTo_cons (a : R) (l : List R) : ∀ N,
    hsumTo K (a :: l) (N + 1) = K.add (hsumTo K l (N + 1)) (K.mul a (hsumTo K (a :: l) N))
  | 0 => by
    show K.add (hh K l 0) (K.add (hh K l 1) (K.mul a (hh K l 0))) =
      K.add (K.add (hh K l 0) (hh K l 1)) (K.mul a (hh K l 0))
    lib_ring
  | N + 1 => by
    show K.add (hsumTo K (a :: l) (N + 1)) (K.add (hh K l (N + 2)) (K.mul a (hstep K a (hh K l) (N + 1)))) =
      K.add (K.add (hsumTo K l (N + 1)) (hh K l (N + 2))) (K.mul a (K.add (hsumTo K (a :: l) N) (hstep K a (hh K l) (N + 1))))
    rw [hsumTo_cons a l N]; lib_ring

theorem hsumTo_nn (l : List R) (hx : ∀ x, List.Mem x l → O.le K.zero x) : ∀ N, O.le K.zero (hsumTo K l N)
  | 0 => hh_nn K O l hx 0
  | N + 1 => congr_le K O (by lib_ring) rfl
      (O.add_le_add _ _ _ _ (hsumTo_nn l hx N) (hh_nn K O l hx (N + 1)))

theorem hsum_bound : ∀ l : List R, (∀ x, List.Mem x l → O.le K.zero x ∧ O.le x K.one) →
    ∀ N, O.le (K.mul (prod1m K l) (hsumTo K l N)) K.one
  | [], _, N => by
    rw [hsumTo_nil K N]
    show O.le (K.mul K.one K.one) K.one
    exact congr_le K O (by lib_ring) rfl (O.le_refl K.one)
  | a :: l, hx, N => by
    have ha := hx a (List.Mem.head l)
    have hl : ∀ x, List.Mem x l → O.le K.zero x ∧ O.le x K.one := fun x hm => hx x (List.Mem.tail a hm)
    have ih := hsum_bound l hl
    have hP := prod1m_nn K O l hl
    have h1a := LibChebPow.sub_nn K O ha.2
    induction N with
    | zero =>
      have h0 : O.le (prod1m K l) K.one := by
        have := ih 0
        rw [show hsumTo K l 0 = K.one from hh_zero K l] at this
        exact congr_le K O (by lib_ring) rfl this
      show O.le (K.mul (K.mul (sub K K.one a) (prod1m K l)) (hh K (a :: l) 0)) K.one
      rw [hh_zero K (a :: l)]
      have t := O.mul_nonneg _ _ ha.1 hP
      have s := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ h0 t) (O.le_refl (K.neg (K.mul a (prod1m K l))))
      exact congr_le K O (by unfold sub; lib_ring) (by lib_ring) s
    | succ N ihN =>
      rw [hsumTo_cons K a l N]
      have u1 := O.mul_le_mul_right _ _ _ (ih (N + 1)) h1a
      have ihN' : O.le (K.mul (K.mul (sub K K.one a) (prod1m K l)) (hsumTo K (a :: l) N)) K.one := ihN
      have u2 := O.mul_le_mul_right _ _ _ ihN' ha.1
      have s := O.add_le_add _ _ _ _ u1 u2
      show O.le (K.mul (K.mul (sub K K.one a) (prod1m K l))
        (K.add (hsumTo K l (N + 1)) (K.mul a (hsumTo K (a :: l) N)))) K.one
      exact congr_le K O (by lib_ring) (by unfold sub; lib_ring) s

end LibHSumBound

#print axioms LibHSumBound.hsumTo_nil
#print axioms LibHSumBound.hsumTo_cons
#print axioms LibHSumBound.hsumTo_nn
#print axioms LibHSumBound.hsum_bound

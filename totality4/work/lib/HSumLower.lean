/-
  lib/HSumLower.lean — T46 shared library: a lower bound for Π (1 − x_i) · Σ_{k ≤ N} h_k.

    pow_step      0 ≤ a ≤ 1, 0 ≤ p:  (1 − a) p^(N+2) + a (a + p)^(N+1) ≤ (a + p)^(N+2)
    hsum_lower    0 ≤ x_i ≤ 1:  1 − p_1^(N+1) ≤ Π (1 − x_i) · Σ_{k ≤ N} h_k
    hsum_two      0 ≤ x_i ≤ 1:  1 − p_1^(N+1) ≤ Π (1 − x_i) · Σ_{k ≤ N} h_k ≤ 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HSumBound
import lib.HHPow
import lib.Esym2Var

namespace LibHSumLower
open DetChain LibRing LibNewton YMChain LibPascalLC LibChebPow LibHDual LibHHIneq LibHSumBound LibWeierstrass

variable {R : Type} (K : CRing R) (O : ORing K)

theorem pow_step (a p : R) (ha : O.le K.zero a) (ha1 : O.le a K.one) (hp : O.le K.zero p) (N : Nat) :
    O.le (K.add (K.mul (sub K K.one a) (pw K p (N + 1 + 1))) (K.mul a (pw K (K.add a p) (N + 1))))
      (pw K (K.add a p) (N + 1 + 1)) := by
  have hap : O.le K.zero (K.add a p) := congr_le K O (by lib_ring) rfl (O.add_le_add _ _ _ _ ha hp)
  -- p^(N+1) ≤ (a+p)^(N+1)
  have m := pw_mono K O (K.add a p) p hp (congr_le K O (by lib_ring) rfl (O.add_le_add _ _ _ _ ha (O.le_refl p))) (N + 1)
  have m2 := O.mul_le_mul_right _ _ _ m hp
  -- a p^(N+2) ≥ 0
  have t := O.mul_nonneg _ _ ha (pw_nonneg K O p hp (N + 2))
  have s := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ m2 t)
    (O.le_refl (K.add (K.mul a (pw K (K.add a p) (N + 1))) (K.neg (K.mul a (pw K p (N + 1 + 1))))))
  show O.le _ (K.mul (K.mul (pw K (K.add a p) N) (K.add a p)) (K.add a p))
  have e1 : pw K p (N + 1 + 1) = K.mul (pw K p (N + 1)) p := rfl
  have e2 : pw K (K.add a p) (N + 1) = K.mul (pw K (K.add a p) N) (K.add a p) := rfl
  rw [e1, e2] at s ⊢
  exact congr_le K O (by unfold sub; lib_ring) (by lib_ring) s

theorem hsum_lower : ∀ l : List R, (∀ x, List.Mem x l → O.le K.zero x ∧ O.le x K.one) →
    ∀ N, O.le (sub K K.one (pw K (psum K l 1) (N + 1))) (K.mul (prod1m K l) (hsumTo K l N))
  | [], _, N => by
    rw [hsumTo_nil K N]
    show O.le (sub K K.one (K.mul (pw K K.zero N) K.zero)) (K.mul K.one K.one)
    exact congr_le K O (by unfold sub; lib_ring) (by lib_ring) (O.le_refl K.one)
  | a :: l, hx, N => by
    have ha := hx a (List.Mem.head l)
    have hl : ∀ x, List.Mem x l → O.le K.zero x ∧ O.le x K.one := fun x hm => hx x (List.Mem.tail a hm)
    have ih := hsum_lower l hl
    have hp : O.le K.zero (psum K l 1) := LibPsumBasic.psum_nn K O 1 l (fun x hm => (hl x hm).1)
    have h1a := LibChebPow.sub_nn K O ha.2
    have ep : psum K (a :: l) 1 = K.add a (psum K l 1) := by show K.add (K.mul K.one a) _ = _; lib_ring
    rw [ep]
    induction N with
    | zero =>
      have h0 := ih 0
      rw [show hsumTo K l 0 = K.one from hh_zero K l] at h0
      show O.le _ (K.mul (K.mul (sub K K.one a) (prod1m K l)) (hh K (a :: l) 0))
      rw [hh_zero K (a :: l)]
      have e0' : pw K (psum K l 1) (0 + 1) = K.mul K.one (psum K l 1) := rfl
      rw [e0'] at h0
      have u : O.le (K.mul (sub K K.one (K.mul K.one (psum K l 1))) (sub K K.one a))
          (K.mul (K.mul (sub K K.one a) (prod1m K l)) K.one) :=
        congr_le K O rfl (by lib_ring) (O.mul_le_mul_right _ _ _ h0 h1a)
      have t := O.mul_nonneg _ _ ha.1 hp
      have v : O.le (sub K K.one (pw K (K.add a (psum K l 1)) (0 + 1)))
          (K.mul (sub K K.one (K.mul K.one (psum K l 1))) (sub K K.one a)) := by
        have e0 : pw K (K.add a (psum K l 1)) (0 + 1) = K.mul K.one (K.add a (psum K l 1)) := rfl
        rw [e0]
        exact congr_le K O (by unfold sub; lib_ring) (by unfold sub; lib_ring)
          (O.add_le_add _ _ _ _ (O.le_refl (sub K K.one (K.add a (psum K l 1)))) t)
      exact O.le_trans _ _ _ v u
    | succ N ihN =>
      rw [hsumTo_cons K a l N]
      have ihN' : O.le (sub K K.one (pw K (K.add a (psum K l 1)) (N + 1)))
          (K.mul (K.mul (sub K K.one a) (prod1m K l)) (hsumTo K (a :: l) N)) := ihN
      have u1 := O.mul_le_mul_right _ _ _ (ih (N + 1)) h1a
      have u2 := O.mul_le_mul_right _ _ _ ihN' ha.1
      have ps := pow_step K O a (psum K l 1) ha.1 ha.2 hp N
      have s := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ u1 u2) ps)
        (O.le_refl (K.neg (pw K (K.add a (psum K l 1)) (N + 1 + 1))))
      show O.le _ (K.mul (K.mul (sub K K.one a) (prod1m K l))
        (K.add (hsumTo K l (N + 1)) (K.mul a (hsumTo K (a :: l) N))))
      exact congr_le K O (by unfold sub; lib_ring) (by unfold sub; lib_ring) s

theorem hsum_two (l : List R) (hx : ∀ x, List.Mem x l → O.le K.zero x ∧ O.le x K.one) (N : Nat) :
    O.le (sub K K.one (pw K (psum K l 1) (N + 1))) (K.mul (prod1m K l) (hsumTo K l N)) ∧
    O.le (K.mul (prod1m K l) (hsumTo K l N)) K.one :=
  ⟨hsum_lower K O l hx N, hsum_bound K O l hx N⟩

end LibHSumLower

#print axioms LibHSumLower.pow_step
#print axioms LibHSumLower.hsum_lower
#print axioms LibHSumLower.hsum_two

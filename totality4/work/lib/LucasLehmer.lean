/-
  lib/LucasLehmer.lean — T46 shared library, cycle 670 (G501–G505): algebraic part of the Lucas–Lehmer sequence.

    ll P k      s₀ = P, s_{k+1} = s_k² − 2;  ll_V: s_k = V_{2^k}(P, 1)  (Lucas–Lehmer is P = 4)
    L3, om, omb R[√3] = gR K 0 3, ω = 2 + √3, ω̄ = 2 − √3: om_add (ω + ω̄ = 4), om_mul (ωω̄ = 1)
    ll_binet    (s_k, 0) = ω^{2^k} + ω̄^{2^k}   (P = 4)
    ll_root     s_n = 0 ⇒ ω^{2^{n+1}} = −1, ω^{2^{n+2}} = 1   (order 2^{n+2} is agent1 lang/Two2.ord2)
    ll_after    s_n = 0 ⇒ s_{n+1} = −2, s_{n+k+2} = 2
  Lean 4 core only, no axioms.
-/
import lib.LucasRank

namespace LibLucasLehmer
open DetChain LibRing LibLucasSeq LibLucasDbl LibQuad LibQuadGen LibLucasEuler

variable {R : Type} (K : CRing R)

def ll (P : R) : Nat → R
  | 0 => P
  | k + 1 => sub K (K.mul (ll P k) (ll P k)) (two K)

/-- **s_k = V_{2^k}(P, 1).** -/
theorem ll_V (P : R) : ∀ k, ll K P k = V K P K.one (2 ^ k)
  | k => by
    have h : ∀ k, ll K P k = LibLucasComp.it K P K.one k := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
        show sub K (K.mul (ll K P k) (ll K P k)) (two K) = sub K (K.mul (LibLucasComp.it K P K.one k) (LibLucasComp.it K P K.one k)) (K.mul (K.add K.one K.one) (pw K K.one (2 ^ k)))
        rw [ih, LibFermat.pw_one]; generalize LibLucasComp.it K P K.one k = x; show sub K (K.mul x x) (K.add K.one K.one) = _; lib_ring
    rw [h, LibLucasComp.it_V]

abbrev three : R := K.add (two K) K.one
abbrev L3 : CRing (R × R) := gR K K.zero (three K)
abbrev om : R × R := (two K, K.one)
abbrev omb : R × R := (two K, K.neg K.one)

theorem om_add : (L3 K).add (om K) (omb K) = (four K, K.zero) :=
  pext rfl (by show K.add K.one (K.neg K.one) = K.zero; lib_ring)

theorem om_mul : (L3 K).mul (om K) (omb K) = (K.one, K.zero) := pext
  (by show K.add (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.add (K.add K.one K.one) K.one) (K.mul K.one (K.neg K.one))) = K.one; lib_ring)
  (by show K.add (K.add (K.mul (K.add K.one K.one) (K.neg K.one)) (K.mul K.one (K.add K.one K.one))) (K.mul K.zero (K.mul K.one (K.neg K.one))) = K.zero; lib_ring)

theorem V_L3 (n : Nat) : V (L3 K) (four K, K.zero) (K.one, K.zero) n = (V K (four K) K.one n, K.zero) :=
  (LibLucasMore.V_embG K K.zero (three K) (four K) K.one n).1

/-- **(s_k, 0) = ω^{2^k} + ω̄^{2^k}.** -/
theorem ll_binet (k : Nat) : (L3 K).add (pw (L3 K) (om K) (2 ^ k)) (pw (L3 K) (omb K) (2 ^ k)) = (ll K (four K) k, K.zero) := by
  rw [binetV (L3 K) (four K, K.zero) (K.one, K.zero) (om K) (omb K) (om_add K) (om_mul K), V_L3, ll_V]

/-- **s_n = 0 ⇒ ω^{2^{n+1}} = −1.** -/
theorem ll_root (n : Nat) (h0 : ll K (four K) n = K.zero) : pw (L3 K) (om K) (2 ^ (n + 1)) = (L3 K).neg (L3 K).one := by
  have hv : V (L3 K) (four K, K.zero) (K.one, K.zero) (2 ^ n) = (L3 K).zero := by rw [V_L3, ← ll_V, h0]; rfl
  have e := LibLucasComp.V_root (L3 K) (four K, K.zero) (K.one, K.zero) (om K) (omb K) (om_add K) (om_mul K) (2 ^ n) hv
  rw [Nat.pow_succ, Nat.mul_two, e]
  show (L3 K).neg (pw (L3 K) (L3 K).one (2 ^ n)) = _
  rw [LibFermat.pw_one]

/-- **s_n = 0 ⇒ ω^{2^{n+2}} = 1.** -/
theorem ll_one (n : Nat) (h0 : ll K (four K) n = K.zero) : pw (L3 K) (om K) (2 ^ (n + 2)) = (L3 K).one := by
  have e := ll_root K n h0
  rw [show 2 ^ (n + 2) = 2 ^ (n + 1) + 2 ^ (n + 1) from by rw [Nat.pow_succ 2 (n + 1), Nat.mul_two], pw_add', e]
  generalize L3 K = M; lib_ring

/-- **s_n = 0 ⇒ s_{n+1} = −2, s_{n+k+2} = 2.** -/
theorem ll_after1 (P : R) (n : Nat) (h0 : ll K P n = K.zero) : ll K P (n + 1) = K.neg (two K) := by
  show sub K (K.mul (ll K P n) (ll K P n)) (two K) = _
  rw [h0]; generalize two K = t; lib_ring

theorem ll_after (P : R) (n : Nat) (h0 : ll K P n = K.zero) : ∀ k, ll K P (n + k + 2) = two K
  | 0 => by
    show sub K (K.mul (ll K P (n + 1)) (ll K P (n + 1))) (two K) = two K
    rw [ll_after1 K P n h0]; show sub K (K.mul (K.neg (K.add K.one K.one)) (K.neg (K.add K.one K.one))) (K.add K.one K.one) = K.add K.one K.one; lib_ring
  | k + 1 => by
    show sub K (K.mul (ll K P (n + k + 2)) (ll K P (n + k + 2))) (two K) = two K
    rw [ll_after P n h0 k]; show sub K (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one) = K.add K.one K.one; lib_ring

end LibLucasLehmer

#print axioms LibLucasLehmer.ll_V
#print axioms LibLucasLehmer.ll_binet
#print axioms LibLucasLehmer.ll_root
#print axioms LibLucasLehmer.ll_one
#print axioms LibLucasLehmer.ll_after

#print axioms LibLucasLehmer.om_add
#print axioms LibLucasLehmer.om_mul
#print axioms LibLucasLehmer.V_L3
#print axioms LibLucasLehmer.ll_after1

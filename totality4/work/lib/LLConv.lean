/-
  lib/LLConv.lean — T46 shared library, cycle 694 (G556–G558): ring part of the converse of Lucas–Lehmer.

  Q = gR K 0 D (R[√D]), characteristic p = 2h + 1 (Prime1 (2h), castN p = 0):
    castN_Q, pw_embQ, pw_rt_odd   powers of castN·(a,0)·√D
    frob_gen    (a + b√D)ᵖ = (aᵖ, bᵖ D^h)
  R[√3] (LibLucasLehmer.L3), ω = 2 + √3:
    sig_sq      (1 + √3)² = 2ω
    om_half     3^h = −1, t² = 2, t^{2h} = 1 ⇒ ω^{h+1} = −1
    ll_zero_of  ω^{2^{n+1}} = −1 ⇒ s_n = 0
  Lean 4 core only, no axioms.
-/
import lib.LLBound

namespace LibLLConv
open DetChain LibRing LibQuad LibQuadGen LibLucasDbl LibLucasEuler LibLucasLehmer

variable {R : Type} (K : CRing R) (D : R)

abbrev Q : CRing (R × R) := gR K K.zero D

theorem castN_Q : ∀ n, castN (Q K D) n = (castN K n, K.zero)
  | 0 => rfl
  | n + 1 => by
    show (Q K D).add (Q K D).one (castN (Q K D) n) = _
    rw [castN_Q n]
    exact pext rfl (by show K.add K.zero K.zero = K.zero; lib_ring)

theorem pw_embQ (a : R) : ∀ n, pw (Q K D) (a, K.zero) n = (pw K a n, K.zero)
  | 0 => rfl
  | n + 1 => by
    show (Q K D).mul (pw (Q K D) (a, K.zero) n) (a, K.zero) = _
    rw [pw_embQ a n]
    refine pext ?_ ?_
    · show K.add (K.mul (pw K a n) a) (K.mul D (K.mul K.zero K.zero)) = K.mul (pw K a n) a
      generalize pw K a n = x; lib_ring
    · show K.add (K.add (K.mul (pw K a n) K.zero) (K.mul K.zero a)) (K.mul K.zero (K.mul K.zero K.zero)) = K.zero
      generalize pw K a n = x; lib_ring

theorem pw_rt_even : ∀ h, pw (Q K D) (K.zero, K.one) (2 * h) = (pw K D h, K.zero)
  | 0 => rfl
  | h + 1 => by
    show (Q K D).mul ((Q K D).mul (pw (Q K D) (K.zero, K.one) (2 * h)) (K.zero, K.one)) (K.zero, K.one) = (K.mul (pw K D h) D, K.zero)
    rw [pw_rt_even h]
    refine pext ?_ ?_
    · show K.add (K.mul (K.add (K.mul (pw K D h) K.zero) (K.mul D (K.mul K.zero K.one))) K.zero)
        (K.mul D (K.mul (K.add (K.add (K.mul (pw K D h) K.one) (K.mul K.zero K.zero)) (K.mul K.zero (K.mul K.zero K.one))) K.one))
        = K.mul (pw K D h) D
      generalize pw K D h = x; lib_ring
    · show K.add (K.add (K.mul (K.add (K.mul (pw K D h) K.zero) (K.mul D (K.mul K.zero K.one))) K.one)
        (K.mul (K.add (K.add (K.mul (pw K D h) K.one) (K.mul K.zero K.zero)) (K.mul K.zero (K.mul K.zero K.one))) K.zero))
        (K.mul K.zero (K.mul (K.add (K.add (K.mul (pw K D h) K.one) (K.mul K.zero K.zero)) (K.mul K.zero (K.mul K.zero K.one))) K.one)) = K.zero
      generalize pw K D h = x; lib_ring

theorem pw_rt_odd (h : Nat) : pw (Q K D) (K.zero, K.one) (2 * h + 1) = (K.zero, pw K D h) := by
  show (Q K D).mul (pw (Q K D) (K.zero, K.one) (2 * h)) (K.zero, K.one) = _
  rw [pw_rt_even]
  refine pext ?_ ?_
  · show K.add (K.mul (pw K D h) K.zero) (K.mul D (K.mul K.zero K.one)) = K.zero
    generalize pw K D h = x; lib_ring
  · show K.add (K.add (K.mul (pw K D h) K.one) (K.mul K.zero K.zero)) (K.mul K.zero (K.mul K.zero K.one)) = pw K D h
    generalize pw K D h = x; lib_ring

variable (h : Nat) (hp : LibZp.Prime1 (2 * h)) (hc : castN K (2 * h + 1) = K.zero)

include hp hc in
/-- **(a + b√D)ᵖ = (aᵖ, bᵖD^h).** -/
theorem frob_gen (a b : R) : pw (Q K D) (a, b) (2 * h + 1) = (pw K a (2 * h + 1), K.mul (pw K b (2 * h + 1)) (pw K D h)) := by
  have hcQ : castN (Q K D) (2 * h + 1) = (Q K D).zero := by rw [castN_Q, hc]; rfl
  have e : ((a, b) : R × R) = (Q K D).add (a, K.zero) ((Q K D).mul (b, K.zero) (K.zero, K.one)) := pext
    (by show a = K.add a (K.add (K.mul b K.zero) (K.mul D (K.mul K.zero K.one))); lib_ring)
    (by show b = K.add K.zero (K.add (K.add (K.mul b K.one) (K.mul K.zero K.zero)) (K.mul K.zero (K.mul K.zero K.one))); lib_ring)
  rw [e, LibFrob.frob_add (Q K D) (2 * h) hp hcQ, mul_pw', pw_embQ, pw_embQ, pw_rt_odd]
  refine pext ?_ ?_
  · show K.add (pw K a (2 * h + 1)) (K.add (K.mul (pw K b (2 * h + 1)) K.zero) (K.mul D (K.mul K.zero (pw K D h)))) = pw K a (2 * h + 1)
    generalize pw K a (2 * h + 1) = x; generalize pw K b (2 * h + 1) = y; generalize pw K D h = z; lib_ring
  · show K.add K.zero (K.add (K.add (K.mul (pw K b (2 * h + 1)) (pw K D h)) (K.mul K.zero K.zero)) (K.mul K.zero (K.mul K.zero (pw K D h))))
      = K.mul (pw K b (2 * h + 1)) (pw K D h)
    generalize pw K b (2 * h + 1) = y; generalize pw K D h = z; lib_ring

theorem sig_sq : (L3 K).mul (K.one, K.one) (K.one, K.one) = (L3 K).mul (two K, K.zero) (om K) := pext
  (by show K.add (K.mul K.one K.one) (K.mul (three K) (K.mul K.one K.one))
        = K.add (K.mul (two K) (two K)) (K.mul (three K) (K.mul K.zero K.one))
      show K.add (K.mul K.one K.one) (K.mul (K.add (K.add K.one K.one) K.one) (K.mul K.one K.one))
        = K.add (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.add (K.add K.one K.one) K.one) (K.mul K.zero K.one))
      lib_ring)
  (by show K.add (K.add (K.mul K.one K.one) (K.mul K.one K.one)) (K.mul K.zero (K.mul K.one K.one))
        = K.add (K.add (K.mul (two K) K.one) (K.mul K.zero (two K))) (K.mul K.zero (K.mul K.zero K.one))
      show _ = K.add (K.add (K.mul (K.add K.one K.one) K.one) (K.mul K.zero (K.add K.one K.one))) (K.mul K.zero (K.mul K.zero K.one))
      lib_ring)

include hp hc in
/-- **ω^{h+1} = −1** (3^h = −1, 2^h = 1, 2 invertible). -/
theorem om_half (h3 : pw K (three K) h = K.neg K.one) (h2h : pw K (two K) h = K.one) (s : R) (hs : K.mul (two K) s = K.one) :
    pw (L3 K) (om K) (h + 1) = (L3 K).neg (L3 K).one := by
  -- σ^{q+1} in two ways
  have hq : pw (L3 K) (K.one, K.one) (2 * h + 1) = (K.one, K.neg K.one) := by
    rw [frob_gen K (three K) h hp hc K.one K.one, LibFermat.pw_one, h3]
    exact pext rfl (by show K.mul K.one (K.neg K.one) = K.neg K.one; lib_ring)
  have e1 : pw (L3 K) (K.one, K.one) (2 * h + 1 + 1) = (K.neg (two K), K.zero) := by
    show (L3 K).mul (pw (L3 K) (K.one, K.one) (2 * h + 1)) (K.one, K.one) = _
    rw [hq]
    refine pext ?_ ?_
    · show K.add (K.mul K.one K.one) (K.mul (three K) (K.mul (K.neg K.one) K.one)) = K.neg (K.add K.one K.one)
      show K.add (K.mul K.one K.one) (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.neg K.one) K.one)) = _; lib_ring
    · show K.add (K.add (K.mul K.one K.one) (K.mul (K.neg K.one) K.one)) (K.mul K.zero (K.mul (K.neg K.one) K.one)) = K.zero; lib_ring
  have e2 : pw (L3 K) (K.one, K.one) (2 * (h + 1)) = (L3 K).mul (two K, K.zero) (pw (L3 K) (om K) (h + 1)) := by
    rw [LibLucasFrob.pw_mul', show pw (L3 K) (K.one, K.one) 2 = (L3 K).mul (K.one, K.one) (K.one, K.one) by
      show (L3 K).mul ((L3 K).mul (L3 K).one (K.one, K.one)) (K.one, K.one) = _; generalize ((K.one, K.one) : R × R) = σ; generalize L3 K = M; lib_ring,
      sig_sq, mul_pw', pw_embQ K (three K) (two K) (h + 1)]
    show (L3 K).mul (K.mul (pw K (two K) h) (two K), K.zero) _ = _
    rw [h2h]
    show (L3 K).mul (K.mul K.one (two K), K.zero) _ = _
    rw [show K.mul K.one (two K) = two K by generalize two K = x; lib_ring]
  have e3 : (L3 K).mul (two K, K.zero) (pw (L3 K) (om K) (h + 1)) = (K.neg (two K), K.zero) := by
    rw [← e2]; exact e1
  have hs' : (L3 K).mul (s, K.zero) (two K, K.zero) = (L3 K).one := pext
    (by show K.add (K.mul s (two K)) (K.mul (three K) (K.mul K.zero K.zero)) = K.one
        rw [← hs]; generalize two K = x; generalize three K = y; lib_ring)
    (by show K.add (K.add (K.mul s K.zero) (K.mul K.zero (two K))) (K.mul K.zero (K.mul K.zero K.zero)) = K.zero; lib_ring)
  have e4 : (L3 K).mul (s, K.zero) (K.neg (two K), K.zero) = (L3 K).neg (L3 K).one := pext
    (by show K.add (K.mul s (K.neg (two K))) (K.mul (three K) (K.mul K.zero K.zero)) = K.neg K.one
        rw [← hs]; generalize two K = x; generalize three K = y; lib_ring)
    (by show K.add (K.add (K.mul s K.zero) (K.mul K.zero (K.neg (two K)))) (K.mul K.zero (K.mul K.zero K.zero)) = K.neg K.zero; lib_ring)
  rw [← e4, ← e3]
  generalize pw (L3 K) (om K) (h + 1) = W
  have : (L3 K).mul (s, K.zero) ((L3 K).mul (two K, K.zero) W) = (L3 K).mul ((L3 K).mul (s, K.zero) (two K, K.zero)) W := by
    generalize ((s, K.zero) : R × R) = a; generalize ((two K, K.zero) : R × R) = b; generalize L3 K = M; lib_ring
  rw [this, hs']; generalize L3 K = M; lib_ring

/-- **ω^{2^{n+1}} = −1 ⇒ s_n = 0.** -/
theorem ll_zero_of (n : Nat) (h : pw (L3 K) (om K) (2 ^ (n + 1)) = (L3 K).neg (L3 K).one) : ll K (four K) n = K.zero := by
  have hb := ll_binet K n
  have hxx : (L3 K).mul (pw (L3 K) (om K) (2 ^ n)) (pw (L3 K) (om K) (2 ^ n)) = (L3 K).neg (L3 K).one := by
    rw [← pw_add', ← Nat.mul_two, ← Nat.pow_succ]; exact h
  have hxy : (L3 K).mul (pw (L3 K) (om K) (2 ^ n)) (pw (L3 K) (omb K) (2 ^ n)) = (L3 K).one := by
    rw [← mul_pw', om_mul]; exact LibFermat.pw_one _ _
  have hz : (L3 K).add (pw (L3 K) (om K) (2 ^ n)) (pw (L3 K) (omb K) (2 ^ n)) = (L3 K).zero := by
    generalize pw (L3 K) (om K) (2 ^ n) = x at hxx hxy ⊢
    generalize pw (L3 K) (omb K) (2 ^ n) = y at hxy ⊢
    generalize L3 K = M at hxx hxy ⊢
    calc M.add x y = M.add x (M.mul y (M.neg (M.mul x x))) := by rw [hxx]; lib_ring
      _ = M.add x (M.neg (M.mul x (M.mul x y))) := by lib_ring
      _ = M.zero := by rw [hxy]; lib_ring
  rw [hz] at hb
  exact (congrArg Prod.fst hb).symm

end LibLLConv

#print axioms LibLLConv.frob_gen
#print axioms LibLLConv.om_half
#print axioms LibLLConv.ll_zero_of

#print axioms LibLLConv.castN_Q
#print axioms LibLLConv.pw_embQ
#print axioms LibLLConv.pw_rt_even
#print axioms LibLLConv.pw_rt_odd
#print axioms LibLLConv.sig_sq

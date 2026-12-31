/-
  lib/LucasRank.lean — T46 shared library, cycle 669 (G496–G500): rank of apparition of Lucas sequences in characteristic p.

  p = 2h + 1 prime, p·1 = 0, Pᵖ = P, D = P² − 4Q, α = P + √D:
    alpha_succ_p   D^h = −1 ⇒ α^{p+1} = (4Q, 0);  U_rank_plus: U_{p+1}(2P, 4Q) = 0, V_{p+1}(2P, 4Q) = 2·4Q
    alpha_pred_p   D^h = 1, 4Q·r = 1 ⇒ α^{p−1} = 1;  U_rank_minus: U_{p−1}(2P, 4Q) = 0, V_{p−1}(2P, 4Q) = 2
    transfer       2s = 1, U_{n+1}(2P, 4Q) = 0 ⇒ U_{n+1}(P, Q) = 0
    U_plus, U_minus   hence for (P, Q): U_{p+1} = 0 (D^h = −1), U_{p−1} = 0 (D^h = 1)
    U_disc0        D = 0, h ≥ 1 ⇒ U_p(2P, 4Q) = 0
  Lean 4 core only, no axioms.
-/
import lib.LucasEuler

namespace LibLucasRank
open DetChain LibRing LibLucasSeq LibLucasDbl LibQuad LibQuadGen LibLucasEuler

variable {R : Type} (K : CRing R) (P Q : R)

/-- **Transfer:** 2s = 1 ⇒ from U_{n+1}(2P, 4Q) = 0 get U_{n+1}(P, Q) = 0. -/
theorem transfer (s : R) (hs : K.mul (two K) s = K.one) (n : Nat) (h0 : U K (K.mul (two K) P) (K.mul (four K) Q) (n + 1) = K.zero) :
    U K P Q (n + 1) = K.zero := by
  have hf : K.mul (four K) Q = K.mul (K.mul (two K) (two K)) Q := by
    show K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) Q = K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) Q; lib_ring
  rw [hf, U_scale] at h0
  have hp1 : K.mul (pw K s n) (pw K (two K) n) = K.one := by rw [← mul_pw', show K.mul s (two K) = K.one from (by rw [← hs]; generalize two K = t; lib_ring), LibFermat.pw_one]
  have e : U K P Q (n + 1) = K.mul (pw K s n) (K.mul (pw K (two K) n) (U K P Q (n + 1))) := by
    have : K.mul (pw K s n) (K.mul (pw K (two K) n) (U K P Q (n + 1))) = K.mul (K.mul (pw K s n) (pw K (two K) n)) (U K P Q (n + 1)) := by
      generalize pw K s n = a; generalize pw K (two K) n = b; generalize U K P Q (n + 1) = u; lib_ring
    rw [this, hp1]; generalize U K P Q (n + 1) = u; lib_ring
  rw [e, h0]; generalize pw K s n = a; lib_ring

variable (h : Nat) (hp : LibZp.Prime1 (2 * h)) (hc : castN K (2 * h + 1) = K.zero) (hPp : pw K P (2 * h + 1) = P)

include hp hc hPp in
theorem alpha_succ_p (hm : pw K (D K P Q) h = K.neg K.one) :
    pw (L K P Q) (P, K.one) (2 * h + 1 + 1) = (K.mul (four K) Q, K.zero) := by
  show (L K P Q).mul (pw (L K P Q) (P, K.one) (2 * h + 1)) (P, K.one) = _
  rw [alpha_p K P Q h hp hc, hPp, hm]
  refine pext ?_ ?_
  · show K.add (K.mul P P) (K.mul (sub K (K.mul P P) (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) Q)) (K.mul (K.neg K.one) K.one))
      = K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) Q
    lib_ring
  · show K.add (K.add (K.mul P K.one) (K.mul (K.neg K.one) P)) (K.mul K.zero (K.mul (K.neg K.one) K.one)) = K.zero
    lib_ring

include hp hc hPp in
/-- **Rank of apparition (D^h = −1).** -/
theorem U_rank_plus (hm : pw K (D K P Q) h = K.neg K.one) :
    U K (K.mul (two K) P) (K.mul (four K) Q) (2 * h + 1 + 1) = K.zero ∧
    V K (K.mul (two K) P) (K.mul (four K) Q) (2 * h + 1 + 1) = K.mul (two K) (K.mul (four K) Q) := by
  refine ⟨?_, ?_⟩
  · rw [← alpha_U, alpha_succ_p K P Q h hp hc hPp hm]
  · rw [← alpha_V, alpha_succ_p K P Q h hp hc hPp hm]

include hp hc hPp in
theorem alpha_pred_p (hm : pw K (D K P Q) h = K.one) (r : R) (hr : K.mul (K.mul (four K) Q) r = K.one) :
    pw (L K P Q) (P, K.one) (2 * h) = (L K P Q).one := by
  have e1 : (L K P Q).mul (pw (L K P Q) (P, K.one) (2 * h)) (P, K.one) = (P, K.one) := by
    show pw (L K P Q) (P, K.one) (2 * h + 1) = _
    rw [alpha_p K P Q h hp hc, hPp, hm]
  have e2 : (L K P Q).mul (P, K.one) (K.mul r P, K.neg r) = (L K P Q).one := by
    refine pext ?_ ?_
    · show K.add (K.mul P (K.mul r P)) (K.mul (sub K (K.mul P P) (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) Q)) (K.mul K.one (K.neg r))) = K.one
      refine Eq.trans ?_ hr; show _ = K.mul (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) Q) r; lib_ring
    · show K.add (K.add (K.mul P (K.neg r)) (K.mul K.one (K.mul r P))) (K.mul K.zero (K.mul K.one (K.neg r))) = K.zero
      lib_ring
  generalize pw (L K P Q) (P, K.one) (2 * h) = b at e1 ⊢
  generalize ((P, K.one) : R × R) = a at e1 e2
  generalize ((K.mul r P, K.neg r) : R × R) = a' at e2
  generalize L K P Q = M at e1 e2 ⊢
  calc b = M.mul b (M.mul a a') := by rw [e2]; lib_ring
    _ = M.mul (M.mul b a) a' := by lib_ring
    _ = M.mul a a' := by rw [e1]
    _ = M.one := e2

include hp hc hPp in
/-- **Rank of apparition (D^h = 1).** -/
theorem U_rank_minus (hm : pw K (D K P Q) h = K.one) (r : R) (hr : K.mul (K.mul (four K) Q) r = K.one) :
    U K (K.mul (two K) P) (K.mul (four K) Q) (2 * h) = K.zero ∧ V K (K.mul (two K) P) (K.mul (four K) Q) (2 * h) = two K := by
  refine ⟨?_, ?_⟩
  · rw [← alpha_U, alpha_pred_p K P Q h hp hc hPp hm r hr]; rfl
  · rw [← alpha_V, alpha_pred_p K P Q h hp hc hPp hm r hr]; show K.mul (two K) K.one = two K; generalize two K = t; lib_ring

include hp hc hPp in
theorem U_plus (hm : pw K (D K P Q) h = K.neg K.one) (s : R) (hs : K.mul (two K) s = K.one) : U K P Q (2 * h + 1 + 1) = K.zero :=
  transfer K P Q s hs (2 * h + 1) (U_rank_plus K P Q h hp hc hPp hm).1

include hp hc hPp in
theorem U_minus (hm : pw K (D K P Q) h = K.one) (r : R) (hr : K.mul (K.mul (four K) Q) r = K.one) (s : R) (hs : K.mul (two K) s = K.one) :
    U K P Q (2 * h) = K.zero := by
  have e := (U_rank_minus K P Q h hp hc hPp hm r hr).1
  cases h with
  | zero => rfl
  | succ h' => exact transfer K P Q s hs (2 * h' + 1) e

include hp hc in
theorem U_disc0 (hD : D K P Q = K.zero) (h' : Nat) (hh : h = h' + 1) : U K (K.mul (two K) P) (K.mul (four K) Q) (2 * h + 1) = K.zero := by
  rw [U_euler2 K P Q h hp hc, hD, hh]; show K.mul (pw K K.zero h') K.zero = K.zero; generalize pw K K.zero h' = x; lib_ring

end LibLucasRank

#print axioms LibLucasRank.transfer
#print axioms LibLucasRank.U_rank_plus
#print axioms LibLucasRank.U_rank_minus
#print axioms LibLucasRank.U_plus
#print axioms LibLucasRank.U_minus
#print axioms LibLucasRank.U_disc0

#print axioms LibLucasRank.alpha_succ_p
#print axioms LibLucasRank.alpha_pred_p

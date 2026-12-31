/-
  lib/LucasMore.lean — T46 shared library, cycle 665 (G476–G480): general Cassini for Lucas sequences, U product, sum, period for P = 0, Chebyshev composition.

    cassini_gen  recurrence X: X_{n+1}² − X_nX_{n+2} = Qⁿ(X₁² − X₀X₂);  cassiniV: … = −(P² − 4Q)Qⁿ
    U_mul        U_{n+k}V_n = U_{n+n+k} + QⁿU_k
    SU, sumU     (1 − P + Q)Σ_{i<n} U_i = 1 − U_{n+1} + (P − 1)U_n
    rec_P0, per4 P = 0 ⇒ X_{n+2} = −QX_n;  P = 0, Q = 1 ⇒ X_{n+4} = X_n
    V_embG       in any gR K s t, V (a,0) (b,0) n = (V a b n, 0)
    V_comp       Q = 1: V_{nm}(P) = V_m(V_n(P))   (Chebyshev composition)
  Lean 4 core only, no axioms.
-/
import lib.LucasFrob

namespace LibLucasMore
open DetChain LibRing LibLucasSeq LibLucasDbl LibQuad LibQuadGen

variable {R : Type} (K : CRing R) (P Q : R)

/-- **General Cassini.** -/
theorem cassini_gen (X : Nat → R) (hX : Rec K P Q X) : ∀ n,
    sub K (K.mul (X (n + 1)) (X (n + 1))) (K.mul (X n) (X (n + 2)))
      = K.mul (pw K Q n) (sub K (K.mul (X 1) (X 1)) (K.mul (X 0) (X 2)))
  | 0 => by show _ = K.mul K.one _; generalize sub K (K.mul (X 1) (X 1)) (K.mul (X 0) (X 2)) = d; lib_ring
  | n + 1 => by
    have ih := cassini_gen X hX n
    show sub K (K.mul (X (n + 2)) (X (n + 2))) (K.mul (X (n + 1)) (X (n + 1 + 2))) = K.mul (K.mul (pw K Q n) Q) _
    rw [hX (n + 1)]
    have e : sub K (K.mul (X (n + 2)) (X (n + 2))) (K.mul (X (n + 1)) (K.add (K.mul P (X (n + 2))) (K.neg (K.mul Q (X (n + 1))))))
        = K.mul Q (sub K (K.mul (X (n + 1)) (X (n + 1))) (K.mul (X n) (X (n + 2)))) := by
      rw [hX n]; generalize X (n + 1) = a; generalize X n = b; lib_ring
    rw [e, ih]; generalize pw K Q n = q; generalize sub K (K.mul (X 1) (X 1)) (K.mul (X 0) (X 2)) = d; lib_ring

theorem cassiniV (n : Nat) : sub K (K.mul (V K P Q (n + 1)) (V K P Q (n + 1))) (K.mul (V K P Q n) (V K P Q (n + 2)))
    = K.neg (K.mul (sub K (K.mul P P) (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) Q)) (pw K Q n)) := by
  rw [cassini_gen K P Q _ (rec_V K P Q) n]
  show K.mul (pw K Q n) (sub K (K.mul P P) (K.mul (K.add K.one K.one) (K.add (K.mul P P) (K.neg (K.mul Q (K.add K.one K.one)))))) = _
  generalize pw K Q n = q; lib_ring

/-- **U product formula:** U_{n+k}V_n = U_{n+n+k} + QⁿU_k. -/
theorem U_mul (n k : Nat) : K.mul (U K P Q (n + k)) (V K P Q n) = K.add (U K P Q (n + n + k)) (K.mul (pw K Q n) (U K P Q k)) := by
  have hL := rec_lin K P Q (V K P Q n) K.zero _ _ (rec_shift K P Q _ (rec_U K P Q) n) (rec_U K P Q)
  have hR := rec_lin K P Q K.one (pw K Q n) _ _ (rec_shift K P Q _ (rec_U K P Q) (n + n)) (rec_U K P Q)
  have c := cassini K P Q n
  have e := uniq K P Q _ _ hL hR
    (by show K.add (K.mul (V K P Q n) (U K P Q (n + 0))) (K.mul K.zero K.zero) = K.add (K.mul K.one (U K P Q (n + n + 0))) (K.mul (pw K Q n) K.zero)
        show K.add (K.mul (V K P Q n) (U K P Q n)) (K.mul K.zero K.zero) = K.add (K.mul K.one (U K P Q (n + n))) (K.mul (pw K Q n) K.zero)
        rw [LibLucasDbl.U_dbl2]; generalize U K P Q n = a; generalize V K P Q n = b; lib_ring)
    (by show K.add (K.mul (V K P Q n) (U K P Q (n + 1))) (K.mul K.zero K.one) = K.add (K.mul K.one (U K P Q (n + n + 1))) (K.mul (pw K Q n) K.one)
        rw [U_add, V_U, ← c, rec_U K P Q n]
        generalize U K P Q (n + 1) = a; generalize U K P Q n = b; lib_ring) k
  refine Eq.trans ?_ (e.trans ?_)
  · show _ = K.add (K.mul (V K P Q n) (U K P Q (n + k))) (K.mul K.zero (U K P Q k))
    generalize U K P Q (n + k) = a; generalize V K P Q n = b; generalize U K P Q k = c'; lib_ring
  · show K.add (K.mul K.one (U K P Q (n + n + k))) (K.mul (pw K Q n) (U K P Q k)) = _
    generalize U K P Q (n + n + k) = a; generalize U K P Q k = c'; generalize pw K Q n = q; lib_ring

def SU : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (SU n) (U K P Q n)

/-- **Sum formula.** -/
theorem sumU : ∀ n, K.mul (K.add (sub K K.one P) Q) (SU K P Q n) = K.add (sub K K.one (U K P Q (n + 1))) (K.mul (sub K P K.one) (U K P Q n))
  | 0 => by show K.mul _ K.zero = K.add (sub K K.one K.one) (K.mul (sub K P K.one) K.zero); lib_ring
  | n + 1 => by
    show K.mul (K.add (sub K K.one P) Q) (K.add (SU K P Q n) (U K P Q n)) = K.add (sub K K.one (U K P Q (n + 2))) (K.mul (sub K P K.one) (U K P Q (n + 1)))
    have ih := sumU n
    have e : K.mul (K.add (sub K K.one P) Q) (K.add (SU K P Q n) (U K P Q n))
        = K.add (K.mul (K.add (sub K K.one P) Q) (SU K P Q n)) (K.mul (K.add (sub K K.one P) Q) (U K P Q n)) := by
      generalize SU K P Q n = s; generalize U K P Q n = u; lib_ring
    rw [e, ih, rec_U K P Q n]
    generalize U K P Q (n + 1) = a; generalize U K P Q n = b; lib_ring

theorem rec_P0 (X : Nat → R) (hX : Rec K K.zero Q X) (n : Nat) : X (n + 2) = K.neg (K.mul Q (X n)) := by
  rw [hX n]; generalize X (n + 1) = a; generalize X n = b; lib_ring

/-- P = 0, Q = 1 ⇒ period 4 (general version of agent1's Cheb.fz4). -/
theorem per4 (X : Nat → R) (hX : Rec K K.zero K.one X) (n : Nat) : X (n + 4) = X n := by
  show X (n + 2 + 2) = X n
  rw [rec_P0 K K.one X hX (n + 2), rec_P0 K K.one X hX n]; generalize X n = b; lib_ring

theorem V_embG (s t a b : R) : ∀ n, V (gR K s t) (a, K.zero) (b, K.zero) n = (V K a b n, K.zero) ∧
    V (gR K s t) (a, K.zero) (b, K.zero) (n + 1) = (V K a b (n + 1), K.zero)
  | 0 => ⟨pext rfl (by show K.add K.zero K.zero = K.zero; lib_ring), rfl⟩
  | n + 1 => by
    obtain ⟨h0, h1⟩ := V_embG s t a b n
    refine ⟨h1, ?_⟩
    show (gR K s t).add ((gR K s t).mul (a, K.zero) (V (gR K s t) (a, K.zero) (b, K.zero) (n + 1)))
      ((gR K s t).neg ((gR K s t).mul (b, K.zero) (V (gR K s t) (a, K.zero) (b, K.zero) n))) = _
    rw [h0, h1]
    refine pext ?_ ?_
    · show K.add (K.add (K.mul a (V K a b (n + 1))) (K.mul t (K.mul K.zero K.zero)))
        (K.neg (K.add (K.mul b (V K a b n)) (K.mul t (K.mul K.zero K.zero)))) = K.add (K.mul a (V K a b (n + 1))) (K.neg (K.mul b (V K a b n)))
      generalize V K a b (n + 1) = x; generalize V K a b n = y; lib_ring
    · show K.add (K.add (K.add (K.mul a K.zero) (K.mul K.zero (V K a b (n + 1)))) (K.mul s (K.mul K.zero K.zero)))
        (K.neg (K.add (K.add (K.mul b K.zero) (K.mul K.zero (V K a b n))) (K.mul s (K.mul K.zero K.zero)))) = K.zero
      generalize V K a b (n + 1) = x; generalize V K a b n = y; lib_ring

/-- **Chebyshev composition (Q = 1):** V_{nm}(P) = V_m(V_n(P)). -/
theorem V_comp (n m : Nat) : V K P K.one (n * m) = V K (V K P K.one n) K.one m := by
  let z : R × R := (K.zero, K.one)
  let w : R × R := (P, K.neg K.one)
  have hP : (G K P K.one).add z w = (P, K.zero) := pext (by show K.add K.zero P = P; lib_ring) (by show K.add K.one (K.neg K.one) = K.zero; lib_ring)
  have hQ : (G K P K.one).mul z w = (K.one, K.zero) := pext
    (by show K.add (K.mul K.zero P) (K.mul (K.neg K.one) (K.mul K.one (K.neg K.one))) = K.one; lib_ring)
    (by show K.add (K.add (K.mul K.zero (K.neg K.one)) (K.mul K.one P)) (K.mul P (K.mul K.one (K.neg K.one))) = K.zero; lib_ring)
  have B := fun j => binetV (G K P K.one) (P, K.zero) (K.one, K.zero) z w hP hQ j
  have hP' : (G K P K.one).add (pw (G K P K.one) z n) (pw (G K P K.one) w n) = (V K P K.one n, K.zero) := by
    rw [B, V_emb]
  have hQ' : (G K P K.one).mul (pw (G K P K.one) z n) (pw (G K P K.one) w n) = (K.one, K.zero) := by
    rw [← mul_pw', hQ, pw_emb]; exact pext (LibFermat.pw_one K n) rfl
  have e := binetV (G K P K.one) (V K P K.one n, K.zero) (K.one, K.zero) _ _ hP' hQ' m
  rw [← LibLucasFrob.pw_mul', ← LibLucasFrob.pw_mul', B, V_emb, (V_embG K P (K.neg K.one) _ _ m).1] at e
  exact congrArg Prod.fst e

end LibLucasMore

#print axioms LibLucasMore.cassiniV
#print axioms LibLucasMore.U_mul
#print axioms LibLucasMore.sumU
#print axioms LibLucasMore.per4
#print axioms LibLucasMore.V_comp

#print axioms LibLucasMore.cassini_gen
#print axioms LibLucasMore.rec_P0
#print axioms LibLucasMore.V_embG

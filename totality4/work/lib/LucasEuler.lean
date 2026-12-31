/-
  lib/LucasEuler.lean — T46 shared library, cycle 668 (G491–G495): scaling of Lucas sequences and Euler's criterion (characteristic p).

    U_scale, V_scale   U_{n+1}(cP, c²Q) = cⁿU_{n+1}(P, Q),  V_n(cP, c²Q) = cⁿV_n(P, Q)
    alpha_U, alpha_V   in R[√D] (D = P² − 4Q, gR K 0 D), (P + √D)ⁿ = (a_n, b_n): b_n = U_n(2P, 4Q), 2a_n = V_n(2P, 4Q)
    U_euler            p = 2h + 1 prime, p·1 = 0 ⇒ U_p(2P, 4Q) = D^h,  2^{2h}U_p(P, Q) = D^h
    U_succ_p, V_succ_p Pᵖ = P ⇒ U_{p+1}(2P, 4Q) = P(1 + D^h),  V_{p+1}(2P, 4Q) = 2(P² + D·D^h)
  Lean 4 core only, no axioms.
-/
import lib.LucasComp

namespace LibLucasEuler
open DetChain LibRing LibLucasSeq LibLucasDbl LibQuad LibQuadGen

variable {R : Type} (K : CRing R) (P Q : R)

/-- **Scaling (U).** -/
theorem U_scale (c : R) (n : Nat) : U K (K.mul c P) (K.mul (K.mul c c) Q) (n + 1) = K.mul (pw K c n) (U K P Q (n + 1)) := by
  have hY : Rec K (K.mul c P) (K.mul (K.mul c c) Q) (fun n => K.mul (pw K c n) (U K P Q (n + 1))) := by
    intro n
    show K.mul (K.mul (K.mul (pw K c n) c) c) (U K P Q (n + 1 + 2)) = K.add (K.mul (K.mul c P) (K.mul (K.mul (pw K c n) c) (U K P Q (n + 2))))
      (K.neg (K.mul (K.mul (K.mul c c) Q) (K.mul (pw K c n) (U K P Q (n + 1)))))
    rw [rec_U K P Q (n + 1)]; generalize pw K c n = a; generalize U K P Q (n + 2) = u; generalize U K P Q (n + 1) = v; lib_ring
  exact uniq K _ _ (fun n => U K (K.mul c P) (K.mul (K.mul c c) Q) (n + 1)) _ (fun n => rec_U K _ _ (n + 1)) hY
    (by show K.one = K.mul K.one K.one; lib_ring)
    (by show K.add (K.mul (K.mul c P) K.one) (K.neg (K.mul (K.mul (K.mul c c) Q) K.zero))
          = K.mul (K.mul K.one c) (K.add (K.mul P K.one) (K.neg (K.mul Q K.zero))); lib_ring) n

/-- **Scaling (V).** -/
theorem V_scale (c : R) (n : Nat) : V K (K.mul c P) (K.mul (K.mul c c) Q) n = K.mul (pw K c n) (V K P Q n) := by
  have hY : Rec K (K.mul c P) (K.mul (K.mul c c) Q) (fun n => K.mul (pw K c n) (V K P Q n)) := by
    intro n
    show K.mul (K.mul (K.mul (pw K c n) c) c) (V K P Q (n + 2)) = K.add (K.mul (K.mul c P) (K.mul (K.mul (pw K c n) c) (V K P Q (n + 1))))
      (K.neg (K.mul (K.mul (K.mul c c) Q) (K.mul (pw K c n) (V K P Q n))))
    rw [rec_V K P Q n]; generalize pw K c n = a; generalize V K P Q (n + 1) = u; generalize V K P Q n = v; lib_ring
  exact uniq K _ _ _ _ (rec_V K _ _) hY (by show K.add K.one K.one = K.mul K.one (K.add K.one K.one); lib_ring)
    (by show K.mul c P = K.mul (K.mul K.one c) P; lib_ring) n

abbrev two : R := K.add K.one K.one
abbrev four : R := K.add (two K) (two K)
abbrev D : R := sub K (K.mul P P) (K.mul (four K) Q)
abbrev L : CRing (R × R) := gR K K.zero (D K P Q)

theorem al_sq : (L K P Q).mul (P, K.one) (P, K.one)
    = (L K P Q).add ((L K P Q).mul (K.mul (two K) P, K.zero) (P, K.one)) ((L K P Q).neg (K.mul (four K) Q, K.zero)) := by
  refine pext ?_ ?_
  · show K.add (K.mul P P) (K.mul (D K P Q) (K.mul K.one K.one))
      = K.add (K.add (K.mul (K.mul (two K) P) P) (K.mul (D K P Q) (K.mul K.zero K.one))) (K.neg (K.mul (four K) Q))
    show K.add (K.mul P P) (K.mul (sub K (K.mul P P) (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) Q)) (K.mul K.one K.one))
      = K.add (K.add (K.mul (K.mul (K.add K.one K.one) P) P) (K.mul (sub K (K.mul P P) (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) Q)) (K.mul K.zero K.one)))
          (K.neg (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) Q))
    lib_ring
  · show K.add (K.add (K.mul P K.one) (K.mul K.one P)) (K.mul K.zero (K.mul K.one K.one))
      = K.add (K.add (K.add (K.mul (K.mul (K.add K.one K.one) P) K.one) (K.mul K.zero P)) (K.mul K.zero (K.mul K.zero K.one))) (K.neg K.zero)
    lib_ring

/-- Recurrence for (P + √D)ⁿ (elementwise step). -/
theorem al_rec (n : Nat) : pw (L K P Q) (P, K.one) (n + 2)
    = (L K P Q).add ((L K P Q).mul (K.mul (two K) P, K.zero) (pw (L K P Q) (P, K.one) (n + 1)))
        ((L K P Q).neg ((L K P Q).mul (K.mul (four K) Q, K.zero) (pw (L K P Q) (P, K.one) n))) := by
  show (L K P Q).mul ((L K P Q).mul (pw (L K P Q) (P, K.one) n) (P, K.one)) (P, K.one) = _
  have e : (L K P Q).mul ((L K P Q).mul (pw (L K P Q) (P, K.one) n) (P, K.one)) (P, K.one)
      = (L K P Q).mul (pw (L K P Q) (P, K.one) n) ((L K P Q).mul (P, K.one) (P, K.one)) := by
    generalize pw (L K P Q) (P, K.one) n = y; generalize (L K P Q) = M; lib_ring
  rw [e, al_sq]
  show _ = (L K P Q).add ((L K P Q).mul (K.mul (two K) P, K.zero) ((L K P Q).mul (pw (L K P Q) (P, K.one) n) (P, K.one))) _
  generalize pw (L K P Q) (P, K.one) n = y; generalize ((K.mul (two K) P, K.zero) : R × R) = a
  generalize ((K.mul (four K) Q, K.zero) : R × R) = b; generalize ((P, K.one) : R × R) = c; generalize (L K P Q) = M; lib_ring

theorem rec_snd : Rec K (K.mul (two K) P) (K.mul (four K) Q) (fun n => (pw (L K P Q) (P, K.one) n).2) := by
  intro n
  show (pw (L K P Q) (P, K.one) (n + 2)).2 = _
  rw [al_rec]
  show K.add (K.add (K.add (K.mul (K.mul (two K) P) (pw (L K P Q) (P, K.one) (n + 1)).2) (K.mul K.zero (pw (L K P Q) (P, K.one) (n + 1)).1))
      (K.mul K.zero (K.mul K.zero (pw (L K P Q) (P, K.one) (n + 1)).2)))
    (K.neg (K.add (K.add (K.mul (K.mul (four K) Q) (pw (L K P Q) (P, K.one) n).2) (K.mul K.zero (pw (L K P Q) (P, K.one) n).1))
      (K.mul K.zero (K.mul K.zero (pw (L K P Q) (P, K.one) n).2)))) = _
  dsimp only
  generalize (pw (L K P Q) (P, K.one) (n + 1)) = y; generalize (pw (L K P Q) (P, K.one) n) = z; lib_ring

theorem rec_fst2 : Rec K (K.mul (two K) P) (K.mul (four K) Q) (fun n => K.mul (two K) (pw (L K P Q) (P, K.one) n).1) := by
  intro n
  show K.mul (two K) (pw (L K P Q) (P, K.one) (n + 2)).1 = _
  rw [al_rec]
  show K.mul (two K) (K.add (K.add (K.mul (K.mul (two K) P) (pw (L K P Q) (P, K.one) (n + 1)).1) (K.mul (D K P Q) (K.mul K.zero (pw (L K P Q) (P, K.one) (n + 1)).2)))
    (K.neg (K.add (K.mul (K.mul (four K) Q) (pw (L K P Q) (P, K.one) n).1) (K.mul (D K P Q) (K.mul K.zero (pw (L K P Q) (P, K.one) n).2))))) = _
  dsimp only
  generalize (pw (L K P Q) (P, K.one) (n + 1)) = y; generalize (pw (L K P Q) (P, K.one) n) = z; generalize D K P Q = d; lib_ring

/-- Second component of (P + √D)ⁿ = U_n(2P, 4Q). -/
theorem alpha_U (n : Nat) : (pw (L K P Q) (P, K.one) n).2 = U K (K.mul (two K) P) (K.mul (four K) Q) n :=
  uniq K _ _ _ _ (rec_snd K P Q) (rec_U K _ _) rfl
    (by show K.add (K.add (K.mul K.one K.one) (K.mul K.zero P)) (K.mul K.zero (K.mul K.zero K.one)) = K.one; lib_ring) n

/-- 2 × first component = V_n(2P, 4Q). -/
theorem alpha_V (n : Nat) : K.mul (two K) (pw (L K P Q) (P, K.one) n).1 = V K (K.mul (two K) P) (K.mul (four K) Q) n :=
  uniq K _ _ _ _ (rec_fst2 K P Q) (rec_V K _ _) (by show K.mul (two K) K.one = two K; lib_ring)
    (by show K.mul (two K) (K.add (K.mul K.one P) (K.mul (D K P Q) (K.mul K.zero K.one))) = K.mul (two K) P; generalize D K P Q = d; lib_ring) n

theorem castN_embL : ∀ n, castN (L K P Q) n = (castN K n, K.zero)
  | 0 => rfl
  | n + 1 => by
    show (L K P Q).add (L K P Q).one (castN (L K P Q) n) = _
    rw [castN_embL n]
    exact pext rfl (by show K.add K.zero K.zero = K.zero; lib_ring)

theorem pw_embL (a : R) : ∀ n, pw (L K P Q) (a, K.zero) n = (pw K a n, K.zero)
  | 0 => rfl
  | n + 1 => by
    show (L K P Q).mul (pw (L K P Q) (a, K.zero) n) (a, K.zero) = _
    rw [pw_embL a n]
    refine pext ?_ ?_
    · show K.add (K.mul (pw K a n) a) (K.mul (D K P Q) (K.mul K.zero K.zero)) = K.mul (pw K a n) a
      generalize pw K a n = x; generalize D K P Q = d; lib_ring
    · show K.add (K.add (K.mul (pw K a n) K.zero) (K.mul K.zero a)) (K.mul K.zero (K.mul K.zero K.zero)) = K.zero
      generalize pw K a n = x; lib_ring

theorem pw_x_even : ∀ h, pw (L K P Q) (K.zero, K.one) (2 * h) = (pw K (D K P Q) h, K.zero)
  | 0 => rfl
  | h + 1 => by
    show (L K P Q).mul ((L K P Q).mul (pw (L K P Q) (K.zero, K.one) (2 * h)) (K.zero, K.one)) (K.zero, K.one) = (K.mul (pw K (D K P Q) h) (D K P Q), K.zero)
    rw [pw_x_even h]
    refine pext ?_ ?_
    · show K.add (K.mul (K.add (K.mul (pw K (D K P Q) h) K.zero) (K.mul (D K P Q) (K.mul K.zero K.one))) K.zero)
        (K.mul (D K P Q) (K.mul (K.add (K.add (K.mul (pw K (D K P Q) h) K.one) (K.mul K.zero K.zero)) (K.mul K.zero (K.mul K.zero K.one))) K.one))
        = K.mul (pw K (D K P Q) h) (D K P Q)
      generalize pw K (D K P Q) h = x; generalize D K P Q = d; lib_ring
    · show K.add (K.add (K.mul (K.add (K.mul (pw K (D K P Q) h) K.zero) (K.mul (D K P Q) (K.mul K.zero K.one))) K.one)
        (K.mul (K.add (K.add (K.mul (pw K (D K P Q) h) K.one) (K.mul K.zero K.zero)) (K.mul K.zero (K.mul K.zero K.one))) K.zero))
        (K.mul K.zero (K.mul (K.add (K.add (K.mul (pw K (D K P Q) h) K.one) (K.mul K.zero K.zero)) (K.mul K.zero (K.mul K.zero K.one))) K.one)) = K.zero
      generalize pw K (D K P Q) h = x; generalize D K P Q = d; lib_ring

theorem pw_x_odd (h : Nat) : pw (L K P Q) (K.zero, K.one) (2 * h + 1) = (K.zero, pw K (D K P Q) h) := by
  show (L K P Q).mul (pw (L K P Q) (K.zero, K.one) (2 * h)) (K.zero, K.one) = _
  rw [pw_x_even]
  refine pext ?_ ?_
  · show K.add (K.mul (pw K (D K P Q) h) K.zero) (K.mul (D K P Q) (K.mul K.zero K.one)) = K.zero
    generalize pw K (D K P Q) h = x; generalize D K P Q = d; lib_ring
  · show K.add (K.add (K.mul (pw K (D K P Q) h) K.one) (K.mul K.zero K.zero)) (K.mul K.zero (K.mul K.zero K.one)) = pw K (D K P Q) h
    generalize pw K (D K P Q) h = x; lib_ring

variable (h : Nat) (hp : LibZp.Prime1 (2 * h)) (hc : castN K (2 * h + 1) = K.zero)

include hp hc in
theorem alpha_p : pw (L K P Q) (P, K.one) (2 * h + 1) = (pw K P (2 * h + 1), pw K (D K P Q) h) := by
  have hcL : castN (L K P Q) (2 * h + 1) = (L K P Q).zero := by rw [castN_embL, hc]; rfl
  have e : ((P, K.one) : R × R) = (L K P Q).add (P, K.zero) (K.zero, K.one) :=
    pext (by show P = K.add P K.zero; lib_ring) (by show K.one = K.add K.zero K.one; lib_ring)
  rw [e, LibFrob.frob_add (L K P Q) (2 * h) hp hcL, pw_embL, pw_x_odd]
  exact pext (by show K.add (pw K P (2 * h + 1)) K.zero = pw K P (2 * h + 1); generalize pw K P (2 * h + 1) = x; lib_ring)
    (by show K.add K.zero (pw K (D K P Q) h) = pw K (D K P Q) h; generalize pw K (D K P Q) h = x; lib_ring)

include hp hc in
/-- **Euler's criterion for Lucas sequences:** U_p(2P, 4Q) = D^h. -/
theorem U_euler2 : U K (K.mul (two K) P) (K.mul (four K) Q) (2 * h + 1) = pw K (D K P Q) h := by
  rw [← alpha_U, alpha_p K P Q h hp hc]

include hp hc in
/-- **2^{2h}U_p(P, Q) = D^h.** -/
theorem U_euler : K.mul (pw K (two K) (2 * h)) (U K P Q (2 * h + 1)) = pw K (D K P Q) h := by
  rw [← U_scale, ← U_euler2 K P Q h hp hc]
  have hf : K.mul (K.mul (two K) (two K)) Q = K.mul (four K) Q := by show K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) Q = K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) Q; lib_ring
  rw [hf]

include hp hc in
/-- **Pᵖ = P ⇒ U_{p+1}(2P, 4Q) = P(1 + D^h).** -/
theorem U_succ_p (hPp : pw K P (2 * h + 1) = P) :
    U K (K.mul (two K) P) (K.mul (four K) Q) (2 * h + 1 + 1) = K.mul P (K.add K.one (pw K (D K P Q) h)) := by
  rw [← alpha_U]
  show ((L K P Q).mul (pw (L K P Q) (P, K.one) (2 * h + 1)) (P, K.one)).2 = _
  rw [alpha_p K P Q h hp hc, hPp]
  show K.add (K.add (K.mul P K.one) (K.mul (pw K (D K P Q) h) P)) (K.mul K.zero (K.mul (pw K (D K P Q) h) K.one)) = _
  generalize pw K (D K P Q) h = x; lib_ring

include hp hc in
/-- **Pᵖ = P ⇒ V_{p+1}(2P, 4Q) = 2(P² + D·D^h).** -/
theorem V_succ_p (hPp : pw K P (2 * h + 1) = P) :
    V K (K.mul (two K) P) (K.mul (four K) Q) (2 * h + 1 + 1) = K.mul (two K) (K.add (K.mul P P) (K.mul (D K P Q) (pw K (D K P Q) h))) := by
  rw [← alpha_V]
  show K.mul (two K) ((L K P Q).mul (pw (L K P Q) (P, K.one) (2 * h + 1)) (P, K.one)).1 = _
  rw [alpha_p K P Q h hp hc, hPp]
  show K.mul (two K) (K.add (K.mul P P) (K.mul (D K P Q) (K.mul (pw K (D K P Q) h) K.one))) = _
  generalize pw K (D K P Q) h = x; generalize D K P Q = d; lib_ring

end LibLucasEuler

#print axioms LibLucasEuler.U_scale
#print axioms LibLucasEuler.V_scale
#print axioms LibLucasEuler.alpha_U
#print axioms LibLucasEuler.alpha_V
#print axioms LibLucasEuler.U_euler
#print axioms LibLucasEuler.U_succ_p
#print axioms LibLucasEuler.V_succ_p

#print axioms LibLucasEuler.al_sq
#print axioms LibLucasEuler.al_rec
#print axioms LibLucasEuler.rec_snd
#print axioms LibLucasEuler.rec_fst2
#print axioms LibLucasEuler.castN_embL
#print axioms LibLucasEuler.pw_embL
#print axioms LibLucasEuler.pw_x_even
#print axioms LibLucasEuler.pw_x_odd
#print axioms LibLucasEuler.alpha_p
#print axioms LibLucasEuler.U_euler2

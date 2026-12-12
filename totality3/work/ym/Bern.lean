/-
  ym/Bern — T45, G44 (exponential beats polynomial, ordered-field form): if 0 ≤ Q, 0 ≤ δ and Q(1+δ) ≤ 1 then
    Q^e · (1 + e·δ) ≤ 1   (Bernoulli),   and  Q^{2e}·(e δ)² ≤ 1.
  Used to realise the smallness conditions of TripleH.big_q. Lean 4 core only, no axioms.
-/
import ym.TripleH

namespace Bern

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem bern (h1 : O.le K.zero K.one) (Q d : R) (hQ : O.le K.zero Q) (hd : O.le K.zero d)
    (h : O.le (K.mul Q (K.add K.one d)) K.one) : ∀ e, O.le (K.mul (pwR K Q e) (K.add K.one (K.mul (cN K e) d))) K.one
  | 0 => by
    show O.le (K.mul K.one (K.add K.one (K.mul K.zero d))) K.one
    rw [show K.mul K.one (K.add K.one (K.mul K.zero d)) = K.one by lib_ring]; exact O.le_refl _
  | e + 1 => by
    have ih := bern h1 Q d hQ hd h e
    have ce := SU2CharExp.cN_nn K O h1 e
    -- Q^{e+1}(1+(e+1)d) ≤ Q^{e+1}(1+ed)(1+d) = [Q^e(1+ed)]·[Q(1+d)] ≤ 1
    have extra : O.le K.zero (K.mul (K.mul (cN K e) d) d) := O.mul_nonneg _ _ (O.mul_nonneg _ _ ce hd) hd
    have pq := O.mul_nonneg _ _ (AreaLower.pw_nn K O Q hQ h1 e) hQ
    have s1 : O.le (K.mul (pwR K Q (e + 1)) (K.add K.one (K.mul (cN K (e + 1)) d)))
        (K.mul (K.mul (pwR K Q e) (K.add K.one (K.mul (cN K e) d))) (K.mul Q (K.add K.one d))) := by
      have := O.mul_le_mul_right _ _ _ (O.add_le_add _ _ _ _ (O.le_refl (K.add K.one (K.mul (cN K (e + 1)) d))) extra) pq
      rw [DetChain.add_zero'] at this
      refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ this (TripleE.le_of_eq' K O _ _ ?_))
      · show K.mul (K.mul (pwR K Q e) Q) _ = _; lib_ring
      · rw [cN_add, SU2CharExp.cN_one]; lib_ring
    have n1 : O.le K.zero (K.mul (pwR K Q e) (K.add K.one (K.mul (cN K e) d))) :=
      O.mul_nonneg _ _ (AreaLower.pw_nn K O Q hQ h1 e) (Lambert.one_pos K O h1 _ (O.mul_nonneg _ _ ce hd))
    have s2 := O.mul_le_mul_right _ _ _ ih (O.mul_nonneg _ _ hQ (Lambert.one_pos K O h1 d hd))
    rw [K.one_mul] at s2
    exact O.le_trans _ _ _ s1 (O.le_trans _ _ _ s2 h)

open TripleMom TripleCoef in
/-- **θ₄ side, first bound**: (1−Q)²·P⁻·(−L⁻) ≤ 2N·P⁻ (the inverse in L⁻ cancels against P⁻) -/
theorem PL_le (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hQ1 : O.le Q K.one) (hQne : Q ≠ K.one) : ∀ N,
    O.le (K.mul (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q)))
        (K.mul (Pp K (K.neg K.one) (aQ K Q) N) (K.neg (Lp K O F (K.neg K.one) (aQ K Q) N))))
      (K.mul (K.add (cN K N) (cN K N)) (Pp K (K.neg K.one) (aQ K Q) N)) ∧ O.le K.zero (Pp K (K.neg K.one) (aQ K Q) N)
  | 0 => by
    constructor
    · show O.le (K.mul _ (K.mul K.one (K.neg K.zero))) (K.mul (K.add K.zero K.zero) K.one)
      rw [show K.mul (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q))) (K.mul K.one (K.neg K.zero)) = K.zero by lib_ring,
        show K.mul (K.add K.zero K.zero) K.one = K.zero by lib_ring]; exact O.le_refl _
    · exact h1
  | N + 1 => by
    obtain ⟨ih, P0⟩ := PL_le F h1 h10 Q hQ0 hQ1 hQne N
    have a0 : O.le K.zero (aQ K Q N) := AreaLower.pw_nn K O Q hQ0 h1 (2 * N + 1)
    have a1 : O.le (aQ K Q N) K.one := Tail.pw_le_one K O h1 Q hQ0 hQ1 (2 * N + 1)
    have aQ' : O.le (aQ K Q N) Q := by
      have := SmallQ.pw_anti K O h1 Q hQ0 hQ1 1 (2 * N); rw [show 1 + 2 * N = 2 * N + 1 by lib_nat] at this
      exact O.le_trans _ _ _ this (by show O.le (K.mul K.one Q) Q; rw [K.one_mul]; exact O.le_refl _)
    have y0 : O.le K.zero (K.add K.one (K.neg (aQ K Q N))) := QBinomBd.one_sub_nn K O _ a1
    have yne : K.add K.one (K.mul (K.neg K.one) (aQ K Q N)) ≠ K.zero := by
      intro e; apply QBinomBd.pw_ne_one K O h1 Q hQ0 hQ1 hQne (2 * N)
      show aQ K Q N = K.one
      have : aQ K Q N = K.add K.one (K.neg (K.add K.one (K.mul (K.neg K.one) (aQ K Q N)))) := by lib_ring
      rw [this, e]; lib_ring
    have i := F.mul_inv (TripleMom.sq K (K.add K.one (K.mul (K.neg K.one) (aQ K Q N)))) (by
      unfold TripleMom.sq; intro e
      cases O.le_total K.zero (K.add K.one (K.mul (K.neg K.one) (aQ K Q N))) with
      | inl h => exact yne (O.pos_mul_eq_zero _ _ h yne e)
      | inr h => exact yne (O.le_antisymm _ _ h (by rw [show K.mul (K.neg K.one) (aQ K Q N) = K.neg (aQ K Q N) by lib_ring]; exact y0)))
    have P1 : O.le K.zero (Pp K (K.neg K.one) (aQ K Q) (N + 1)) := O.mul_nonneg _ _ P0 (by unfold TripleMom.sq; exact QuatUnit.sq_nn K O _)
    refine ⟨?_, P1⟩
    -- recursion: P' = P y², S' = y² S + 2 a P (with S = P·(−L))
    show O.le (K.mul (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q)))
        (K.mul (K.mul (Pp K (K.neg K.one) (aQ K Q) N) (TripleMom.sq K (K.add K.one (K.mul (K.neg K.one) (aQ K Q N)))))
          (K.neg (K.add (Lp K O F (K.neg K.one) (aQ K Q) N) (K.mul (K.add (K.mul (K.neg K.one) (aQ K Q N)) (K.mul (K.neg K.one) (aQ K Q N)))
            (F.inv (TripleMom.sq K (K.add K.one (K.mul (K.neg K.one) (aQ K Q N))))))))))
      (K.mul (K.add (cN K (N + 1)) (cN K (N + 1))) (K.mul (Pp K (K.neg K.one) (aQ K Q) N) (TripleMom.sq K (K.add K.one (K.mul (K.neg K.one) (aQ K Q N))))))
    generalize F.inv (TripleMom.sq K (K.add K.one (K.mul (K.neg K.one) (aQ K Q N)))) = v at i ⊢
    unfold TripleMom.sq at i ⊢
    rw [show K.mul (K.neg K.one) (aQ K Q N) = K.neg (aQ K Q N) by lib_ring] at i ⊢
    generalize Pp K (K.neg K.one) (aQ K Q) N = P at ih P0 ⊢
    generalize Lp K O F (K.neg K.one) (aQ K Q) N = L at ih ⊢
    generalize aQ K Q N = a at a0 a1 aQ' y0 i ⊢
    -- (1−Q)² ≤ (1−a)²
    have dq : O.le (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q))) (K.mul (K.add K.one (K.neg a)) (K.add K.one (K.neg a))) := by
      have b : O.le (K.add K.one (K.neg Q)) (K.add K.one (K.neg a)) := by
        have := O.add_le_add _ _ _ _ aQ' (O.le_refl (K.add K.one (K.add (K.neg Q) (K.neg a))))
        rw [show K.add a (K.add K.one (K.add (K.neg Q) (K.neg a))) = K.add K.one (K.neg Q) by lib_ring,
          show K.add Q (K.add K.one (K.add (K.neg Q) (K.neg a))) = K.add K.one (K.neg a) by lib_ring] at this; exact this
      have b0 := QBinomBd.one_sub_nn K O _ hQ1
      exact SU2Strong4D.pw_mono K O h1 _ _ b0 b 2 |> fun h => by
        have e1 : pwR K (K.add K.one (K.neg Q)) 2 = K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q)) := by
          show K.mul (K.mul K.one _) _ = _; rw [K.one_mul]
        have e2 : pwR K (K.add K.one (K.neg a)) 2 = K.mul (K.add K.one (K.neg a)) (K.add K.one (K.neg a)) := by
          show K.mul (K.mul K.one _) _ = _; rw [K.one_mul]
        rw [e1, e2] at h; exact h
    have yy0 : O.le K.zero (K.mul (K.add K.one (K.neg a)) (K.add K.one (K.neg a))) := O.mul_nonneg _ _ y0 y0
    have q0 : O.le K.zero (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q))) := QuatUnit.sq_nn K O _
    -- LHS = y²·[(1−Q)² P (−L)] + (1−Q)²·P·2a·(y² v)
    have eL : K.mul (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q)))
        (K.mul (K.mul P (K.mul (K.add K.one (K.neg a)) (K.add K.one (K.neg a)))) (K.neg (K.add L (K.mul (K.add (K.neg a) (K.neg a)) v))))
        = K.add (K.mul (K.mul (K.add K.one (K.neg a)) (K.add K.one (K.neg a))) (K.mul (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q))) (K.mul P (K.neg L))))
          (K.mul (K.mul (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q))) (K.mul P (K.add a a))) (K.mul (K.mul (K.add K.one (K.neg a)) (K.add K.one (K.neg a))) v)) := by lib_ring
    rw [eL, i, show K.mul (K.mul (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q))) (K.mul P (K.add a a))) K.one
        = K.mul (K.mul P (K.add a a)) (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q))) by lib_ring]
    have s1 := O.mul_le_mul_right _ _ _ ih yy0
    have aa : O.le (K.mul P (K.add a a)) (K.mul P (K.add K.one K.one)) := by
      have := O.mul_le_mul_right _ _ _ (O.add_le_add _ _ _ _ a1 a1) P0; rw [K.mul_comm _ P, K.mul_comm _ P] at this; exact this
    have s2 := O.mul_le_mul_right _ _ _ aa q0
    have s3 := O.mul_le_mul_right _ _ _ dq (O.mul_nonneg _ _ P0 (Lambert.one_pos K O h1 K.one h1))
    have tot := O.add_le_add _ _ _ _ s1 (O.le_trans _ _ _ s2 (by rw [K.mul_comm (K.mul P (K.add K.one K.one))]; exact s3))
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ tot (TripleE.le_of_eq' K O _ _ ?_))
    · lib_ring
    · rw [cN_add, SU2CharExp.cN_one]; lib_ring

open TripleMom TripleCoef in
/-- **θ₄ side, N-free bound**: (1−Q)²·P⁻·(−L⁻) ≤ 2·(Σ_{k<N} a_k)·P⁻ -/
theorem PL_le2 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hQ1 : O.le Q K.one) (hQne : Q ≠ K.one) : ∀ N,
    O.le (K.mul (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q)))
        (K.mul (Pp K (K.neg K.one) (aQ K Q) N) (K.neg (Lp K O F (K.neg K.one) (aQ K Q) N))))
      (K.mul (K.add (QBinom.sumN K (aQ K Q) N) (QBinom.sumN K (aQ K Q) N)) (Pp K (K.neg K.one) (aQ K Q) N)) ∧ O.le K.zero (Pp K (K.neg K.one) (aQ K Q) N)
  | 0 => by
    constructor
    · show O.le (K.mul _ (K.mul K.one (K.neg K.zero))) (K.mul (K.add K.zero K.zero) K.one)
      rw [show K.mul (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q))) (K.mul K.one (K.neg K.zero)) = K.zero by lib_ring,
        show K.mul (K.add K.zero K.zero) K.one = K.zero by lib_ring]; exact O.le_refl _
    · exact h1
  | N + 1 => by
    obtain ⟨ih, P0⟩ := PL_le2 F h1 h10 Q hQ0 hQ1 hQne N
    have a0 : O.le K.zero (aQ K Q N) := AreaLower.pw_nn K O Q hQ0 h1 (2 * N + 1)
    have a1 : O.le (aQ K Q N) K.one := Tail.pw_le_one K O h1 Q hQ0 hQ1 (2 * N + 1)
    have aQ' : O.le (aQ K Q N) Q := by
      have := SmallQ.pw_anti K O h1 Q hQ0 hQ1 1 (2 * N); rw [show 1 + 2 * N = 2 * N + 1 by lib_nat] at this
      exact O.le_trans _ _ _ this (by show O.le (K.mul K.one Q) Q; rw [K.one_mul]; exact O.le_refl _)
    have y0 : O.le K.zero (K.add K.one (K.neg (aQ K Q N))) := QBinomBd.one_sub_nn K O _ a1
    have yne : K.add K.one (K.mul (K.neg K.one) (aQ K Q N)) ≠ K.zero := by
      intro e; apply QBinomBd.pw_ne_one K O h1 Q hQ0 hQ1 hQne (2 * N)
      show aQ K Q N = K.one
      have : aQ K Q N = K.add K.one (K.neg (K.add K.one (K.mul (K.neg K.one) (aQ K Q N)))) := by lib_ring
      rw [this, e]; lib_ring
    have i := F.mul_inv (TripleMom.sq K (K.add K.one (K.mul (K.neg K.one) (aQ K Q N)))) (by
      unfold TripleMom.sq; intro e
      cases O.le_total K.zero (K.add K.one (K.mul (K.neg K.one) (aQ K Q N))) with
      | inl h => exact yne (O.pos_mul_eq_zero _ _ h yne e)
      | inr h => exact yne (O.le_antisymm _ _ h (by rw [show K.mul (K.neg K.one) (aQ K Q N) = K.neg (aQ K Q N) by lib_ring]; exact y0)))
    have P1 : O.le K.zero (Pp K (K.neg K.one) (aQ K Q) (N + 1)) := O.mul_nonneg _ _ P0 (by unfold TripleMom.sq; exact QuatUnit.sq_nn K O _)
    refine ⟨?_, P1⟩
    -- recursion: P' = P y², S' = y² S + 2 a P (with S = P·(−L))
    show O.le (K.mul (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q)))
        (K.mul (K.mul (Pp K (K.neg K.one) (aQ K Q) N) (TripleMom.sq K (K.add K.one (K.mul (K.neg K.one) (aQ K Q N)))))
          (K.neg (K.add (Lp K O F (K.neg K.one) (aQ K Q) N) (K.mul (K.add (K.mul (K.neg K.one) (aQ K Q N)) (K.mul (K.neg K.one) (aQ K Q N)))
            (F.inv (TripleMom.sq K (K.add K.one (K.mul (K.neg K.one) (aQ K Q N))))))))))
      (K.mul (K.add (K.add (QBinom.sumN K (aQ K Q) N) (aQ K Q N)) (K.add (QBinom.sumN K (aQ K Q) N) (aQ K Q N))) (K.mul (Pp K (K.neg K.one) (aQ K Q) N) (TripleMom.sq K (K.add K.one (K.mul (K.neg K.one) (aQ K Q N))))))
    generalize F.inv (TripleMom.sq K (K.add K.one (K.mul (K.neg K.one) (aQ K Q N)))) = v at i ⊢
    unfold TripleMom.sq at i ⊢
    rw [show K.mul (K.neg K.one) (aQ K Q N) = K.neg (aQ K Q N) by lib_ring] at i ⊢
    generalize Pp K (K.neg K.one) (aQ K Q) N = P at ih P0 ⊢
    generalize Lp K O F (K.neg K.one) (aQ K Q) N = L at ih ⊢
    generalize aQ K Q N = a at a0 a1 aQ' y0 i ⊢
    -- (1−Q)² ≤ (1−a)²
    have dq : O.le (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q))) (K.mul (K.add K.one (K.neg a)) (K.add K.one (K.neg a))) := by
      have b : O.le (K.add K.one (K.neg Q)) (K.add K.one (K.neg a)) := by
        have := O.add_le_add _ _ _ _ aQ' (O.le_refl (K.add K.one (K.add (K.neg Q) (K.neg a))))
        rw [show K.add a (K.add K.one (K.add (K.neg Q) (K.neg a))) = K.add K.one (K.neg Q) by lib_ring,
          show K.add Q (K.add K.one (K.add (K.neg Q) (K.neg a))) = K.add K.one (K.neg a) by lib_ring] at this; exact this
      have b0 := QBinomBd.one_sub_nn K O _ hQ1
      exact SU2Strong4D.pw_mono K O h1 _ _ b0 b 2 |> fun h => by
        have e1 : pwR K (K.add K.one (K.neg Q)) 2 = K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q)) := by
          show K.mul (K.mul K.one _) _ = _; rw [K.one_mul]
        have e2 : pwR K (K.add K.one (K.neg a)) 2 = K.mul (K.add K.one (K.neg a)) (K.add K.one (K.neg a)) := by
          show K.mul (K.mul K.one _) _ = _; rw [K.one_mul]
        rw [e1, e2] at h; exact h
    have yy0 : O.le K.zero (K.mul (K.add K.one (K.neg a)) (K.add K.one (K.neg a))) := O.mul_nonneg _ _ y0 y0
    have q0 : O.le K.zero (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q))) := QuatUnit.sq_nn K O _
    -- LHS = y²·[(1−Q)² P (−L)] + (1−Q)²·P·2a·(y² v)
    have eL : K.mul (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q)))
        (K.mul (K.mul P (K.mul (K.add K.one (K.neg a)) (K.add K.one (K.neg a)))) (K.neg (K.add L (K.mul (K.add (K.neg a) (K.neg a)) v))))
        = K.add (K.mul (K.mul (K.add K.one (K.neg a)) (K.add K.one (K.neg a))) (K.mul (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q))) (K.mul P (K.neg L))))
          (K.mul (K.mul (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q))) (K.mul P (K.add a a))) (K.mul (K.mul (K.add K.one (K.neg a)) (K.add K.one (K.neg a))) v)) := by lib_ring
    rw [eL, i, show K.mul (K.mul (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q))) (K.mul P (K.add a a))) K.one
        = K.mul (K.mul P (K.add a a)) (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q))) by lib_ring]
    have s1 := O.mul_le_mul_right _ _ _ ih yy0
    have s3 := O.mul_le_mul_right _ _ _ dq (O.mul_nonneg _ _ P0 (Lambert.one_pos K O h1 K.one h1 |> fun _ => by
      have := O.add_le_add _ _ _ _ a0 a0; rw [K.zero_add] at this; exact this))
    have s2 : O.le (K.mul (K.mul P (K.add a a)) (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q))))
        (K.mul (K.mul (K.add K.one (K.neg a)) (K.add K.one (K.neg a))) (K.mul P (K.add a a))) := by
      rw [K.mul_comm (K.mul P (K.add a a))]; exact s3
    have tot := O.add_le_add _ _ _ _ s1 s2
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ tot (TripleE.le_of_eq' K O _ _ ?_))
    · lib_ring
    · lib_ring

/-- binomial coefficient (Pascal) -/
def C : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, d + 1 => C m d + C m (d + 1)

theorem C_zero : ∀ m, C m 0 = 1
  | 0 => rfl
  | _ + 1 => rfl

/-- **binomial lower bound**: C(m,d)·y^d ≤ (1+y)^m for y ≥ 0 -/
theorem binom_lb (h1 : O.le K.zero K.one) (y : R) (hy : O.le K.zero y) : ∀ m d, O.le (K.mul (cN K (C m d)) (pwR K y d)) (pwR K (K.add K.one y) m)
  | m, 0 => by
    rw [C_zero]
    show O.le (K.mul (cN K 1) K.one) _
    rw [SU2CharExp.cN_one, K.one_mul]
    have := SU2Strong4D.pw_mono K O h1 K.one (K.add K.one y) h1
      (by have := O.add_le_add _ _ _ _ (O.le_refl K.one) hy; rw [DetChain.add_zero'] at this; exact this) m
    rw [SU2Strong4D.pw_one] at this; exact this
  | 0, d + 1 => by
    show O.le (K.mul K.zero _) K.one
    rw [K.mul_comm, DetChain.mul_zero]; exact h1
  | m + 1, d + 1 => by
    show O.le (K.mul (cN K (C m d + C m (d + 1))) (K.mul (pwR K y d) y)) (K.mul (pwR K (K.add K.one y) m) (K.add K.one y))
    have a := binom_lb h1 y hy m d
    have b := binom_lb h1 y hy m (d + 1)
    have sa := O.mul_le_mul_right _ _ _ a hy
    have tot := O.add_le_add _ _ _ _ sa b
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ tot (TripleE.le_of_eq' K O _ _ ?_))
    · rw [cN_add]; show _ = K.add _ (K.mul (cN K (C m (d + 1))) (K.mul (pwR K y d) y)); lib_ring
    · lib_ring

theorem C_diag : ∀ d, C d d = 1
  | 0 => rfl
  | d + 1 => by
    show C d d + C d (d + 1) = 1
    rw [C_diag d, C_top d (d + 1) (Nat.lt_succ_self d)]
where
  C_top : ∀ m d, m < d → C m d = 0
    | 0, 0, h => absurd h (Nat.lt_irrefl 0)
    | 0, _ + 1, _ => rfl
    | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
    | m + 1, d + 1, h => by
      show C m d + C m (d + 1) = 0
      have h' := Nat.lt_of_succ_lt_succ h
      rw [C_top m d h', C_top m (d + 1) (Nat.lt_trans h' (Nat.lt_succ_self d))]

/-- **binomial term bound**: C(m+d, d)·b^d·a^m ≤ (a+b)^{m+d} for a, b ≥ 0 -/
theorem binom_term (h1 : O.le K.zero K.one) (a b : R) (ha : O.le K.zero a) (hb : O.le K.zero b) (m : Nat) :
    ∀ d, O.le (K.mul (K.mul (cN K (C (m + d) d)) (pwR K b d)) (pwR K a m)) (pwR K (K.add a b) (m + d)) := by
  have hab : O.le K.zero (K.add a b) := by have := O.add_le_add _ _ _ _ ha hb; rw [K.zero_add] at this; exact this
  have aab : O.le a (K.add a b) := by have := O.add_le_add _ _ _ _ (O.le_refl a) hb; rw [DetChain.add_zero'] at this; exact this
  have bab : O.le b (K.add a b) := by have := O.add_le_add _ _ _ _ ha (O.le_refl b); rw [K.zero_add] at this; exact this
  induction m with
  | zero =>
    intro d
    rw [Nat.zero_add, C_diag, SU2CharExp.cN_one, K.one_mul]
    show O.le (K.mul (pwR K b d) K.one) _
    rw [K.mul_comm, K.one_mul]; exact SU2Strong4D.pw_mono K O h1 b _ hb bab d
  | succ m ihm =>
    intro d
    induction d with
    | zero =>
      show O.le (K.mul (K.mul (cN K (C (m + 1 + 0) 0)) K.one) (pwR K a (m + 1))) _
      rw [C_zero, SU2CharExp.cN_one, K.one_mul, K.one_mul]; exact SU2Strong4D.pw_mono K O h1 a _ ha aab (m + 1)
    | succ d ihd =>
      -- C(m+1+d+1, d+1) = C(m+1+d, d) + C(m+1+d, d+1)
      have eC : C (m + 1 + (d + 1)) (d + 1) = C (m + 1 + d) d + C (m + (d + 1)) (d + 1) := by
        rw [show m + 1 + (d + 1) = (m + 1 + d) + 1 by lib_nat, show m + (d + 1) = m + 1 + d by lib_nat]; rfl
      have T1 := O.mul_le_mul_right _ _ _ ihd hb
      have T2 := O.mul_le_mul_right _ _ _ (ihm (d + 1)) ha
      have tot := O.add_le_add _ _ _ _ T1 T2
      refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ tot (TripleE.le_of_eq' K O _ _ ?_))
      · rw [eC, cN_add]
        show K.mul (K.mul (K.add (cN K (C (m + 1 + d) d)) (cN K (C (m + (d + 1)) (d + 1)))) (K.mul (pwR K b d) b)) (K.mul (pwR K a m) a)
          = K.add (K.mul (K.mul (K.mul (cN K (C (m + 1 + d) d)) (pwR K b d)) (K.mul (pwR K a m) a)) b)
          (K.mul (K.mul (K.mul (cN K (C (m + (d + 1)) (d + 1))) (K.mul (pwR K b d) b)) (pwR K a m)) a)
        lib_ring
      · rw [show m + 1 + (d + 1) = (m + 1 + d) + 1 by lib_nat, show m + (d + 1) = m + 1 + d by lib_nat]
        show _ = K.mul (pwR K (K.add a b) (m + 1 + d)) (K.add a b)
        lib_ring

open TripleMom TripleCoef in
theorem sq_neg (a : R) : TripleMom.sq K (K.add K.one (K.mul (K.neg K.one) a)) = K.mul (K.add K.one (K.neg a)) (K.add K.one (K.neg a)) := by
  unfold TripleMom.sq; rw [show K.mul (K.neg K.one) a = K.neg a by lib_ring]

open TripleMom TripleCoef in
/-- P⁻ decreases in N -/
theorem Pp_mono (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (N : Nat) :
    ∀ j, O.le (Pp K (K.neg K.one) (aQ K Q) (N + j)) (Pp K (K.neg K.one) (aQ K Q) N) ∧ O.le K.zero (Pp K (K.neg K.one) (aQ K Q) (N + j))
  | 0 => ⟨O.le_refl _, by
      have : ∀ M, O.le K.zero (Pp K (K.neg K.one) (aQ K Q) M) := fun M => by
        induction M with
        | zero => exact h1
        | succ M ih => exact O.mul_nonneg _ _ ih (by rw [sq_neg]; exact QuatUnit.sq_nn K O _)
      exact this N⟩
  | j + 1 => by
    obtain ⟨ih, ih0⟩ := Pp_mono h1 Q hQ0 hQ1 N j
    have a1 : O.le (aQ K Q (N + j)) K.one := Tail.pw_le_one K O h1 Q hQ0 hQ1 _
    have a0 : O.le K.zero (aQ K Q (N + j)) := AreaLower.pw_nn K O Q hQ0 h1 _
    have f0 := QBinomBd.one_sub_nn K O _ a1
    have f1 := QBinomBd.one_sub_le K O _ a0
    have ff : O.le (K.mul (K.add K.one (K.neg (aQ K Q (N + j)))) (K.add K.one (K.neg (aQ K Q (N + j))))) K.one := by
      have := O.mul_le_mul_right _ _ _ f1 f0; rw [K.one_mul] at this; exact O.le_trans _ _ _ this f1
    show O.le (K.mul (Pp K (K.neg K.one) (aQ K Q) (N + j)) (TripleMom.sq K (K.add K.one (K.mul (K.neg K.one) (aQ K Q (N + j)))))) _ ∧
      O.le K.zero (K.mul (Pp K (K.neg K.one) (aQ K Q) (N + j)) (TripleMom.sq K (K.add K.one (K.mul (K.neg K.one) (aQ K Q (N + j))))))
    rw [sq_neg]
    refine ⟨?_, O.mul_nonneg _ _ ih0 (O.mul_nonneg _ _ f0 f0)⟩
    have := O.mul_le_mul_right _ _ _ ff ih0
    rw [K.one_mul, K.mul_comm] at this; exact O.le_trans _ _ _ this ih

open TripleMom TripleCoef in
/-- **P⁻ is small**: if x ≤ a_k for k < J then P⁻_J ≤ (1−x)^{2J} -/
theorem Pp_le (h1 : O.le K.zero K.one) (Q x : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (hx0 : O.le K.zero x) :
    ∀ J, (∀ k, k < J → O.le x (aQ K Q k)) → O.le (Pp K (K.neg K.one) (aQ K Q) J) (pwR K (K.add K.one (K.neg x)) (J + J))
  | 0, _ => O.le_refl _
  | J + 1, h => by
    have ih := Pp_le h1 Q x hQ0 hQ1 hx0 J (fun k hk => h k (Nat.lt_trans hk (Nat.lt_succ_self J)))
    have hJ := h J (Nat.lt_succ_self J)
    have a1 : O.le (aQ K Q J) K.one := Tail.pw_le_one K O h1 Q hQ0 hQ1 _
    have f0 := QBinomBd.one_sub_nn K O _ a1
    have fl : O.le (K.add K.one (K.neg (aQ K Q J))) (K.add K.one (K.neg x)) := by
      have := O.add_le_add _ _ _ _ hJ (O.le_refl (K.add K.one (K.add (K.neg x) (K.neg (aQ K Q J)))))
      rw [show K.add x (K.add K.one (K.add (K.neg x) (K.neg (aQ K Q J)))) = K.add K.one (K.neg (aQ K Q J)) by lib_ring,
        show K.add (aQ K Q J) (K.add K.one (K.add (K.neg x) (K.neg (aQ K Q J)))) = K.add K.one (K.neg x) by lib_ring] at this
      exact this
    have sq := SU2Strong4D.pw_mono K O h1 _ _ f0 fl 2
    have P0 := (Pp_mono K O h1 Q hQ0 hQ1 J 0).2
    show O.le (K.mul (Pp K (K.neg K.one) (aQ K Q) J) (TripleMom.sq K (K.add K.one (K.mul (K.neg K.one) (aQ K Q J))))) _
    rw [sq_neg, show J + 1 + (J + 1) = (J + J) + 2 by lib_nat, GKS.pwR_add]
    have e1 : pwR K (K.add K.one (K.neg (aQ K Q J))) 2 = K.mul (K.add K.one (K.neg (aQ K Q J))) (K.add K.one (K.neg (aQ K Q J))) := by
      show K.mul (K.mul K.one _) _ = _; rw [K.one_mul]
    rw [e1] at sq
    have s1 := O.mul_le_mul_right _ _ _ ih (O.mul_nonneg _ _ f0 f0)
    have s2 := O.mul_le_mul_right _ _ _ sq (AreaLower.pw_nn K O _ (O.le_trans _ _ _ f0 fl) h1 (J + J))
    rw [K.mul_comm (pwR K (K.add K.one (K.neg x)) 2)] at s2
    exact O.le_trans _ _ _ s1 (by rw [K.mul_comm (K.mul _ _) (pwR K _ (J + J))] at s2; exact s2)

open TripleMom TripleCoef in
/-- **θ₄ condition of big_q from a polynomial-free hypothesis** -/
theorem theta4 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q x mg : R) (hQ0 : O.le K.zero Q)
    (hQ1 : O.le Q K.one) (hQne : Q ≠ K.one) (hx0 : O.le K.zero x) (J j : Nat) (hx : ∀ k, k < J → O.le x (aQ K Q k))
    (hP : O.le (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (pwR K (K.add K.one (K.neg x)) (J + J))
        (K.add (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q))) (K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (cN K (J + j))))))
      (K.mul mg (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q))))) :
    O.le (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (Pp K (K.neg K.one) (aQ K Q) (J + j))
        (K.add K.one (K.neg (K.mul (K.add K.one (K.mul Q Q)) (Lp K O F (K.neg K.one) (aQ K Q) (J + j)))))))
      mg := by
  obtain ⟨pl, P0⟩ := PL_le K O F h1 h10 Q hQ0 hQ1 hQne (J + j)
  have pm := (Pp_mono K O h1 Q hQ0 hQ1 J j).1
  have pj := Pp_le K O h1 Q x hQ0 hQ1 hx0 J hx
  have q2 : O.le (K.mul Q Q) K.one := by
    have := O.mul_le_mul_right _ _ _ hQ1 hQ0; rw [K.one_mul] at this; exact O.le_trans _ _ _ this hQ1
  have dpos : O.le K.zero (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q))) := QuatUnit.sq_nn K O _
  have dne : K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q)) ≠ K.zero := by
    intro e
    have y0 := QBinomBd.one_sub_nn K O _ hQ1
    have yne : K.add K.one (K.neg Q) ≠ K.zero := fun h => hQne (by
      have : Q = K.add K.one (K.neg (K.add K.one (K.neg Q))) := by lib_ring
      rw [this, h]; lib_ring)
    exact yne (O.pos_mul_eq_zero _ _ y0 yne e)
  apply GridQ.cancel K O F (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q))) _ _ dpos dne
  generalize Pp K (K.neg K.one) (aQ K Q) (J + j) = P at pl P0 pm ⊢
  generalize Lp K O F (K.neg K.one) (aQ K Q) (J + j) = L at pl ⊢
  generalize K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q)) = D at pl dpos hP ⊢
  generalize pwR K (K.add K.one (K.neg x)) (J + J) = B at pj hP
  generalize Pp K (K.neg K.one) (aQ K Q) J = PJ at pm pj
  -- D·3·P·(1 + (1+q)(−L)) = 3[D P + (1+q)·D P(−L)] ≤ 3[D P + 2·(2(J+j)) P] ≤ 3 B (D + 4(J+j))  ≤ mg D
  have PB := O.le_trans _ _ _ pm pj
  have one_q : O.le (K.add K.one (K.mul Q Q)) (K.add K.one K.one) := O.add_le_add _ _ _ _ (O.le_refl _) q2
  have oq0 : O.le K.zero (K.add K.one (K.mul Q Q)) := Lambert.one_pos K O h1 _ (O.mul_nonneg _ _ hQ0 hQ0)
  have t0 : O.le K.zero (K.add K.one K.one) := Lambert.one_pos K O h1 _ h1
  have three0 : O.le K.zero (K.add (K.add K.one K.one) K.one) := by have := O.add_le_add _ _ _ _ t0 h1; rw [K.zero_add] at this; exact this
  have cn := SU2CharExp.cN_nn K O h1 (J + j)
  have NN : O.le K.zero (K.add (cN K (J + j)) (cN K (J + j))) := by have := O.add_le_add _ _ _ _ cn cn; rw [K.zero_add] at this; exact this
  have st1 := O.mul_le_mul_right _ _ _ pl oq0
  have st2 := O.mul_le_mul_right _ _ _ one_q (O.mul_nonneg _ _ NN P0)
  have four0 : O.le K.zero (K.mul (K.add K.one K.one) (K.add K.one K.one)) := O.mul_nonneg _ _ t0 t0
  have DN : O.le K.zero (K.add D (K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (cN K (J + j)))) := by
    have := O.add_le_add _ _ _ _ dpos (O.mul_nonneg _ _ four0 cn); rw [K.zero_add] at this; exact this
  have e1 := O.mul_nonneg _ _ three0 (AltSum.le_sub K O _ _ st1)
  have e2 := O.mul_nonneg _ _ three0 (AltSum.le_sub K O _ _ st2)
  have e3 := O.mul_nonneg _ _ (O.mul_nonneg _ _ three0 DN) (AltSum.le_sub K O _ _ PB)
  have e4 := AltSum.le_sub K O _ _ hP
  have tot := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ e1 e2) e3) e4
  rw [K.zero_add, K.zero_add, K.zero_add] at tot
  have := O.add_le_add _ _ _ _ tot (O.le_refl (K.mul D (K.mul (K.add (K.add K.one K.one) K.one)
    (K.mul P (K.add K.one (K.neg (K.mul (K.add K.one (K.mul Q Q)) L)))))))
  rw [K.zero_add] at this
  refine O.le_trans _ _ _ this (TripleE.le_of_eq' K O _ _ ?_)
  generalize cN K (J + j) = n
  lib_ring

/-- polynomial bound for the weight sum: Σ_{m<n} (2m+3)·tN(m) ≤ n·(2n+1)·4n(n+1) -/
theorem sumB_le (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (n : Nat) :
    O.le (QBinom.sumN K (fun m => K.mul (cN K (2 * m + 3)) (SmallQ.tN K Q m)) n) (cN K (n * ((2 * n + 1) * (4 * (n * (n + 1)))))) := by
  have each : ∀ m, m < n → O.le (K.mul (cN K (2 * m + 3)) (SmallQ.tN K Q m)) (cN K ((2 * n + 1) * (4 * (n * (n + 1))))) := by
    intro m hm
    obtain ⟨d, hd⟩ := Nat.le.dest hm
    have c1 : O.le (cN K (2 * m + 3)) (cN K (2 * n + 1)) := SU2CharExp.cN_mono K O h1 _ _ (Nat.le.intro (k := 2 * d) (by rw [← hd]; lib_nat))
    have c2 : O.le (cN K (4 * ((m + 1) * (m + 2)))) (cN K (4 * (n * (n + 1)))) :=
      SU2CharExp.cN_mono K O h1 _ _ (Nat.le.intro (k := 4 * (d * d + 2 * d * m + 3 * d)) (by rw [← hd]; lib_nat))
    have qp := Tail.pw_le_one K O h1 Q hQ0 hQ1 (4 * ((m + 1) * (m + 1)) + 4 * (m + 1) + 1)
    have t1 : O.le (SmallQ.tN K Q m) (cN K (4 * (n * (n + 1)))) := by
      unfold SmallQ.tN
      have := O.mul_le_mul_right _ _ _ qp (SU2CharExp.cN_nn K O h1 (4 * ((m + 1) * (m + 2))))
      rw [K.one_mul, K.mul_comm] at this; exact O.le_trans _ _ _ this c2
    have s1 := O.mul_le_mul_right _ _ _ c1 (SmallQ.tN_nn K O h1 Q hQ0 m)
    have s2 := O.mul_le_mul_right _ _ _ t1 (SU2CharExp.cN_nn K O h1 (2 * n + 1))
    rw [SU2CharExp.cN_mul]
    exact O.le_trans _ _ _ s1 (by rw [K.mul_comm (SmallQ.tN K Q m) (cN K (2 * n + 1)), K.mul_comm (cN K (4 * (n * (n + 1)))) (cN K (2 * n + 1))] at s2; exact s2)
  have := TripleE.sumN_mono_lt K O _ (fun _ => cN K ((2 * n + 1) * (4 * (n * (n + 1))))) n each
  refine O.le_trans _ _ _ this (TripleE.le_of_eq' K O _ _ ?_)
  have : ∀ k, QBinom.sumN K (fun _ => cN K ((2 * n + 1) * (4 * (n * (n + 1))))) k = cN K (k * ((2 * n + 1) * (4 * (n * (n + 1))))) := by
    intro k; induction k with
    | zero => show K.zero = cN K (0 * _); rw [Nat.zero_mul]; rfl
    | succ k ih => show K.add (QBinom.sumN K _ k) _ = _; rw [ih, ← cN_add]; congr 1; lib_nat
  exact this n

open TripleMom TripleCoef in
/-- **big_q with power–polynomial hypotheses only** -/
theorem big_q2 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q x : R) (hQ0 : O.le K.zero Q)
    (hQ1 : O.le Q K.one) (hQ : Q ≠ K.zero) (hQne : Q ≠ K.one) (hqne : K.mul Q Q ≠ K.one) (hx0 : O.le K.zero x)
    (n r J j : Nat) (hN : 2 * (n + r) + 1 = J + j) (hx : ∀ k, k < J → O.le x (aQ K Q k))
    (hc : TripleH.CondP K O Q n)
    (hP : O.le (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (pwR K (K.add K.one (K.neg x)) (J + J))
        (K.add (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q))) (K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (cN K (J + j))))))
      (K.mul (K.add (K.add (F.inv (K.add K.one Q)) (F.inv (K.add K.one Q))) (K.neg K.one)) (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q)))))
    (hB : O.le (K.mul (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.add K.one K.one) (K.add K.one K.one)))
        (K.mul (pwR K (K.mul Q Q) (2 * r)) (cN K (n * ((2 * n + 1) * (4 * (n * (n + 1))))))))
      (K.add (K.add (F.inv (K.add K.one Q)) (F.inv (K.add K.one Q))) (K.neg K.one)))
    (hC : O.le (K.mul (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.add K.one K.one) (K.add K.one K.one)))
        (K.add (SmallQ.tP K Q n) (SmallQ.tP K Q n)))
      (K.add (K.add (F.inv (K.add K.one Q)) (F.inv (K.add K.one Q))) (K.neg K.one))) :
    O.le (SmallQ.sumF K (SmallQ.tN K Q) 0 n) (SmallQ.sumF K (SmallQ.tP K Q) 0 n) := by
  have hA := theta4 K O F h1 h10 Q x _ hQ0 hQ1 hQne hx0 J j hx hP
  rw [← hN] at hA
  apply TripleH.big_q K O F h1 h10 Q hQ0 hQ1 hQ hQne hqne n r (TripleH.margin_nn K O F h1 h10 Q hQ0 hQ1) hc hA _ hC
  have sb := sumB_le K O h1 Q hQ0 hQ1 n
  have q0 : O.le K.zero (pwR K (K.mul Q Q) (2 * r)) := AreaLower.pw_nn K O _ (O.mul_nonneg _ _ hQ0 hQ0) h1 _
  have t0 : O.le K.zero (K.add K.one K.one) := Lambert.one_pos K O h1 _ h1
  have c0 : O.le K.zero (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.add K.one K.one) (K.add K.one K.one))) :=
    O.mul_nonneg _ _ (by have := O.add_le_add _ _ _ _ t0 h1; rw [K.zero_add] at this; exact this) (O.mul_nonneg _ _ t0 t0)
  have s1 := O.mul_le_mul_right _ _ _ sb q0
  rw [K.mul_comm _ (pwR K (K.mul Q Q) (2 * r)), K.mul_comm (cN K _) (pwR K (K.mul Q Q) (2 * r))] at s1
  have s2 := O.mul_le_mul_right _ _ _ s1 c0
  rw [K.mul_comm _ (K.mul (K.add (K.add K.one K.one) K.one) _), K.mul_comm (K.mul (pwR K (K.mul Q Q) (2 * r)) _) (K.mul (K.add (K.add K.one K.one) K.one) _)] at s2
  exact O.le_trans _ _ _ s2 hB

/-- Bernoulli lower bound: Q^m ≥ 1 − m(1−Q) for 0 ≤ Q ≤ 1 -/
theorem bern_lo (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) :
    ∀ m, O.le (K.add K.one (K.neg (K.mul (cN K m) (K.add K.one (K.neg Q))))) (pwR K Q m)
  | 0 => by show O.le (K.add K.one (K.neg (K.mul K.zero _))) K.one; rw [show K.add K.one (K.neg (K.mul K.zero (K.add K.one (K.neg Q)))) = K.one by lib_ring]; exact O.le_refl _
  | m + 1 => by
    have ih := bern_lo h1 Q hQ0 hQ1 m
    have d0 := QBinomBd.one_sub_nn K O _ hQ1
    have s1 := O.mul_le_mul_right _ _ _ ih hQ0
    -- (1 − mδ)Q = Q − mδQ ≥ Q − mδ
    have s2 : O.le (K.mul (K.mul (cN K m) (K.add K.one (K.neg Q))) Q) (K.mul (cN K m) (K.add K.one (K.neg Q))) := by
      have := O.mul_le_mul_right _ _ _ hQ1 (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 m) d0)
      rw [K.one_mul, K.mul_comm Q] at this; exact this
    have s3 := O.add_le_add _ _ _ _ (O.le_refl Q) (AltSum.sub_le K O K.zero _ (O.le_refl K.zero) |> fun _ => (show O.le (K.neg (K.mul (cN K m) (K.add K.one (K.neg Q)))) (K.neg (K.mul (K.mul (cN K m) (K.add K.one (K.neg Q))) Q)) from by
      have := O.add_le_add _ _ _ _ s2 (O.le_refl (K.add (K.neg (K.mul (cN K m) (K.add K.one (K.neg Q)))) (K.neg (K.mul (K.mul (cN K m) (K.add K.one (K.neg Q))) Q))))
      rw [show K.add (K.mul (K.mul (cN K m) (K.add K.one (K.neg Q))) Q) (K.add (K.neg (K.mul (cN K m) (K.add K.one (K.neg Q)))) (K.neg (K.mul (K.mul (cN K m) (K.add K.one (K.neg Q))) Q)))
          = K.neg (K.mul (cN K m) (K.add K.one (K.neg Q))) by lib_ring,
        show K.add (K.mul (cN K m) (K.add K.one (K.neg Q))) (K.add (K.neg (K.mul (cN K m) (K.add K.one (K.neg Q)))) (K.neg (K.mul (K.mul (cN K m) (K.add K.one (K.neg Q))) Q)))
          = K.neg (K.mul (K.mul (cN K m) (K.add K.one (K.neg Q))) Q) by lib_ring] at this
      exact this))
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s3 (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) s1))
    · rw [cN_add, SU2CharExp.cN_one]; lib_ring
    · lib_ring

open TripleCoef in
/-- (1 − Q²)·Σ_{k<N} Q^{2k+1} = Q − Q^{2N+1} -/
theorem asum (Q : R) : ∀ N, K.mul (K.add K.one (K.neg (K.mul Q Q))) (QBinom.sumN K (aQ K Q) N)
    = K.add Q (K.neg (pwR K Q (2 * N + 1)))
  | 0 => by show K.mul _ K.zero = K.add Q (K.neg (K.mul K.one Q)); lib_ring
  | N + 1 => by
    show K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add (QBinom.sumN K (aQ K Q) N) (pwR K Q (2 * N + 1))) = K.add Q (K.neg (pwR K Q (2 * (N + 1) + 1)))
    rw [show 2 * (N + 1) + 1 = (2 * N + 1) + 2 by lib_nat, GKS.pwR_add K Q (2 * N + 1) 2,
      show K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add (QBinom.sumN K (aQ K Q) N) (pwR K Q (2 * N + 1)))
        = K.add (K.mul (K.add K.one (K.neg (K.mul Q Q))) (QBinom.sumN K (aQ K Q) N)) (K.mul (K.add K.one (K.neg (K.mul Q Q))) (pwR K Q (2 * N + 1))) by lib_ring,
      asum Q N, show pwR K Q 2 = K.mul Q Q by show K.mul (K.mul K.one Q) Q = _; rw [K.one_mul]]
    lib_ring

open TripleMom TripleCoef in
/-- **θ₄ condition, N-free**: 3(1−x)^{2J}((1−Q)²(1−Q²) + 4) ≤ m′(1−Q)²(1−Q²) ⇒ 3·P⁻_N X ≤ m′ (any N ≥ J) -/
theorem theta4b (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q x mg : R) (hQ0 : O.le K.zero Q)
    (hQ1 : O.le Q K.one) (hQne : Q ≠ K.one) (hqne : K.mul Q Q ≠ K.one) (hx0 : O.le K.zero x) (J j : Nat)
    (hx : ∀ k, k < J → O.le x (aQ K Q k))
    (hP : O.le (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (pwR K (K.add K.one (K.neg x)) (J + J))
        (K.add (K.mul (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q))) (K.add K.one (K.neg (K.mul Q Q))))
          (K.mul (K.add K.one K.one) (K.add K.one K.one)))))
      (K.mul mg (K.mul (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q))) (K.add K.one (K.neg (K.mul Q Q)))))) :
    O.le (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (Pp K (K.neg K.one) (aQ K Q) (J + j))
        (K.add K.one (K.neg (K.mul (K.add K.one (K.mul Q Q)) (Lp K O F (K.neg K.one) (aQ K Q) (J + j)))))))
      mg := by
  obtain ⟨pl, P0⟩ := PL_le2 K O F h1 h10 Q hQ0 hQ1 hQne (J + j)
  have as := asum K Q (J + j)
  have pm := (Pp_mono K O h1 Q hQ0 hQ1 J j).1
  have pj := Pp_le K O h1 Q x hQ0 hQ1 hx0 J hx
  have q2 : O.le (K.mul Q Q) K.one := by
    have := O.mul_le_mul_right _ _ _ hQ1 hQ0; rw [K.one_mul] at this; exact O.le_trans _ _ _ this hQ1
  have E0 : O.le K.zero (K.add K.one (K.neg (K.mul Q Q))) := QBinomBd.one_sub_nn K O _ q2
  have D0 : O.le K.zero (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q))) := QuatUnit.sq_nn K O _
  have nz : ∀ y : R, O.le K.zero y → y ≠ K.zero → K.mul y y ≠ K.zero := fun y hy hne e => hne (O.pos_mul_eq_zero _ _ hy hne e)
  have yne : K.add K.one (K.neg Q) ≠ K.zero := fun h => hQne (by
    have : Q = K.add K.one (K.neg (K.add K.one (K.neg Q))) := by lib_ring
    rw [this, h]; lib_ring)
  have Ene : K.add K.one (K.neg (K.mul Q Q)) ≠ K.zero := fun h => hqne (by
    have : K.mul Q Q = K.add K.one (K.neg (K.add K.one (K.neg (K.mul Q Q)))) := by lib_ring
    rw [this, h]; lib_ring)
  have Dne := nz _ (QBinomBd.one_sub_nn K O _ hQ1) yne
  have DEne : K.mul (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q))) (K.add K.one (K.neg (K.mul Q Q))) ≠ K.zero := by
    intro e; exact Ene (O.pos_mul_eq_zero _ _ D0 Dne e)
  apply GridQ.cancel K O F _ _ _ (O.mul_nonneg _ _ D0 E0) DEne
  have Aq : O.le (K.mul (K.add K.one (K.neg (K.mul Q Q))) (QBinom.sumN K (aQ K Q) (J + j))) K.one := by
    rw [as]; exact O.le_trans _ _ _ (AltSum.sub_le K O Q _ (AreaLower.pw_nn K O Q hQ0 h1 _)) hQ1
  generalize Pp K (K.neg K.one) (aQ K Q) (J + j) = P at pl P0 pm ⊢
  generalize Lp K O F (K.neg K.one) (aQ K Q) (J + j) = L at pl ⊢
  generalize QBinom.sumN K (aQ K Q) (J + j) = A at pl Aq
  generalize K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q)) = D at pl D0 hP ⊢
  generalize K.add K.one (K.neg (K.mul Q Q)) = E at Aq E0 hP ⊢
  generalize pwR K (K.add K.one (K.neg x)) (J + J) = B at pj hP
  generalize Pp K (K.neg K.one) (aQ K Q) J = PJ at pm pj
  have PB := O.le_trans _ _ _ pm pj
  have t0 : O.le K.zero (K.add K.one K.one) := Lambert.one_pos K O h1 _ h1
  have three0 : O.le K.zero (K.add (K.add K.one K.one) K.one) := by have := O.add_le_add _ _ _ _ t0 h1; rw [K.zero_add] at this; exact this
  have oq0 : O.le K.zero (K.add K.one (K.mul Q Q)) := Lambert.one_pos K O h1 _ (O.mul_nonneg _ _ hQ0 hQ0)
  have one_q : O.le (K.add K.one (K.mul Q Q)) (K.add K.one K.one) := O.add_le_add _ _ _ _ (O.le_refl _) q2
  -- E·D·P(−L) ≤ E·2A·P = 2P·(EA) ≤ 2P
  have u1 := O.mul_le_mul_right _ _ _ pl E0
  have u2 := O.mul_le_mul_right _ _ _ Aq (O.mul_nonneg _ _ t0 P0)
  -- (1+q)·(stuff) ≤ 2·stuff
  have W0 : O.le K.zero (K.mul (K.mul (K.add K.one K.one) P) K.one) := O.mul_nonneg _ _ (O.mul_nonneg _ _ t0 P0) h1
  have u3 := O.mul_le_mul_right _ _ _ one_q W0
  have DE0 : O.le K.zero (K.add (K.mul D E) (K.mul (K.add K.one K.one) (K.add K.one K.one))) := by
    have := O.add_le_add _ _ _ _ (O.mul_nonneg _ _ D0 E0) (O.mul_nonneg _ _ t0 t0); rw [K.zero_add] at this; exact this
  have e1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ three0 oq0) (AltSum.le_sub K O _ _ u1)
  have e2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ three0 oq0) (AltSum.le_sub K O _ _ u2)
  have e3 := O.mul_nonneg _ _ three0 (AltSum.le_sub K O _ _ u3)
  have e4 := O.mul_nonneg _ _ (O.mul_nonneg _ _ three0 DE0) (AltSum.le_sub K O _ _ PB)
  have e5 := AltSum.le_sub K O _ _ hP
  have tot := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ e1 e2) e3) e4) e5
  rw [K.zero_add, K.zero_add, K.zero_add, K.zero_add] at tot
  have := O.add_le_add _ _ _ _ tot (O.le_refl (K.mul (K.mul D E) (K.mul (K.add (K.add K.one K.one) K.one)
    (K.mul P (K.add K.one (K.neg (K.mul (K.add K.one (K.mul Q Q)) L)))))))
  rw [K.zero_add] at this
  refine O.le_trans _ _ _ this (TripleE.le_of_eq' K O _ _ ?_)
  lib_ring

open TripleMom TripleCoef in
/-- **big_q with N-free power–polynomial hypotheses** -/
theorem big_q3 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q x : R) (hQ0 : O.le K.zero Q)
    (hQ1 : O.le Q K.one) (hQ : Q ≠ K.zero) (hQne : Q ≠ K.one) (hqne : K.mul Q Q ≠ K.one) (hx0 : O.le K.zero x)
    (n r J j : Nat) (hN : 2 * (n + r) + 1 = J + j) (hx : ∀ k, k < J → O.le x (aQ K Q k))
    (hc : TripleH.CondP K O Q n)
    (hP : O.le (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (pwR K (K.add K.one (K.neg x)) (J + J))
        (K.add (K.mul (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q))) (K.add K.one (K.neg (K.mul Q Q))))
          (K.mul (K.add K.one K.one) (K.add K.one K.one)))))
      (K.mul (K.add (K.add (F.inv (K.add K.one Q)) (F.inv (K.add K.one Q))) (K.neg K.one))
        (K.mul (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q))) (K.add K.one (K.neg (K.mul Q Q))))))
    (hB : O.le (K.mul (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.add K.one K.one) (K.add K.one K.one)))
        (K.mul (pwR K (K.mul Q Q) (2 * r)) (cN K (n * ((2 * n + 1) * (4 * (n * (n + 1))))))))
      (K.add (K.add (F.inv (K.add K.one Q)) (F.inv (K.add K.one Q))) (K.neg K.one)))
    (hC : O.le (K.mul (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.add K.one K.one) (K.add K.one K.one)))
        (K.add (SmallQ.tP K Q n) (SmallQ.tP K Q n)))
      (K.add (K.add (F.inv (K.add K.one Q)) (F.inv (K.add K.one Q))) (K.neg K.one))) :
    O.le (SmallQ.sumF K (SmallQ.tN K Q) 0 n) (SmallQ.sumF K (SmallQ.tP K Q) 0 n) := by
  have hA := theta4b K O F h1 h10 Q x _ hQ0 hQ1 hQne hqne hx0 J j hx hP
  rw [← hN] at hA
  apply TripleH.big_q K O F h1 h10 Q hQ0 hQ1 hQ hQne hqne n r (TripleH.margin_nn K O F h1 h10 Q hQ0 hQ1) hc hA _ hC
  have sb := sumB_le K O h1 Q hQ0 hQ1 n
  have q0 : O.le K.zero (pwR K (K.mul Q Q) (2 * r)) := AreaLower.pw_nn K O _ (O.mul_nonneg _ _ hQ0 hQ0) h1 _
  have t0 : O.le K.zero (K.add K.one K.one) := Lambert.one_pos K O h1 _ h1
  have c0 : O.le K.zero (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.add K.one K.one) (K.add K.one K.one))) :=
    O.mul_nonneg _ _ (by have := O.add_le_add _ _ _ _ t0 h1; rw [K.zero_add] at this; exact this) (O.mul_nonneg _ _ t0 t0)
  have s1 := O.mul_le_mul_right _ _ _ sb q0
  rw [K.mul_comm _ (pwR K (K.mul Q Q) (2 * r)), K.mul_comm (cN K _) (pwR K (K.mul Q Q) (2 * r))] at s1
  have s2 := O.mul_le_mul_right _ _ _ s1 c0
  rw [K.mul_comm _ (K.mul (K.add (K.add K.one K.one) K.one) _), K.mul_comm (K.mul (pwR K (K.mul Q Q) (2 * r)) _) (K.mul (K.add (K.add K.one K.one) K.one) _)] at s2
  exact O.le_trans _ _ _ s2 hB

end Bern

#print axioms Bern.bern
#print axioms Bern.PL_le
#print axioms Bern.binom_lb
#print axioms Bern.binom_term
#print axioms Bern.Pp_le
#print axioms Bern.theta4
#print axioms Bern.sumB_le
#print axioms Bern.big_q2
#print axioms Bern.bern_lo
#print axioms Bern.PL_le2
#print axioms Bern.asum
#print axioms Bern.theta4b
#print axioms Bern.big_q3

/-
  ym/TripleE — T45, G44 (large-Q assembly): if the error budget
    P⁻·X + 4·Σ_{m<n}([2N,N] − [2N,N+2m+3])·tN(m) + 4·[2N,N]·Σ_{n≤m<M} tP(m) ≤ [2N,N]·(2/(1+Q) − 1)
  holds (N = 2M+1, X = 1 − (1+Q²)L⁻), then the truncated heat inequality Σ_{m<n} tN ≤ Σ_{m<n} tP holds.
  Lean 4 core only, no axioms.
-/
import ym.TripleA

namespace TripleE

open YMChain LinkIntegral SU2Char HeatPair TripleMom TripleCoef QBinom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem sumF_sumN (f : Nat → R) : ∀ n, SmallQ.sumF K f 0 n = sumN K f n := by
  have g : ∀ n m, SmallQ.sumF K f m n = sumN K (fun k => f (m + k)) n := by
    intro n
    induction n with
    | zero => intro m; rfl
    | succ n ih =>
      intro m
      show K.add (f m) (SmallQ.sumF K f (m + 1) n) = _
      rw [ih (m + 1), sumN_shift]
      congr 1
      exact sumN_ext K _ _ (fun k => by show f (m + 1 + k) = f (m + (k + 1)); rw [show m + 1 + k = m + (k + 1) by lib_nat]) n
  intro n; rw [g n 0]; exact sumN_ext K _ _ (fun k => by rw [Nat.zero_add]) n

/-- entries of the product list are nonnegative when the a_n are -/
theorem co_nn (h1 : O.le K.zero K.one) (a : Nat → R) (ha : ∀ n, O.le K.zero (a n)) : ∀ N j, O.le K.zero (co K (prodC K a N) j)
  | 0, 0 => h1
  | 0, _ + 1 => O.le_refl _
  | N + 1, j => by
    show O.le K.zero (co K (mulF K (a N) (prodC K a N)) j)
    have ih := co_nn h1 a ha N
    have b0 : O.le K.zero (K.add K.one (K.mul (a N) (a N))) := by
      have := O.add_le_add _ _ _ _ h1 (O.mul_nonneg _ _ (ha N) (ha N)); rw [K.zero_add] at this; exact this
    cases j with
    | zero => rw [TripleCoef.co_mulF0]; exact O.mul_nonneg _ _ (ha N) (ih 0)
    | succ j =>
      cases j with
      | zero =>
        rw [TripleCoef.co_mulF1]
        have := O.add_le_add _ _ _ _ (O.mul_nonneg _ _ (ha N) (ih 1)) (O.mul_nonneg _ _ b0 (ih 0)); rw [K.zero_add] at this; exact this
      | succ i =>
        rw [TripleCoef.co_mulF2]
        have s1 := O.add_le_add _ _ _ _ (O.mul_nonneg _ _ (ha N) (ih (i + 2))) (O.mul_nonneg _ _ b0 (ih (i + 1)))
        rw [K.zero_add] at s1
        have := O.add_le_add _ _ _ _ s1 (O.mul_nonneg _ _ (ha N) (ih i)); rw [K.zero_add] at this; exact this

theorem sumN_nn (f : Nat → R) (hf : ∀ j, O.le K.zero (f j)) : ∀ n, O.le K.zero (sumN K f n)
  | 0 => O.le_refl _
  | n + 1 => by have := O.add_le_add _ _ _ _ (sumN_nn f hf n) (hf n); rw [K.zero_add] at this; exact this

/-- one term of a nonnegative sum is below the sum -/
theorem term_le (f : Nat → R) (hf : ∀ j, O.le K.zero (f j)) (j : Nat) : ∀ r, O.le (f j) (sumN K f (j + r + 1))
  | 0 => by
    show O.le (f j) (K.add (sumN K f (j + 0)) (f (j + 0)))
    have := O.add_le_add _ _ _ _ (sumN_nn K O f hf (j + 0)) (O.le_refl (f j)); rw [K.zero_add] at this; exact this
  | r + 1 => by
    show O.le (f j) (K.add (sumN K f (j + (r + 1))) (f (j + (r + 1))))
    have := O.add_le_add _ _ _ _ (term_le f hf j r) (hf (j + (r + 1)))
    rw [DetChain.add_zero', show j + r + 1 = j + (r + 1) by lib_nat] at this; exact this

theorem sumN_mono_lt (f g : Nat → R) : ∀ M, (∀ m, m < M → O.le (f m) (g m)) → O.le (sumN K f M) (sumN K g M)
  | 0, _ => O.le_refl _
  | M + 1, h => O.add_le_add _ _ _ _ (sumN_mono_lt f g M (fun m hm => h m (Nat.lt_trans hm (Nat.lt_succ_self M))))
      (h M (Nat.lt_succ_self M))

/-- [2N, N+k] ≤ [2N, N] for k ≤ N -/
theorem G_le_center (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (q : R) (hq0 : O.le K.zero q)
    (hq1 : O.le q K.one) (hne : q ≠ K.one) (N k : Nat) (hk : k ≤ N) : O.le (G K q (2 * N) (N + k)) (G K q (2 * N) N) := by
  obtain ⟨u, hu⟩ := Nat.le.dest hk
  subst hu
  exact QBinomBd.central_hi K O F h1 h10 q hq0 hq1 hne k u

theorem le_of_eq' (a b : R) (h : a = b) : O.le a b := by rw [h]; exact O.le_refl _

/-- **large-Q assembly**: under the error budget, the truncated heat inequality holds -/
theorem assemble (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hQ1 : O.le Q K.one) (hQ : Q ≠ K.zero) (hQne : Q ≠ K.one) (hqne : K.mul Q Q ≠ K.one) (n r : Nat)
    (hm : O.le K.zero (K.add (K.add (F.inv (K.add K.one Q)) (F.inv (K.add K.one Q))) (K.neg K.one)))
    (H : O.le (K.add (K.add (K.mul (Pp K (K.neg K.one) (aQ K Q) (2 * (n + r) + 1))
        (K.add K.one (K.neg (K.mul (K.add K.one (K.mul Q Q)) (Lp K O F (K.neg K.one) (aQ K Q) (2 * (n + r) + 1))))))
        (K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (sumN K (fun m => K.mul
          (K.add (G K (K.mul Q Q) (2 * (2 * (n + r) + 1)) (2 * (n + r) + 1)) (K.neg (G K (K.mul Q Q) (2 * (2 * (n + r) + 1)) (2 * (n + r) + 1 + (2 * m + 3)))))
          (SmallQ.tN K Q m)) n)))
        (K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.mul (G K (K.mul Q Q) (2 * (2 * (n + r) + 1)) (2 * (n + r) + 1))
          (sumN K (fun k => SmallQ.tP K Q (n + k)) r))))
      (K.mul (G K (K.mul Q Q) (2 * (2 * (n + r) + 1)) (2 * (n + r) + 1)) (K.add (K.add (F.inv (K.add K.one Q)) (F.inv (K.add K.one Q))) (K.neg K.one)))) :
    O.le (SmallQ.sumF K (SmallQ.tN K Q) 0 n) (SmallQ.sumF K (SmallQ.tP K Q) 0 n) := by
  -- names
  have hq0 : O.le K.zero (K.mul Q Q) := O.mul_nonneg _ _ hQ0 hQ0
  have hq1 : O.le (K.mul Q Q) K.one := by
    have := O.mul_le_mul_right _ _ _ hQ1 hQ0; rw [K.one_mul] at this; exact O.le_trans _ _ _ this hQ1
  have heat := TripleA.twoT_heat K O F h1 h10 Q hQ hq0 hq1 hqne (n + r)
  have lo := TripleT.twoT_lo K O F h1 h10 Q hQ0 hQ1 hQne (2 * (n + r) + 1)
  rw [heat] at lo
  -- P⁺ ≥ G0
  have Pge : O.le (G K (K.mul Q Q) (2 * (2 * (n + r) + 1)) (2 * (n + r) + 1)) (Pp K K.one (aQ K Q) (2 * (n + r) + 1)) := by
    have nm := (TripleT.norm_moments K O F K.one (K.one_mul _) (aQ K Q) (fun k => by
      unfold TripleMom.sq; rw [K.one_mul]; intro e
      have a0 := AreaLower.pw_nn K O Q hQ0 h1 (2 * k + 1)
      exact Lambert.pos_ne K O h10 h1 _ a0 (O.pos_mul_eq_zero _ _ (Lambert.one_pos K O h1 _ a0) (Lambert.pos_ne K O h10 h1 _ a0) e))
      (2 * (n + r) + 1)).1
    rw [SU2Strong4D.pw_one, K.one_mul] at nm
    rw [← nm]
    unfold M0
    rw [TripleA.dot_sumN, TripleA.len_prodC]
    have cn := TripleA.cext K O F h10 Q hQ (2 * (n + r) + 1) 0
    rw [show 2 * (n + r) + 1 + 0 = 2 * (n + r) + 1 from rfl, show pwR K Q (0 * 0) = K.one from rfl, show K.mul (G K (K.mul Q Q) (2 * (2 * (n + r) + 1)) (2 * (n + r) + 1)) K.one = G K (K.mul Q Q) (2 * (2 * (n + r) + 1)) (2 * (n + r) + 1) by rw [K.mul_comm, K.one_mul]] at cn
    have t := term_le K O (fun j => K.mul (co K (prodC K (aQ K Q) (2 * (n + r) + 1)) j) (pwR K K.one (0 + j)))
      (fun j => O.mul_nonneg _ _ (co_nn K O h1 _ (fun k => AreaLower.pw_nn K O Q hQ0 h1 _) _ j) (by rw [SU2Strong4D.pw_one]; exact h1))
      (2 * (n + r) + 1) (2 * (n + r) + 1)
    rw [show 2 * (n + r) + 1 + (2 * (n + r) + 1) + 1 = 2 * (2 * (n + r) + 1) + 1 by lib_nat] at t
    show O.le _ (sumN K (fun j => K.mul (co K (prodC K (aQ K Q) (2 * (n + r) + 1)) j) (pwR K K.one (0 + j))) (2 * (2 * (n + r) + 1) + 1))
    refine O.le_trans _ _ _ ?_ t
    show O.le _ (K.mul (co K (prodC K (aQ K Q) (2 * (n + r) + 1)) (2 * (n + r) + 1)) (pwR K K.one (0 + (2 * (n + r) + 1))))
    rw [SU2Strong4D.pw_one, K.mul_comm _ K.one, K.one_mul, cn]; exact O.le_refl _
  -- index facts
  have idx : ∀ m, m < n + r → 2 * m + 2 ≤ 2 * (n + r) + 1 ∧ 2 * m + 3 ≤ 2 * (n + r) + 1 := fun m hm => by
    obtain ⟨d, hd⟩ := Nat.le.dest hm
    rw [← hd]
    exact ⟨Nat.le.intro (k := 2 * d + 1) (by lib_nat), Nat.le.intro (k := 2 * d) (by lib_nat)⟩
  have Gp_le : ∀ m, m < n + r → O.le (G K (K.mul Q Q) (2 * (2 * (n + r) + 1)) (2 * (n + r) + 1 + (2 * m + 2)))
      (G K (K.mul Q Q) (2 * (2 * (n + r) + 1)) (2 * (n + r) + 1)) := fun m hm =>
    G_le_center K O F h1 h10 _ hq0 hq1 hqne _ _ (idx m hm).1
  have Gnn : ∀ a b, O.le K.zero (G K (K.mul Q Q) a b) := fun a b => QBinomBd.G_nn K O h1 _ hq0 a b
  have tPn : ∀ m, O.le K.zero (SmallQ.tP K Q m) := fun m => SmallQ.tP_nn K O h1 Q hQ0 m
  have tNn : ∀ m, O.le K.zero (SmallQ.tN K Q m) := fun m => SmallQ.tN_nn K O h1 Q hQ0 m
  have G0ge : O.le K.one (G K (K.mul Q Q) (2 * (2 * (n + r) + 1)) (2 * (n + r) + 1)) := by
    have := QBinomBd.G_ge_one K O h1 (K.mul Q Q) hq0 (2 * (n + r) + 1) (2 * (n + r) + 1)
    rw [show 2 * (2 * (n + r) + 1) = 2 * (n + r) + 1 + (2 * (n + r) + 1) by lib_nat]; exact this
  rw [sumF_sumN, sumF_sumN]
  rw [TripleA.sumN_split K _ n r] at lo
  -- (a) Σ_{m<n} Gp tP ≤ G0 Σ tP
  have ia : O.le (sumN K (fun m => K.mul (G K (K.mul Q Q) (2 * (2 * (n + r) + 1)) (2 * (n + r) + 1 + (2 * m + 2))) (SmallQ.tP K Q m)) n)
      (K.mul (G K (K.mul Q Q) (2 * (2 * (n + r) + 1)) (2 * (n + r) + 1)) (sumN K (SmallQ.tP K Q) n)) := by
    rw [← sumN_mul]
    exact sumN_mono_lt K O _ _ n (fun m hm => O.mul_le_mul_right _ _ _ (Gp_le m (Nat.lt_of_lt_of_le hm (Nat.le_add_right n r))) (tPn m))
  -- (b) tail ≤ G0 Σ tP
  have ib : O.le (sumN K (fun k => K.add (K.mul (G K (K.mul Q Q) (2 * (2 * (n + r) + 1)) (2 * (n + r) + 1 + (2 * (n + k) + 2))) (SmallQ.tP K Q (n + k)))
        (K.neg (K.mul (G K (K.mul Q Q) (2 * (2 * (n + r) + 1)) (2 * (n + r) + 1 + (2 * (n + k) + 3))) (SmallQ.tN K Q (n + k))))) r)
      (K.mul (G K (K.mul Q Q) (2 * (2 * (n + r) + 1)) (2 * (n + r) + 1)) (sumN K (fun k => SmallQ.tP K Q (n + k)) r)) := by
    rw [← sumN_mul]
    apply sumN_mono_lt K O _ _ r
    intro k hk
    have g := O.mul_le_mul_right _ _ _ (Gp_le (n + k) (Nat.add_lt_add_left hk n)) (tPn (n + k))
    have z := O.mul_nonneg _ _ (Gnn (2 * (2 * (n + r) + 1)) (2 * (n + r) + 1 + (2 * (n + k) + 3))) (tNn (n + k))
    have := O.add_le_add _ _ _ _ g (AltSum.sub_le K O K.zero _ z)
    rw [show K.add K.zero (K.neg (K.mul (G K (K.mul Q Q) (2 * (2 * (n + r) + 1)) (2 * (n + r) + 1 + (2 * (n + k) + 3))) (SmallQ.tN K Q (n + k))))
        = K.neg (K.mul (G K (K.mul Q Q) (2 * (2 * (n + r) + 1)) (2 * (n + r) + 1 + (2 * (n + k) + 3))) (SmallQ.tN K Q (n + k))) by lib_ring,
      DetChain.add_zero'] at this
    exact this
  -- (c) identity for the first n terms
  have ic : sumN K (fun m => K.add (K.mul (G K (K.mul Q Q) (2 * (2 * (n + r) + 1)) (2 * (n + r) + 1 + (2 * m + 2))) (SmallQ.tP K Q m))
        (K.neg (K.mul (G K (K.mul Q Q) (2 * (2 * (n + r) + 1)) (2 * (n + r) + 1 + (2 * m + 3))) (SmallQ.tN K Q m)))) n
      = K.add (sumN K (fun m => K.mul (G K (K.mul Q Q) (2 * (2 * (n + r) + 1)) (2 * (n + r) + 1 + (2 * m + 2))) (SmallQ.tP K Q m)) n)
        (K.add (sumN K (fun m => K.mul (K.add (G K (K.mul Q Q) (2 * (2 * (n + r) + 1)) (2 * (n + r) + 1))
            (K.neg (G K (K.mul Q Q) (2 * (2 * (n + r) + 1)) (2 * (n + r) + 1 + (2 * m + 3))))) (SmallQ.tN K Q m)) n)
          (K.neg (K.mul (G K (K.mul Q Q) (2 * (2 * (n + r) + 1)) (2 * (n + r) + 1)) (sumN K (SmallQ.tN K Q) n)))) := by
    rw [← sumN_mul, TripleA.neg_sumN, ← sumN_add, ← sumN_add]
    exact sumN_ext K _ _ (fun m => by lib_ring) n
  rw [ic] at lo
  have mP := O.mul_le_mul_right _ _ _ Pge hm
  generalize G K (K.mul Q Q) (2 * (2 * (n + r) + 1)) (2 * (n + r) + 1) = G0 at H mP G0ge ia ib lo ⊢
  generalize sumN K (fun m => K.mul (G K (K.mul Q Q) (2 * (2 * (n + r) + 1)) (2 * (n + r) + 1 + (2 * m + 2))) (SmallQ.tP K Q m)) n = A1 at ia lo
  generalize sumN K (fun k => K.add (K.mul (G K (K.mul Q Q) (2 * (2 * (n + r) + 1)) (2 * (n + r) + 1 + (2 * (n + k) + 2))) (SmallQ.tP K Q (n + k)))
        (K.neg (K.mul (G K (K.mul Q Q) (2 * (2 * (n + r) + 1)) (2 * (n + r) + 1 + (2 * (n + k) + 3))) (SmallQ.tN K Q (n + k))))) r = B at ib lo
  generalize sumN K (fun m => K.mul (K.add G0 (K.neg (G K (K.mul Q Q) (2 * (2 * (n + r) + 1)) (2 * (n + r) + 1 + (2 * m + 3))))) (SmallQ.tN K Q m)) n = E1 at H lo
  generalize sumN K (fun k => SmallQ.tP K Q (n + k)) r = E2 at H ib
  generalize sumN K (SmallQ.tP K Q) n = SP at ia ⊢
  generalize sumN K (SmallQ.tN K Q) n = SN at lo ⊢
  generalize Pp K K.one (aQ K Q) (2 * (n + r) + 1) = Pp1 at mP lo
  generalize K.mul (Pp K (K.neg K.one) (aQ K Q) (2 * (n + r) + 1))
    (K.add K.one (K.neg (K.mul (K.add K.one (K.mul Q Q)) (Lp K O F (K.neg K.one) (aQ K Q) (2 * (n + r) + 1))))) = PX at H lo
  generalize K.add (K.add (F.inv (K.add K.one Q)) (F.inv (K.add K.one Q))) (K.neg K.one) = mg at H mP lo hm
  -- nonneg pieces
  have t0 : O.le K.zero (K.add K.one K.one) := by have := O.add_le_add _ _ _ _ h1 h1; rw [K.zero_add] at this; exact this
  have four0 : O.le K.zero (K.mul (K.add K.one K.one) (K.add K.one K.one)) := O.mul_nonneg _ _ t0 t0
  have four1 : O.le K.one (K.mul (K.add K.one K.one) (K.add K.one K.one)) := by
    have t3 : O.le K.zero (K.add (K.add K.one K.one) K.one) := by have := O.add_le_add _ _ _ _ t0 h1; rw [K.zero_add] at this; exact this
    have := O.add_le_add _ _ _ _ (O.le_refl K.one) t3
    rw [DetChain.add_zero', show K.add K.one (K.add (K.add K.one K.one) K.one) = K.mul (K.add K.one K.one) (K.add K.one K.one) by lib_ring] at this
    exact this
  generalize K.mul (K.add K.one K.one) (K.add K.one K.one) = four at four0 four1 H lo
  have n1 : O.le K.zero (K.mul four (K.add (K.mul G0 SP) (K.neg A1))) := O.mul_nonneg _ _ four0 (AltSum.le_sub K O _ _ ia)
  have n2 : O.le K.zero (K.mul four (K.add (K.mul G0 E2) (K.neg B))) := O.mul_nonneg _ _ four0 (AltSum.le_sub K O _ _ ib)
  have n3 := AltSum.le_sub K O _ _ lo
  have n4 := AltSum.le_sub K O _ _ mP
  have n5 := AltSum.le_sub K O _ _ H
  have tot := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ n1 n2) n3) n4) n5
  rw [K.zero_add, K.zero_add, K.zero_add, K.zero_add] at tot
  have G0pos : O.le K.zero G0 := O.le_trans _ _ _ h1 G0ge
  have c0 : O.le K.zero (K.mul four G0) := O.mul_nonneg _ _ four0 G0pos
  have cne : K.mul four G0 ≠ K.zero := by
    intro e
    have f0 : four ≠ K.zero := fun h => h10 (O.le_antisymm _ _ (by rw [← h]; exact four1) h1)
    have g0 := O.pos_mul_eq_zero _ _ four0 f0 e
    rw [g0] at G0ge; exact h10 (O.le_antisymm _ _ G0ge h1)
  apply GridQ.cancel K O F (K.mul four G0) _ _ c0 cne
  have := O.add_le_add _ _ _ _ tot (O.le_refl (K.mul (K.mul four G0) SN))
  rw [K.zero_add] at this
  refine O.le_trans _ _ _ this (le_of_eq' K O _ _ ?_)
  lib_ring

end TripleE

#print axioms TripleE.sumF_sumN
#print axioms TripleE.co_nn
#print axioms TripleE.term_le
#print axioms TripleE.G_le_center
#print axioms TripleE.assemble

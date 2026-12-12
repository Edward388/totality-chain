/-
  ym/TripleH — T45, G44 (error budget pieces): tail of the positive heat terms. If 2(n+2)² Q^{8n+12} ≤ (n+1)² then
  tP(m+1) ≤ tP(m)/2 for all m ≥ n, hence Σ_{k<r} tP(n+k) ≤ 2 tP(n). Lean 4 core only, no axioms.
-/
import ym.TripleE

namespace TripleH

open YMChain LinkIntegral SU2Char SmallQ QBinom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def CondP (Q : R) (m : Nat) : Prop :=
  O.le (K.mul (cN K (2 * ((m + 2) * (m + 2)))) (pwR K Q (8 * m + 12))) (cN K ((m + 1) * (m + 1)))

theorem ratioP (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (m : Nat) (hc : CondP K O Q m) :
    O.le (K.add (tP K Q (m + 1)) (tP K Q (m + 1))) (tP K Q m) := by
  unfold CondP at hc
  unfold tP
  rw [show 4 * ((m + 1 + 1) * (m + 1 + 1)) + 2 = (4 * ((m + 1) * (m + 1)) + 2) + (8 * m + 12) by lib_nat, GKS.pwR_add,
    show cN K (4 * ((m + 1 + 1) * (m + 1 + 1))) = K.mul (cN K 2) (cN K (2 * ((m + 2) * (m + 2)))) by rw [← SU2CharExp.cN_mul]; congr 1; lib_nat,
    show cN K (4 * ((m + 1) * (m + 1))) = K.mul (cN K 4) (cN K ((m + 1) * (m + 1))) by rw [← SU2CharExp.cN_mul]]
  have nX := AreaLower.pw_nn K O Q hQ0 h1 (4 * ((m + 1) * (m + 1)) + 2)
  have s := O.mul_le_mul_right _ _ _ hc (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 4) nX)
  have e4 : cN K 4 = K.mul (cN K 2) (cN K 2) := by rw [← SU2CharExp.cN_mul]
  have e2 : cN K 2 = K.add K.one K.one := by rw [show (2 : Nat) = 1 + 1 from rfl, cN_add, SU2CharExp.cN_one]
  rw [e4, e2] at s ⊢
  generalize pwR K Q (4 * ((m + 1) * (m + 1)) + 2) = X at s nX ⊢
  generalize pwR K Q (8 * m + 12) = Y at s ⊢
  generalize cN K (2 * ((m + 2) * (m + 2))) = A at s ⊢
  generalize cN K ((m + 1) * (m + 1)) = B at s ⊢
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s (TripleE.le_of_eq' K O _ _ ?_))
  · lib_ring
  · lib_ring

theorem condP_up (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hQ1 : O.le Q K.one) (n : Nat) (H : CondP K O Q n) : ∀ j, CondP K O Q (n + j) := by
  intro j
  unfold CondP at H ⊢
  refine GridQ.cancel K O F (cN K ((n + 1) * (n + 1))) _ _ (SU2CharExp.cN_nn K O h1 _)
    (by rw [show (n + 1) * (n + 1) = n * n + 2 * n + 1 by lib_nat]; exact GridQ.cN_pos K O h1 h10 _) ?_
  have nat : (n + 1) * (n + 1) * (2 * ((n + j + 2) * (n + j + 2))) ≤ (n + j + 1) * (n + j + 1) * (2 * ((n + 2) * (n + 2))) :=
    Nat.le.intro (k := 2 * (2 * ((n + 1) * (n + j + 2)) * j + j * j)) (by lib_nat)
  have c1 := SU2CharExp.cN_mono K O h1 _ _ nat
  rw [SU2CharExp.cN_mul K ((n + 1) * (n + 1)), SU2CharExp.cN_mul K ((n + j + 1) * (n + j + 1))] at c1
  have qm : O.le (pwR K Q (8 * (n + j) + 12)) (pwR K Q (8 * n + 12)) := by
    rw [show 8 * (n + j) + 12 = (8 * n + 12) + 8 * j by lib_nat]; exact SmallQ.pw_anti K O h1 Q hQ0 hQ1 _ _
  have s1 := O.mul_le_mul_right _ _ _ c1 (AreaLower.pw_nn K O Q hQ0 h1 (8 * (n + j) + 12))
  have s2 := O.mul_le_mul_right _ _ _ qm (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 ((n + j + 1) * (n + j + 1))) (SU2CharExp.cN_nn K O h1 (2 * ((n + 2) * (n + 2)))))
  have s3 := O.mul_le_mul_right _ _ _ H (SU2CharExp.cN_nn K O h1 ((n + j + 1) * (n + j + 1)))
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s1 (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_)
    (O.le_trans _ _ _ s2 (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s3 (TripleE.le_of_eq' K O _ _ ?_))))))
  all_goals lib_ring

/-- **tail of the positive terms** -/
theorem tailP (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hQ1 : O.le Q K.one) (n : Nat) (H : CondP K O Q n) :
    ∀ r j, O.le (sumN K (fun k => tP K Q (n + j + k)) r) (K.add (tP K Q (n + j)) (tP K Q (n + j)))
  | 0, j => by
    show O.le K.zero _
    have := O.add_le_add _ _ _ _ (tP_nn K O h1 Q hQ0 (n + j)) (tP_nn K O h1 Q hQ0 (n + j)); rw [K.zero_add] at this; exact this
  | r + 1, j => by
    rw [sumN_shift]
    have ih := tailP F h1 h10 Q hQ0 hQ1 n H r (j + 1)
    have rt := ratioP K O h1 Q hQ0 (n + j) (condP_up K O F h1 h10 Q hQ0 hQ1 n H j)
    rw [show n + (j + 1) = n + j + 1 by lib_nat] at ih
    rw [Nat.add_zero]
    have e : sumN K (fun k => tP K Q (n + j + (k + 1))) r = sumN K (fun k => tP K Q (n + j + 1 + k)) r :=
      sumN_ext K _ _ (fun k => by rw [show n + j + (k + 1) = n + j + 1 + k by lib_nat]) r
    rw [e]
    exact O.add_le_add _ _ _ _ (O.le_refl _) (O.le_trans _ _ _ ih rt)

theorem sg_le (h1 : O.le K.zero K.one) (q : R) (hq0 : O.le K.zero q) (hq1 : O.le q K.one) (u : Nat) :
    ∀ k, O.le (QBinomBd.sg K q u k) (K.mul (cN K k) (pwR K q u))
  | 0 => by show O.le K.zero (K.mul K.zero _); rw [K.mul_comm, DetChain.mul_zero]; exact O.le_refl _
  | k + 1 => by
    show O.le (K.add (QBinomBd.sg K q u k) (pwR K q (u + k + 1))) (K.mul (cN K (k + 1)) (pwR K q u))
    have a := SmallQ.pw_anti K O h1 q hq0 hq1 u (k + 1)
    rw [show u + (k + 1) = u + k + 1 by lib_nat] at a
    have := O.add_le_add _ _ _ _ (sg_le h1 q hq0 hq1 u k) a
    rw [show K.add (K.mul (cN K k) (pwR K q u)) (pwR K q u) = K.mul (cN K (k + 1)) (pwR K q u) by
      rw [cN_add, SU2CharExp.cN_one]; lib_ring] at this
    exact this

/-- one weight defect: G₀ − [2N, N+k] ≤ G₀·k·q^u (N = k+u) -/
theorem defect (h1 : O.le K.zero K.one) (q : R) (hq0 : O.le K.zero q) (hq1 : O.le q K.one) (k u : Nat) :
    O.le (K.add (G K q (2 * (k + u)) (k + u)) (K.neg (G K q (2 * (k + u)) (k + u + k))))
      (K.mul (G K q (2 * (k + u)) (k + u)) (K.mul (cN K k) (pwR K q u))) := by
  have lo := QBinomBd.central_lo K O h1 q hq0 hq1 k u
  have w := QBinomBd.weier K O h1 q hq0 hq1 u k
  have sg := sg_le K O h1 q hq0 hq1 u k
  have G0 := QBinomBd.G_nn K O h1 q hq0 (2 * (k + u)) (k + u)
  generalize G K q (2 * (k + u)) (k + u) = A at lo G0 ⊢
  generalize G K q (2 * (k + u)) (k + u + k) = B at lo ⊢
  generalize QBinom.pr K q u k = P at lo w
  generalize QBinomBd.sg K q u k = S at w sg
  -- A − B ≤ A − P A = A (1 − P) ≤ A S ≤ A·k q^u
  have s1 := O.add_le_add _ _ _ _ (O.le_refl (K.add A (K.neg (K.mul P A)))) lo
  rw [show K.add (K.add A (K.neg (K.mul P A))) (K.mul P A) = A by lib_ring] at s1
  have s2 : O.le (K.add A (K.neg B)) (K.add A (K.neg (K.mul P A))) := by
    have := O.add_le_add _ _ _ _ s1 (O.le_refl (K.neg B))
    rw [show K.add (K.add (K.add A (K.neg (K.mul P A))) B) (K.neg B) = K.add A (K.neg (K.mul P A)) by lib_ring] at this; exact this
  have s3 : O.le (K.add K.one (K.neg P)) S := by
    have := O.add_le_add _ _ _ _ w (O.le_refl (K.add S (K.neg P)))
    rw [show K.add (K.add K.one (K.neg S)) (K.add S (K.neg P)) = K.add K.one (K.neg P) by lib_ring,
      show K.add P (K.add S (K.neg P)) = S by lib_ring] at this; exact this
  have s4 := O.mul_le_mul_right _ _ _ (O.le_trans _ _ _ s3 sg) G0
  rw [show K.mul (K.add K.one (K.neg P)) A = K.add A (K.neg (K.mul P A)) by lib_ring, K.mul_comm (K.mul (cN K k) (pwR K q u)) A] at s4
  exact O.le_trans _ _ _ s2 s4

/-- **weight error E1** ≤ G₀·q^{2r}·Σ_{m<n} (2m+3)·tN(m) -/
theorem E1_le (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (n r : Nat) :
    O.le (sumN K (fun m => K.mul (K.add (G K (K.mul Q Q) (2 * (2 * (n + r) + 1)) (2 * (n + r) + 1))
        (K.neg (G K (K.mul Q Q) (2 * (2 * (n + r) + 1)) (2 * (n + r) + 1 + (2 * m + 3))))) (tN K Q m)) n)
      (K.mul (K.mul (G K (K.mul Q Q) (2 * (2 * (n + r) + 1)) (2 * (n + r) + 1)) (pwR K (K.mul Q Q) (2 * r)))
        (sumN K (fun m => K.mul (cN K (2 * m + 3)) (tN K Q m)) n)) := by
  have hq0 : O.le K.zero (K.mul Q Q) := O.mul_nonneg _ _ hQ0 hQ0
  have hq1 : O.le (K.mul Q Q) K.one := by
    have := O.mul_le_mul_right _ _ _ hQ1 hQ0; rw [K.one_mul] at this; exact O.le_trans _ _ _ this hQ1
  rw [← sumN_mul]
  apply TripleE.sumN_mono_lt K O _ _ n
  intro m hm
  obtain ⟨d, hd⟩ := Nat.le.dest hm
  have e : 2 * (n + r) + 1 = (2 * m + 3) + (2 * d + 2 * r) := by rw [← hd]; lib_nat
  rw [e]
  have df := defect K O h1 (K.mul Q Q) hq0 hq1 (2 * m + 3) (2 * d + 2 * r)
  have qa : O.le (pwR K (K.mul Q Q) (2 * d + 2 * r)) (pwR K (K.mul Q Q) (2 * r)) := by
    rw [show 2 * d + 2 * r = 2 * r + 2 * d by lib_nat]; exact SmallQ.pw_anti K O h1 _ hq0 hq1 _ _
  have G0 := QBinomBd.G_nn K O h1 (K.mul Q Q) hq0 (2 * (2 * m + 3 + (2 * d + 2 * r))) (2 * m + 3 + (2 * d + 2 * r))
  have tn := SmallQ.tN_nn K O h1 Q hQ0 m
  have s1 := O.mul_le_mul_right _ _ _ df tn
  have s2 := O.mul_le_mul_right _ _ _ qa (O.mul_nonneg _ _ (O.mul_nonneg _ _ G0 (SU2CharExp.cN_nn K O h1 (2 * m + 3))) tn)
  refine O.le_trans _ _ _ s1 (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s2 (TripleE.le_of_eq' K O _ _ ?_)))
  · lib_ring
  · lib_ring

/-- **large-Q heat inequality from three explicit smallness conditions** -/
theorem big_q (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hQ1 : O.le Q K.one) (hQ : Q ≠ K.zero) (hQne : Q ≠ K.one) (hqne : K.mul Q Q ≠ K.one) (n r : Nat)
    (hm : O.le K.zero (K.add (K.add (F.inv (K.add K.one Q)) (F.inv (K.add K.one Q))) (K.neg K.one)))
    (hc : CondP K O Q n)
    (hA : O.le (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (TripleMom.Pp K (K.neg K.one) (TripleCoef.aQ K Q) (2 * (n + r) + 1))
        (K.add K.one (K.neg (K.mul (K.add K.one (K.mul Q Q)) (TripleMom.Lp K O F (K.neg K.one) (TripleCoef.aQ K Q) (2 * (n + r) + 1)))))))
      (K.add (K.add (F.inv (K.add K.one Q)) (F.inv (K.add K.one Q))) (K.neg K.one)))
    (hB : O.le (K.mul (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.add K.one K.one) (K.add K.one K.one)))
        (K.mul (pwR K (K.mul Q Q) (2 * r)) (sumN K (fun m => K.mul (cN K (2 * m + 3)) (tN K Q m)) n)))
      (K.add (K.add (F.inv (K.add K.one Q)) (F.inv (K.add K.one Q))) (K.neg K.one)))
    (hC : O.le (K.mul (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.add K.one K.one) (K.add K.one K.one)))
        (K.add (tP K Q n) (tP K Q n)))
      (K.add (K.add (F.inv (K.add K.one Q)) (F.inv (K.add K.one Q))) (K.neg K.one))) :
    O.le (SmallQ.sumF K (tN K Q) 0 n) (SmallQ.sumF K (tP K Q) 0 n) := by
  have hq0 : O.le K.zero (K.mul Q Q) := O.mul_nonneg _ _ hQ0 hQ0
  have G0ge : O.le K.one (G K (K.mul Q Q) (2 * (2 * (n + r) + 1)) (2 * (n + r) + 1)) := by
    have := QBinomBd.G_ge_one K O h1 (K.mul Q Q) hq0 (2 * (n + r) + 1) (2 * (n + r) + 1)
    rw [show 2 * (2 * (n + r) + 1) = 2 * (n + r) + 1 + (2 * (n + r) + 1) by lib_nat]; exact this
  have e1 := E1_le K O h1 Q hQ0 hQ1 n r
  have e2 := tailP K O F h1 h10 Q hQ0 hQ1 n hc r 0
  rw [Nat.add_zero] at e2
  apply TripleE.assemble K O F h1 h10 Q hQ0 hQ1 hQ hQne hqne n r hm
  generalize G K (K.mul Q Q) (2 * (2 * (n + r) + 1)) (2 * (n + r) + 1) = G0 at G0ge e1 ⊢
  generalize sumN K (fun m => K.mul (K.add G0 (K.neg (G K (K.mul Q Q) (2 * (2 * (n + r) + 1)) (2 * (n + r) + 1 + (2 * m + 3))))) (tN K Q m)) n = E1 at e1 ⊢
  generalize sumN K (fun k => tP K Q (n + k)) r = E2 at e2 ⊢
  generalize K.mul (TripleMom.Pp K (K.neg K.one) (TripleCoef.aQ K Q) (2 * (n + r) + 1))
    (K.add K.one (K.neg (K.mul (K.add K.one (K.mul Q Q)) (TripleMom.Lp K O F (K.neg K.one) (TripleCoef.aQ K Q) (2 * (n + r) + 1))))) = PX at hA ⊢
  generalize K.add (K.add (F.inv (K.add K.one Q)) (F.inv (K.add K.one Q))) (K.neg K.one) = mg at hm hA hB hC ⊢
  rw [show K.mul (K.mul G0 (pwR K (K.mul Q Q) (2 * r))) (sumN K (fun m => K.mul (cN K (2 * m + 3)) (tN K Q m)) n)
      = K.mul G0 (K.mul (pwR K (K.mul Q Q) (2 * r)) (sumN K (fun m => K.mul (cN K (2 * m + 3)) (tN K Q m)) n)) by lib_ring] at e1
  generalize K.mul (pwR K (K.mul Q Q) (2 * r)) (sumN K (fun m => K.mul (cN K (2 * m + 3)) (tN K Q m)) n) = W at hB e1
  generalize K.add (tP K Q n) (tP K Q n) = T2 at hC e2
  have t0 : O.le K.zero (K.add K.one K.one) := by have := O.add_le_add _ _ _ _ h1 h1; rw [K.zero_add] at this; exact this
  have three0 : O.le K.zero (K.add (K.add K.one K.one) K.one) := by have := O.add_le_add _ _ _ _ t0 h1; rw [K.zero_add] at this; exact this
  have four0 : O.le K.zero (K.mul (K.add K.one K.one) (K.add K.one K.one)) := O.mul_nonneg _ _ t0 t0
  have three1 : O.le K.one (K.add (K.add K.one K.one) K.one) := by
    have := O.add_le_add _ _ _ _ (O.le_refl K.one) t0
    rw [DetChain.add_zero', show K.add K.one (K.add K.one K.one) = K.add (K.add K.one K.one) K.one by lib_ring] at this; exact this
  generalize K.mul (K.add K.one K.one) (K.add K.one K.one) = four at four0 hB hC ⊢
  have G00 : O.le K.zero G0 := O.le_trans _ _ _ h1 G0ge
  have d1 := AltSum.le_sub K O _ _ hA
  have d2 : O.le K.zero (K.add (K.mul G0 mg) (K.neg mg)) := by
    have := O.mul_le_mul_right _ _ _ G0ge hm; rw [K.one_mul] at this; exact AltSum.le_sub K O _ _ this
  have d3 : O.le K.zero (K.add (K.mul G0 mg) (K.neg (K.mul G0 (K.mul (K.mul (K.add (K.add K.one K.one) K.one) four) W)))) := by
    have := O.mul_le_mul_right _ _ _ hB G00; rw [K.mul_comm _ G0, K.mul_comm _ G0] at this; exact AltSum.le_sub K O _ _ this
  have d4 : O.le K.zero (K.add (K.mul G0 mg) (K.neg (K.mul G0 (K.mul (K.mul (K.add (K.add K.one K.one) K.one) four) T2)))) := by
    have := O.mul_le_mul_right _ _ _ hC G00; rw [K.mul_comm _ G0, K.mul_comm _ G0] at this; exact AltSum.le_sub K O _ _ this
  have d5 := O.mul_nonneg _ _ (O.mul_nonneg _ _ three0 four0) (AltSum.le_sub K O _ _ e1)
  have d6 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ three0 four0) G00) (AltSum.le_sub K O _ _ e2)
  have tot := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ d1 d2) d3) d4) d5) d6
  rw [K.zero_add, K.zero_add, K.zero_add, K.zero_add, K.zero_add] at tot
  have tne : K.add (K.add K.one K.one) K.one ≠ K.zero := fun h => h10 (O.le_antisymm _ _ (by rw [← h]; exact three1) h1)
  apply GridQ.cancel K O F (K.add (K.add K.one K.one) K.one) _ _ three0 tne
  have := O.add_le_add _ _ _ _ tot (O.le_refl (K.mul (K.add (K.add K.one K.one) K.one) (K.add (K.add PX (K.mul four E1)) (K.mul four (K.mul G0 E2)))))
  rw [K.zero_add] at this
  refine O.le_trans _ _ _ this (TripleE.le_of_eq' K O _ _ ?_)
  lib_ring

/-- the Lambert margin is nonnegative: 2/(1+Q) − 1 ≥ 0 for 0 ≤ Q ≤ 1 -/
theorem margin_nn (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hQ1 : O.le Q K.one) : O.le K.zero (K.add (K.add (F.inv (K.add K.one Q)) (F.inv (K.add K.one Q))) (K.neg K.one)) := by
  have two0 := Lambert.one_pos K O h1 K.one h1
  have two_ne := Lambert.pos_ne K O h10 h1 K.one h1
  have le2 : O.le (K.add K.one Q) (K.add K.one K.one) := O.add_le_add _ _ _ _ (O.le_refl _) hQ1
  have ia := Lambert.inv_anti K O F _ _ (Lambert.one_pos K O h1 Q hQ0) (Lambert.pos_ne K O h10 h1 Q hQ0) two_ne le2
  have i2 := F.mul_inv _ two_ne
  have s := O.add_le_add _ _ _ _ ia ia
  rw [show K.add (F.inv (K.add K.one K.one)) (F.inv (K.add K.one K.one)) = K.mul (K.add K.one K.one) (F.inv (K.add K.one K.one)) by lib_ring, i2] at s
  exact AltSum.le_sub K O _ _ s

end TripleH

#print axioms TripleH.ratioP
#print axioms TripleH.condP_up
#print axioms TripleH.tailP
#print axioms TripleH.defect
#print axioms TripleH.E1_le
#print axioms TripleH.big_q
#print axioms TripleH.margin_nn

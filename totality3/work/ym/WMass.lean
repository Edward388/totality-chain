/-
  ym/WMass — T45, G78g route (B): the weighted mass W(X) = Σ_k (k+1) X_k (the class function at the identity).
  One coefficient is bounded by it, (n+1)X_n ≤ W(X) for X ≥ 0, and it is multiplicative under the bond-moving
  product (CgDim.cgc_dim). Used for length-independent error bounds. Lean 4 core only, no axioms.
-/
import ym.CgDim
import ym.HeadBound
import ym.TripleA

namespace WMass

open YMChain LinkIntegral SU2Char HeatPair MigdalCone

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- the weighted mass -/
def W (X : List R) : R := dot K 0 X (fun k => cN K (k + 1))

/-- dot with nonnegative entries and weights dominates one term: f(m+n)·X_n ≤ dot m X f -/
theorem dot_term (h1 : O.le K.zero K.one) (f : Nat → R) (hf : ∀ j, O.le K.zero (f j)) :
    ∀ (m : Nat) (X : List R), (∀ k, O.le K.zero (co K X k)) → ∀ n,
      O.le (K.mul (co K X n) (f (m + n))) (dot K m X f)
  | m, [], _, n => by
    show O.le (K.mul K.zero (f (m + n))) K.zero
    exact TripleE.le_of_eq' K O _ _ (by lib_ring)
  | m, x :: X, hX, 0 => by
    show O.le (K.mul x (f (m + 0))) (K.add (K.mul x (f m)) (dot K (m + 1) X f))
    have r := ConeBound.dot_nn K O f hf (m + 1) X (RatioStep.mem_nn K O X (fun k => hX (k + 1)))
    have := O.add_le_add _ _ _ _ (O.le_refl (K.mul x (f m))) r
    exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by rw [Nat.add_zero]; lib_ring)) this
  | m, x :: X, hX, n + 1 => by
    show O.le (K.mul (co K X n) (f (m + (n + 1)))) (K.add (K.mul x (f m)) (dot K (m + 1) X f))
    have ih := dot_term h1 f hf (m + 1) X (fun k => hX (k + 1)) n
    have x0 := O.mul_nonneg _ _ (hX 0) (hf m)
    have := O.add_le_add _ _ _ _ x0 ih
    rw [show m + (n + 1) = m + 1 + n by lib_nat]
    exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) this

/-- **one coefficient is bounded by the weighted mass**: (n+1)X_n ≤ W(X) for X ≥ 0 -/
theorem W_term (h1 : O.le K.zero K.one) (X : List R) (hX : ∀ k, O.le K.zero (co K X k)) (n : Nat) :
    O.le (K.mul (co K X n) (cN K (n + 1))) (W K X) := by
  have := dot_term K O h1 (fun k => cN K (k + 1)) (fun k => SU2CharExp.cN_nn K O h1 _) 0 X hX n
  rw [Nat.zero_add] at this
  exact this

/-- Σ_{t<N} g(m+t)·(m+t+1) two ways: over the listed values with the weight, or over dimL with g -/
theorem dot_listF_dimL (g : Nat → R) : ∀ N m, dot K m (ListRow.listF g m N) (fun k => cN K (k + 1))
    = dot K m (CgDim.dimL K m N) g
  | 0, m => rfl
  | N + 1, m => by
    show K.add (K.mul (g m) (cN K (m + 1))) (dot K (m + 1) (ListRow.listF g (m + 1) N) (fun k => cN K (k + 1)))
      = K.add (K.mul (cN K (m + 1)) (g m)) (dot K (m + 1) (CgDim.dimL K (m + 1) N) g)
    rw [dot_listF_dimL g N (m + 1)]
    lib_ring

/-- dimL can be extended by entries where g vanishes -/
theorem dot_dimL_snoc (g : Nat → R) : ∀ N m, g (m + N) = K.zero →
    dot K m (CgDim.dimL K m (N + 1)) g = dot K m (CgDim.dimL K m N) g
  | 0, m, h => by
    show K.add (K.mul (cN K (m + 1)) (g m)) K.zero = K.zero
    rw [show g m = K.zero from h]; lib_ring
  | N + 1, m, h => by
    show K.add (K.mul (cN K (m + 1)) (g m)) (dot K (m + 1) (CgDim.dimL K (m + 1) (N + 1)) g)
      = K.add (K.mul (cN K (m + 1)) (g m)) (dot K (m + 1) (CgDim.dimL K (m + 1) N) g)
    rw [dot_dimL_snoc g N (m + 1) (by rw [show m + 1 + N = m + (N + 1) by lib_nat]; exact h)]

/-- **W is multiplicative under the product list**: W(prodL X M) = W(X)² (X of length M + 2) -/
theorem W_prodL (X : List R) (M : Nat) (hX : X.length = M + 2) :
    W K (L1Full.prodL K X M) = K.mul (W K X) (W K X) := by
  unfold W L1Full.prodL
  rw [dot_listF_dimL K _ (2 * M + 3) 0,
    ← dot_dimL_snoc K _ (2 * M + 3) 0 (L1Full.cgc_far K X M hX (0 + (2 * M + 3)) (by rw [Nat.zero_add]; exact Nat.le_refl _))]
  exact CgDim.cgc_dim K X X (2 * M + 3 + 1) (by rw [hX]; exact Nat.le_of_eq (by lib_nat))

theorem co_dimL : ∀ (L m j : Nat), j < L → co K (CgDim.dimL K m L) j = cN K (m + j + 1)
  | 0, _, j, h => absurd h (Nat.not_lt_zero j)
  | L + 1, m, 0, _ => rfl
  | L + 1, m, j + 1, h => by
    show co K (CgDim.dimL K (m + 1) L) j = _
    rw [co_dimL L (m + 1) j (Nat.lt_of_succ_lt_succ h), show m + 1 + j + 1 = m + (j + 1) + 1 by lib_nat]

theorem co_dimL_out : ∀ (L m j : Nat), L ≤ j → co K (CgDim.dimL K m L) j = K.zero
  | 0, _, _, _ => rfl
  | L + 1, m, 0, h => absurd h (Nat.not_succ_le_zero L)
  | L + 1, m, j + 1, h => co_dimL_out L (m + 1) j (Nat.le_of_succ_le_succ h)

/-- cgc of nonnegative lists is nonnegative (any lengths) -/
theorem cgc_nn0 (h1 : O.le K.zero K.one) (a b : List R) (ha : ∀ k, O.le K.zero (co K a k))
    (hb : ∀ k, O.le K.zero (co K b k)) (t : Nat) : O.le K.zero (cgc K a b t) := by
  show O.le K.zero (dot K 0 a (fun j => dot K 0 b (fun k => cN K (Fusion.cg j k t))))
  exact ConeBound.dot_nn K O _ (fun j => ConeBound.dot_nn K O _ (fun k => SU2CharExp.cN_nn K O h1 _) 0 b
    (RatioStep.mem_nn K O b hb)) 0 a (RatioStep.mem_nn K O a ha)

/-- **one product coefficient is bounded by the masses**: (n+1)·cgc(a, b)_n ≤ W(a)·W(b) for a, b ≥ 0 -/
theorem cgc_term (h1 : O.le K.zero K.one) (a b : List R) (ha : ∀ k, O.le K.zero (co K a k))
    (hb : ∀ k, O.le K.zero (co K b k)) (n : Nat) :
    O.le (K.mul (cgc K a b n) (cN K (n + 1))) (K.mul (W K a) (W K b)) := by
  have hN : a.length + b.length ≤ a.length + b.length + n + 1 := Nat.le_trans (Nat.le_add_right _ n) (Nat.le_succ _)
  have dm := CgDim.cgc_dim K a b (a.length + b.length + n + 1) hN
  have dnn : ∀ k, O.le K.zero (co K (CgDim.dimL K 0 (a.length + b.length + n + 1)) k) := fun k => by
    cases Nat.lt_or_ge k (a.length + b.length + n + 1) with
    | inl h => rw [co_dimL K _ 0 k h]; exact SU2CharExp.cN_nn K O h1 _
    | inr h => rw [co_dimL_out K _ 0 k h]; exact O.le_refl _
  have t := dot_term K O h1 (cgc K a b) (cgc_nn0 K O h1 a b ha hb) 0 _ dnn n
  have hn : n < a.length + b.length + n + 1 := Nat.lt_succ_of_le (Nat.le_add_left n _)
  rw [co_dimL K _ 0 n hn, Nat.zero_add] at t
  unfold W
  rw [← dm]
  exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) t

/-- **ratio-decaying sums**: a_{m+1} ≤ ρ·a_m gives (1 − ρ)·Σ_{m<T} a_m + a_T ≤ a_0 (for every T) -/
theorem sum_ratio_le (a : Nat → R) (ρ : R) (hr : ∀ m, O.le (a (m + 1)) (K.mul ρ (a m))) :
    ∀ T, O.le (K.add (K.mul (K.add K.one (K.neg ρ)) (QBinom.sumN K a T)) (a T)) (a 0)
  | 0 => TripleE.le_of_eq' K O _ _ (by show K.add (K.mul (K.add K.one (K.neg ρ)) K.zero) (a 0) = a 0; lib_ring)
  | T + 1 => by
    have ih := sum_ratio_le a ρ hr T
    have s := O.add_le_add _ _ _ _ (O.le_refl (K.add (K.mul (K.add K.one (K.neg ρ)) (QBinom.sumN K a T))
      (K.add (a T) (K.neg (K.mul ρ (a T)))))) (hr T)
    show O.le (K.add (K.mul (K.add K.one (K.neg ρ)) (K.add (QBinom.sumN K a T) (a T))) (a (T + 1))) (a 0)
    exact O.le_trans _ _ _ (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) s)
      (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) ih)


/-- **mass of the tail list**: W(tlL G N (N + T)) = Σ_{i<T} G_{N+i}·(N + i + 1) -/
theorem W_tail (G : List R) (N T : Nat) :
    W K (HeatTrunc.tlL K G N (N + T)) = QBinom.sumN K (fun i => K.mul (co K G (N + i)) (cN K (N + i + 1))) T := by
  unfold W
  rw [TripleA.dot_sumN K _ _ 0, HeatTrunc.len_tlL K G N (N + T), TripleA.sumN_split K _ N T]
  have z : QBinom.sumN K (fun j => K.mul (co K (HeatTrunc.tlL K G N (N + T)) j) (cN K (0 + j + 1))) N = K.zero := by
    rw [SecondRing.sumN_ext_lt K _ (fun _ => K.zero) N (fun j hj => by
      unfold HeatTrunc.tlL
      rw [RatioStep.co_lmap K _ (N + T) 0 j (Nat.lt_of_lt_of_le hj (Nat.le_add_right N T)), Nat.zero_add, if_pos hj]
      lib_ring)]
    exact SecondRingShift.sumN_zero K N
  rw [z]
  have e : QBinom.sumN K (fun k => K.mul (co K (HeatTrunc.tlL K G N (N + T)) (N + k)) (cN K (0 + (N + k) + 1))) T
      = QBinom.sumN K (fun i => K.mul (co K G (N + i)) (cN K (N + i + 1))) T := by
    apply SecondRing.sumN_ext_lt K _ _ T
    intro i hi
    have hn : ¬ N + i < N := fun e => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_add_right N i) e)
    unfold HeatTrunc.tlL
    rw [RatioStep.co_lmap K _ (N + T) 0 (N + i) (Nat.add_lt_add_left hi N), Nat.zero_add, if_neg hn]
    lib_ring
  rw [e]
  lib_ring

/-- **length-independent tail mass bound**: if the weighted tail terms a_i = G_{N+i}(N+i+1) decay with ratio ρ,
  then (1 − ρ)·W(tlL G N (N+T)) ≤ a_0 (all a_i ≥ 0) -/
theorem W_tail_le (G : List R) (N T : Nat) (ρ : R)
    (hn : ∀ i, O.le K.zero (K.mul (co K G (N + i)) (cN K (N + i + 1))))
    (hr : ∀ i, O.le (K.mul (co K G (N + (i + 1))) (cN K (N + (i + 1) + 1))) (K.mul ρ (K.mul (co K G (N + i)) (cN K (N + i + 1))))) :
    O.le (K.mul (K.add K.one (K.neg ρ)) (W K (HeatTrunc.tlL K G N (N + T)))) (K.mul (co K G (N + 0)) (cN K (N + 0 + 1))) := by
  rw [W_tail K G N T]
  have s := sum_ratio_le K O (fun i => K.mul (co K G (N + i)) (cN K (N + i + 1))) ρ hr T
  have u := O.add_le_add _ _ _ _
    (O.le_refl (K.mul (K.add K.one (K.neg ρ)) (QBinom.sumN K (fun i => K.mul (co K G (N + i)) (cN K (N + i + 1))) T))) (hn T)
  exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ u s)

end WMass

#print axioms WMass.dot_term
#print axioms WMass.W_term
#print axioms WMass.dot_listF_dimL
#print axioms WMass.dot_dimL_snoc
#print axioms WMass.W_prodL
#print axioms WMass.co_dimL
#print axioms WMass.co_dimL_out
#print axioms WMass.cgc_nn0
#print axioms WMass.cgc_term
#print axioms WMass.sum_ratio_le
#print axioms WMass.W_tail
#print axioms WMass.W_tail_le

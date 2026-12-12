/-
  ym/HeadUpper — T45, G78g route (B): length-independent upper bound for the coefficients of the two products of
  one MK step. If X = P + T coefficientwise (all ≥ 0, length M + 2) then
    (n+1)·Ysq(X)_n ≤ (n+1)·Ysq(P)_n + W(T)(W(X) + W(P))·(W(X)² + W(P)²),
  with the weighted mass W (WMass). Lean 4 core only, no axioms.
-/
import ym.WMass

namespace HeadUpper

open YMChain LinkIntegral SU2Char HeatPair MigdalCone

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- dimL dominated by one more entry (g ≥ 0) -/
theorem dot_dimL_le_succ (h1 : O.le K.zero K.one) (g : Nat → R) (hg : ∀ t, O.le K.zero (g t)) :
    ∀ N m, O.le (dot K m (CgDim.dimL K m N) g) (dot K m (CgDim.dimL K m (N + 1)) g)
  | 0, m => by
    show O.le K.zero (K.add (K.mul (cN K (m + 1)) (g m)) K.zero)
    refine O.le_trans _ (K.mul (cN K (m + 1)) (g m)) _ (O.mul_nonneg (cN K (m + 1)) (g m) (SU2CharExp.cN_nn K O h1 (m + 1)) (hg m)) ?_
    exact TripleE.le_of_eq' K O _ _ (by lib_ring)
  | N + 1, m => by
    show O.le (K.add (K.mul (cN K (m + 1)) (g m)) (dot K (m + 1) (CgDim.dimL K (m + 1) N) g))
      (K.add (K.mul (cN K (m + 1)) (g m)) (dot K (m + 1) (CgDim.dimL K (m + 1) (N + 1)) g))
    exact O.add_le_add _ _ _ _ (O.le_refl _) (dot_dimL_le_succ h1 g hg N (m + 1))

/-- W of a product-coefficient list of length N ≤ the product of masses once N + 1 ≥ |a| + |b| -/
theorem W_cgc_le (h1 : O.le K.zero K.one) (a b : List R) (ha : ∀ k, O.le K.zero (co K a k))
    (hb : ∀ k, O.le K.zero (co K b k)) (N : Nat) (hN : a.length + b.length ≤ N + 1) :
    O.le (dot K 0 (CgDim.dimL K 0 N) (cgc K a b)) (K.mul (WMass.W K a) (WMass.W K b)) := by
  have d := CgDim.cgc_dim K a b (N + 1) hN
  have m := dot_dimL_le_succ K O h1 (cgc K a b) (WMass.cgc_nn0 K O h1 a b ha hb) N 0
  unfold WMass.W
  rw [← d]
  exact m

theorem W_nn (h1 : O.le K.zero K.one) (X : List R) (hX : ∀ k, O.le K.zero (co K X k)) : O.le K.zero (WMass.W K X) :=
  ConeBound.dot_nn K O _ (fun k => SU2CharExp.cN_nn K O h1 _) 0 X (RatioStep.mem_nn K O X hX)

/-- **upper bound through the two products**: X = P + T (≥ 0, length M + 2) gives
  (n+1)·Ysq(X)_n ≤ (n+1)·Ysq(P)_n + W(T)(W(X) + W(P))·(W(X)² + W(P)²) -/
theorem upper_Z (h1 : O.le K.zero K.one) (X P T : List R) (M : Nat) (hX : X.length = M + 2) (hP : P.length = M + 2)
    (hT : T.length = M + 2) (hs : ∀ k, co K X k = K.add (co K P k) (co K T k))
    (hPn : ∀ k, O.le K.zero (co K P k)) (hTn : ∀ k, O.le K.zero (co K T k)) (n : Nat) :
    O.le (K.mul (co K (FlowStep.Ysq K X M) n) (cN K (n + 1)))
      (K.add (K.mul (co K (FlowStep.Ysq K P M) n) (cN K (n + 1)))
        (K.mul (K.mul (WMass.W K T) (K.add (WMass.W K X) (WMass.W K P)))
          (K.add (K.mul (WMass.W K X) (WMass.W K X)) (K.mul (WMass.W K P) (WMass.W K P))))) := by
  have hXn : ∀ k, O.le K.zero (co K X k) := fun k => by
    rw [hs k]
    have := O.add_le_add _ _ _ _ (hPn k) (hTn k)
    exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) this
  -- first product: Y = P1 + D1
  have lY : (L1Full.prodL K X M).length = 2 * M + 1 + 2 := HeatSecondStep.len_prodL K X M
  have lP1 : (L1Full.prodL K P M).length = 2 * M + 1 + 2 := HeatSecondStep.len_prodL K P M
  have lD1 : (ListRow.listF (fun t => K.add (cgc K T X t) (cgc K P T t)) 0 (2 * M + 3)).length = 2 * M + 1 + 2 :=
    OneStep.len_listF _ (2 * M + 3) 0
  have sp1 : ∀ t, co K (L1Full.prodL K X M) t = K.add (co K (L1Full.prodL K P M) t)
      (co K (ListRow.listF (fun t => K.add (cgc K T X t) (cgc K P T t)) 0 (2 * M + 3)) t) := fun t => by
    rw [L1Full.co_prodL K X M hX, L1Full.co_prodL K P M hP]
    cases Nat.lt_or_ge t (2 * M + 3) with
    | inl h =>
      rw [ListRow.co_listF K _ (2 * M + 3) 0 t h, Nat.zero_add]
      exact FlowBridge.cgc_proj_err K (M + 2) X P T X P T t (Nat.le_of_eq hX) (Nat.le_of_eq hP) (Nat.le_of_eq hT)
        (Nat.le_of_eq hX) (Nat.le_of_eq hP) (Nat.le_of_eq hT) hs hs
    | inr h =>
      rw [L1Full.cgc_far K X M hX t h, L1Full.cgc_far K P M hP t h, HeatLR.co_out K _ t (by rw [lD1]; exact h)]
      lib_ring
  have nY : ∀ t, O.le K.zero (co K (L1Full.prodL K X M) t) := fun t => by
    rw [L1Full.co_prodL K X M hX]; exact WMass.cgc_nn0 K O h1 X X hXn hXn t
  have nP1 : ∀ t, O.le K.zero (co K (L1Full.prodL K P M) t) := fun t => by
    rw [L1Full.co_prodL K P M hP]; exact WMass.cgc_nn0 K O h1 P P hPn hPn t
  have nD1 : ∀ t, O.le K.zero (co K (ListRow.listF (fun t => K.add (cgc K T X t) (cgc K P T t)) 0 (2 * M + 3)) t) :=
    fun t => by
      cases Nat.lt_or_ge t (2 * M + 3) with
      | inl h =>
        rw [ListRow.co_listF K _ (2 * M + 3) 0 t h, Nat.zero_add]
        have := O.add_le_add _ _ _ _ (WMass.cgc_nn0 K O h1 T X hTn hXn t) (WMass.cgc_nn0 K O h1 P T hPn hTn t)
        exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) this
      | inr h => rw [HeatLR.co_out K _ t (by rw [lD1]; exact h)]; exact O.le_refl _
  -- second product
  have eZ : co K (FlowStep.Ysq K X M) n = K.add (cgc K (L1Full.prodL K P M) (L1Full.prodL K P M) n)
      (K.add (cgc K (ListRow.listF (fun t => K.add (cgc K T X t) (cgc K P T t)) 0 (2 * M + 3)) (L1Full.prodL K X M) n)
        (cgc K (L1Full.prodL K P M) (ListRow.listF (fun t => K.add (cgc K T X t) (cgc K P T t)) 0 (2 * M + 3)) n)) := by
    unfold FlowStep.Ysq
    rw [L1Full.co_prodL K _ (2 * M + 1) lY]
    exact FlowBridge.cgc_proj_err K (2 * M + 3) _ _ _ _ _ _ n (Nat.le_of_eq lY) (Nat.le_of_eq lP1) (Nat.le_of_eq lD1)
      (Nat.le_of_eq lY) (Nat.le_of_eq lP1) (Nat.le_of_eq lD1) sp1 sp1
  have eP : co K (FlowStep.Ysq K P M) n = cgc K (L1Full.prodL K P M) (L1Full.prodL K P M) n := by
    unfold FlowStep.Ysq; exact L1Full.co_prodL K _ (2 * M + 1) lP1 n
  have t1 := WMass.cgc_term K O h1 _ _ nD1 nY n
  have t2 := WMass.cgc_term K O h1 _ _ nP1 nD1 n
  -- masses
  have wY := WMass.W_prodL K X M hX
  have wP := WMass.W_prodL K P M hP
  have wD : O.le (WMass.W K (ListRow.listF (fun t => K.add (cgc K T X t) (cgc K P T t)) 0 (2 * M + 3)))
      (K.mul (WMass.W K T) (K.add (WMass.W K X) (WMass.W K P))) := by
    unfold WMass.W
    rw [WMass.dot_listF_dimL K _ (2 * M + 3) 0, SU2Char.dot_fadd K (cgc K T X) (cgc K P T) 0]
    have a := W_cgc_le K O h1 T X hTn hXn (2 * M + 3) (by rw [hT, hX]; exact Nat.le_of_eq (by lib_nat))
    have b := W_cgc_le K O h1 P T hPn hTn (2 * M + 3) (by rw [hP, hT]; exact Nat.le_of_eq (by lib_nat))
    unfold WMass.W at a b
    exact O.le_trans _ _ _ (O.add_le_add _ _ _ _ a b) (TripleE.le_of_eq' K O _ _ (by lib_ring))
  have wYn := W_nn K O h1 _ nY
  have wPn := W_nn K O h1 _ nP1
  have s1 := O.add_le_add _ _ _ _ t1 t2
  have wD' := O.mul_le_mul_right _ _ (K.add (WMass.W K (L1Full.prodL K X M)) (WMass.W K (L1Full.prodL K P M))) wD
    (by have := O.add_le_add _ _ _ _ wYn wPn; exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) this)
  rw [eZ, eP]
  rw [wY, wP] at wD' s1
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _
    (O.add_le_add _ _ _ _ (O.le_refl (K.mul (cgc K (L1Full.prodL K P M) (L1Full.prodL K P M) n) (cN K (n + 1)))) s1)
    (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_)
      (O.add_le_add _ _ _ _ (O.le_refl (K.mul (cgc K (L1Full.prodL K P M) (L1Full.prodL K P M) n) (cN K (n + 1)))) wD')))
  · lib_ring
  · lib_ring

/-- **bounds through the decimation**: lo ≤ Ysq(X)_n ≤ up (0 ≤ lo) give lo⁴·c ≤ mk(X)_n ≤ up⁴·c with
  c = (1/(n+1))³ -/
theorem mk_bounds (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (M n : Nat)
    (lo up : R) (hlo0 : O.le K.zero lo) (hlo : O.le lo (co K (FlowStep.Ysq K X M) n))
    (hup : O.le (co K (FlowStep.Ysq K X M) n) up) :
    O.le (K.mul (pwR K lo 4) (pwR K (F.inv (cN K (0 + n + 1))) 3)) (co K (FlowStep.mk K O F X M) n) ∧
      O.le (co K (FlowStep.mk K O F X M) n) (K.mul (pwR K up 4) (pwR K (F.inv (cN K (0 + n + 1))) 3)) := by
  unfold FlowStep.mk
  rw [RatioStep.co_decM K O F _ 0 n]
  have c := SU2CharExp.pos_of_ge_one K O h1 h10 (0 + n + 1) (Nat.le_add_left 1 (0 + n))
  have i := AreaLower.pw_nn K O _ (F.inv_pos _ c.1 c.2) h1 3
  have y0 := O.le_trans _ _ _ hlo0 hlo
  exact ⟨O.mul_le_mul_right _ _ _ (SU2Strong4D.pw_mono K O h1 _ _ hlo0 hlo 4) i,
    O.mul_le_mul_right _ _ _ (SU2Strong4D.pw_mono K O h1 _ _ y0 hup 4) i⟩

end HeadUpper

#print axioms HeadUpper.dot_dimL_le_succ
#print axioms HeadUpper.W_cgc_le
#print axioms HeadUpper.W_nn
#print axioms HeadUpper.upper_Z
#print axioms HeadUpper.mk_bounds

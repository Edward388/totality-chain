/-
  ym/HeatTrunc — T45, G78e pieces: comparing one MK step of a list with one MK step of its truncation to the
  first N characters. Monotonicity (mk_mono, mk_trL_le), the split X = truncation + tail (split_trL), the
  one-product truncation error (prod_trunc_err), and the passage of multiplicative slack through powers and the
  decimation (pw_slack, decM_slack). Lean 4 core only, no axioms.
-/
import ym.FlowBridge
import ym.HeatSecondStep
import ym.HeatStepMK
import ym.WilsonGood

namespace HeatTrunc

open YMChain LinkIntegral SU2Char MigdalCone HeatPair

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- the product list is nonnegative and monotone in X (same length) -/
theorem prodL_mono (h1 : O.le K.zero K.one) (X Y : List R) (M : Nat) (hX : X.length = M + 2) (hY : Y.length = M + 2)
    (hXn : ∀ k, O.le K.zero (co K X k)) (hXY : ∀ k, O.le (co K X k) (co K Y k)) (k : Nat) :
    O.le K.zero (co K (L1Full.prodL K X M) k) ∧ O.le (co K (L1Full.prodL K X M) k) (co K (L1Full.prodL K Y M) k) := by
  rw [L1Full.co_prodL K X M hX, L1Full.co_prodL K Y M hY]
  exact ⟨HeatL1All.cgc_nn K O X X (M + 1) hX hXn hXn k, FlowBridge.cgc_mono K O h1 X Y X Y k hXn hXY hXn hXY⟩

/-- **one MK step is coefficientwise monotone** on nonnegative lists of the same length -/
theorem mk_mono (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X Y : List R) (M : Nat) (hX : X.length = M + 2)
    (hY : Y.length = M + 2) (hXn : ∀ k, O.le K.zero (co K X k)) (hXY : ∀ k, O.le (co K X k) (co K Y k)) (n : Nat) :
    O.le K.zero (co K (FlowStep.mk K O F X M) n) ∧ O.le (co K (FlowStep.mk K O F X M) n) (co K (FlowStep.mk K O F Y M) n) := by
  have lX : (L1Full.prodL K X M).length = 2 * M + 1 + 2 := HeatSecondStep.len_prodL K X M
  have lY : (L1Full.prodL K Y M).length = 2 * M + 1 + 2 := HeatSecondStep.len_prodL K Y M
  have p := prodL_mono K O h1 X Y M hX hY hXn hXY
  have q := prodL_mono K O h1 _ _ (2 * M + 1) lX lY (fun k => (p k).1) (fun k => (p k).2) n
  unfold FlowStep.mk FlowStep.Ysq
  refine ⟨?_, FlowBridge.decM_mono K O F h1 h10 _ _ 0 n q.1 q.2⟩
  rw [RatioStep.co_decM K O F _ 0 n]
  have c := SU2CharExp.pos_of_ge_one K O h1 h10 (0 + n + 1) (Nat.le_add_left 1 (0 + n))
  exact O.mul_nonneg _ _ (AreaLower.pw_nn K O _ q.1 h1 4) (AreaLower.pw_nn K O _ (F.inv_pos _ c.1 c.2) h1 3)

/-- **additive error to multiplicative slack**: W ≤ P + E and E ≤ v·P give W ≤ (1 + v)·P -/
theorem add_err_mul (W P E v : R) (hW : O.le W (K.add P E)) (hE : O.le E (K.mul v P)) :
    O.le W (K.mul (K.add K.one v) P) := by
  have s := O.add_le_add _ _ _ _ (O.le_refl P) hE
  exact O.le_trans _ _ _ hW (O.le_trans _ _ _ s (TripleE.le_of_eq' K O _ _ (by lib_ring)))

/-- the truncation of X to its first N characters, kept at length L (zeros after N) -/
def trL (X : List R) (N L : Nat) : List R := lmap (fun j => K.mul (co K X j) (if j < N then K.one else K.zero)) 0 L

theorem len_trL (X : List R) (N L : Nat) : (trL K X N L).length = L := WilsonGood.len_lmap _ 0 L

/-- the truncation is nonnegative and below X -/
theorem trL_le (X : List R) (hX : ∀ k, O.le K.zero (co K X k)) (N L n : Nat) :
    O.le K.zero (co K (trL K X N L) n) ∧ O.le (co K (trL K X N L) n) (co K X n) := by
  unfold trL
  cases Nat.lt_or_ge n L with
  | inr h =>
    rw [RatioStep.co_lmap_ge K _ L 0 n h]
    exact ⟨O.le_refl _, hX n⟩
  | inl h =>
    rw [RatioStep.co_lmap K _ L 0 n h, Nat.zero_add]
    cases Nat.lt_or_ge n N with
    | inl h' =>
      rw [if_pos h', show K.mul (co K X n) K.one = co K X n by lib_ring]
      exact ⟨hX n, O.le_refl _⟩
    | inr h' =>
      have hn : ¬ n < N := fun e => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le e h')
      rw [if_neg hn, show K.mul (co K X n) K.zero = K.zero by lib_ring]
      exact ⟨O.le_refl _, hX n⟩

/-- below N the truncation agrees with X -/
theorem trL_eq (X : List R) (N L n : Nat) (hN : n < N) (hL : n < L) : co K (trL K X N L) n = co K X n := by
  unfold trL
  rw [RatioStep.co_lmap K _ L 0 n hL, Nat.zero_add, if_pos hN]
  lib_ring

/-- **the MK step of the truncation is below the MK step of X** (same length M + 2) -/
theorem mk_trL_le (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (M N : Nat) (hX : X.length = M + 2)
    (hXn : ∀ k, O.le K.zero (co K X k)) (n : Nat) :
    O.le K.zero (co K (FlowStep.mk K O F (trL K X N (M + 2)) M) n) ∧
      O.le (co K (FlowStep.mk K O F (trL K X N (M + 2)) M) n) (co K (FlowStep.mk K O F X M) n) :=
  mk_mono K O F h1 h10 _ X M (len_trL K X N (M + 2)) hX (fun k => (trL_le K O X hXn N (M + 2) k).1)
    (fun k => (trL_le K O X hXn N (M + 2) k).2) n

/-- the tail of X after its first N characters, at length L -/
def tlL (X : List R) (N L : Nat) : List R := lmap (fun j => K.mul (co K X j) (if j < N then K.zero else K.one)) 0 L

theorem len_tlL (X : List R) (N L : Nat) : (tlL K X N L).length = L := WilsonGood.len_lmap _ 0 L

theorem tlL_nn (X : List R) (hX : ∀ k, O.le K.zero (co K X k)) (N L n : Nat) : O.le K.zero (co K (tlL K X N L) n) := by
  unfold tlL
  cases Nat.lt_or_ge n L with
  | inr h => rw [RatioStep.co_lmap_ge K _ L 0 n h]; exact O.le_refl _
  | inl h =>
    rw [RatioStep.co_lmap K _ L 0 n h, Nat.zero_add]
    cases Nat.lt_or_ge n N with
    | inl h' => rw [if_pos h', show K.mul (co K X n) K.zero = K.zero by lib_ring]; exact O.le_refl _
    | inr h' =>
      have hn : ¬ n < N := fun e => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le e h')
      rw [if_neg hn, show K.mul (co K X n) K.one = co K X n by lib_ring]; exact hX n

/-- X = truncation + tail, coefficientwise (X of length L) -/
theorem split_trL (X : List R) (N L : Nat) (hX : X.length = L) (k : Nat) :
    co K X k = K.add (co K (trL K X N L) k) (co K (tlL K X N L) k) := by
  unfold trL tlL
  cases Nat.lt_or_ge k L with
  | inr h =>
    rw [RatioStep.co_lmap_ge K _ L 0 k h, RatioStep.co_lmap_ge K _ L 0 k h,
      HeatLR.co_out K X k (Nat.le_trans (Nat.le_of_eq hX) h)]
    lib_ring
  | inl h =>
    rw [RatioStep.co_lmap K _ L 0 k h, RatioStep.co_lmap K _ L 0 k h, Nat.zero_add]
    cases Nat.lt_or_ge k N with
    | inl h' => rw [if_pos h', if_pos h']; lib_ring
    | inr h' =>
      have hn : ¬ k < N := fun e => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le e h')
      rw [if_neg hn, if_neg hn]; lib_ring

/-- **one product, truncation error**: (X·X)_t ≤ (PX·PX)_t + (ΣTX)(ΣX) + (ΣPX)(ΣTX) -/
theorem prod_trunc_err (h1 : O.le K.zero K.one) (X : List R) (M N : Nat) (hX : X.length = M + 2)
    (hXn : ∀ k, O.le K.zero (co K X k)) (t : Nat) :
    O.le (cgc K X X t) (K.add (cgc K (trL K X N (M + 2)) (trL K X N (M + 2)) t)
      (K.add (dot K 0 (tlL K X N (M + 2)) (fun _ => dot K 0 X (fun _ => K.one)))
        (dot K 0 (trL K X N (M + 2)) (fun _ => dot K 0 (tlL K X N (M + 2)) (fun _ => K.one))))) :=
  FlowBridge.proj_err_bound K O h1 (M + 2) X _ _ X _ _ t (Nat.le_of_eq hX) (Nat.le_of_eq (len_trL K X N (M + 2)))
    (Nat.le_of_eq (len_tlL K X N (M + 2))) (Nat.le_of_eq hX) (Nat.le_of_eq (len_trL K X N (M + 2)))
    (Nat.le_of_eq (len_tlL K X N (M + 2))) (split_trL K X N (M + 2) hX) (split_trL K X N (M + 2) hX)
    (fun k => (trL_le K O X hXn N (M + 2) k).1) (tlL_nn K O X hXn N (M + 2)) hXn (tlL_nn K O X hXn N (M + 2))

/-- multiplicative slack passes through powers: 0 ≤ a ≤ u·b ⇒ aᵏ ≤ uᵏ·bᵏ -/
theorem pw_slack (h1 : O.le K.zero K.one) (a b u : R) (ha : O.le K.zero a) (hab : O.le a (K.mul u b)) (k : Nat) :
    O.le (pwR K a k) (K.mul (pwR K u k) (pwR K b k)) := by
  rw [← HeatDec.pw_mul_pw K u b k]
  exact SU2Strong4D.pw_mono K O h1 _ _ ha hab k

/-- **slack through one decimation**: if 0 ≤ Y_n ≤ u·Z_n then (decM Y)_n ≤ u⁴·(decM Z)_n -/
theorem decM_slack (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Y Z : List R) (m n : Nat) (u : R)
    (hY : O.le K.zero (co K Y n)) (hYZ : O.le (co K Y n) (K.mul u (co K Z n))) :
    O.le (co K (decM K O F m Y) n) (K.mul (pwR K u 4) (co K (decM K O F m Z) n)) := by
  rw [RatioStep.co_decM K O F Y m n, RatioStep.co_decM K O F Z m n]
  have c := SU2CharExp.pos_of_ge_one K O h1 h10 (m + n + 1) (Nat.le_add_left 1 (m + n))
  have i := AreaLower.pw_nn K O _ (F.inv_pos _ c.1 c.2) h1 3
  have p := O.mul_le_mul_right _ _ _ (pw_slack K O h1 _ _ u hY hYZ 4) i
  exact O.le_trans _ _ _ p (TripleE.le_of_eq' K O _ _ (by lib_ring))

/-- a list whose coefficients are at most e has coefficient sum at most (length)·e -/
theorem dot_one_le (e : R) : ∀ (l : List R) (m : Nat), (∀ k, O.le (co K l k) e) →
    O.le (dot K m l (fun _ => K.one)) (K.mul (cN K l.length) e)
  | [], m, _ => by
    show O.le K.zero (K.mul K.zero e)
    exact TripleE.le_of_eq' K O _ _ (by lib_ring)
  | x :: a, m, h => by
    show O.le (K.add (K.mul x K.one) (dot K (m + 1) a (fun _ => K.one))) (K.mul (K.add K.one (cN K a.length)) e)
    have ih := dot_one_le e a (m + 1) (fun k => h (k + 1))
    have h0 : O.le x e := h 0
    have s := O.add_le_add _ _ _ _ h0 ih
    exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ s (TripleE.le_of_eq' K O _ _ (by lib_ring)))

/-- a dot product against a constant weight -/
theorem dot_const (c : R) : ∀ (m : Nat) (l : List R), dot K m l (fun _ => c) = K.mul (dot K m l (fun _ => K.one)) c
  | m, [] => by show K.zero = K.mul K.zero c; lib_ring
  | m, x :: a => by
    show K.add (K.mul x c) (dot K (m + 1) a (fun _ => c)) = K.mul (K.add (K.mul x K.one) (dot K (m + 1) a (fun _ => K.one))) c
    rw [dot_const c (m + 1) a]
    lib_ring

/-- a ≤ b ⇒ 0 ≤ b − a, and b ≤ a + e ⇒ b − a ≤ e -/
theorem sub_nn (a b : R) (h : O.le a b) : O.le K.zero (K.add b (K.neg a)) := by
  have s := O.add_le_add _ _ _ _ h (O.le_refl (K.neg a))
  rw [K.add_neg] at s
  exact s

theorem sub_le (a b e : R) (h : O.le b (K.add a e)) : O.le (K.add b (K.neg a)) e := by
  have s := O.add_le_add _ _ _ _ h (O.le_refl (K.neg a))
  exact O.le_trans _ _ _ s (TripleE.le_of_eq' K O _ _ (by lib_ring))

/-- the difference list Y − P at length L -/
def dfL (Y P : List R) (L : Nat) : List R := lmap (fun j => K.add (co K Y j) (K.neg (co K P j))) 0 L

theorem len_dfL (Y P : List R) (L : Nat) : (dfL K Y P L).length = L := WilsonGood.len_lmap _ 0 L

/-- **one product with an additive coefficient error**: if 0 ≤ P ≤ Y ≤ P + e coefficientwise (lengths L), then
  (Y·Y)_t ≤ (P·P)_t + ΣD·ΣY + ΣP·ΣD with ΣD ≤ L·e -/
theorem prod_add_err (h1 : O.le K.zero K.one) (Y P : List R) (L : Nat) (hY : Y.length = L) (hP : P.length = L) (e : R)
    (hPn : ∀ k, O.le K.zero (co K P k)) (hPY : ∀ k, O.le (co K P k) (co K Y k))
    (hYe : ∀ k, O.le (co K Y k) (K.add (co K P k) e)) (t : Nat) :
    O.le (cgc K Y Y t) (K.add (cgc K P P t) (K.mul (K.mul (cN K L) e)
      (K.add (dot K 0 Y (fun _ => K.one)) (dot K 0 P (fun _ => K.one))))) := by
  have hYn : ∀ k, O.le K.zero (co K Y k) := fun k => O.le_trans _ _ _ (hPn k) (hPY k)
  have e0 : O.le K.zero e := by
    have w := hYe L
    rw [HeatLR.co_out K Y L (Nat.le_of_eq hY), HeatLR.co_out K P L (Nat.le_of_eq hP)] at w
    exact O.le_trans _ _ _ w (TripleE.le_of_eq' K O _ _ (by lib_ring))
  have dD : ∀ k, O.le K.zero (co K (dfL K Y P L) k) ∧ O.le (co K (dfL K Y P L) k) e := fun k => by
    unfold dfL
    cases Nat.lt_or_ge k L with
    | inr h => rw [RatioStep.co_lmap_ge K _ L 0 k h]; exact ⟨O.le_refl _, e0⟩
    | inl h =>
      rw [RatioStep.co_lmap K _ L 0 k h, Nat.zero_add]
      exact ⟨sub_nn K O _ _ (hPY k), sub_le K O _ _ e (hYe k)⟩
  have sp : ∀ k, co K Y k = K.add (co K P k) (co K (dfL K Y P L) k) := fun k => by
    unfold dfL
    cases Nat.lt_or_ge k L with
    | inr h =>
      rw [RatioStep.co_lmap_ge K _ L 0 k h, HeatLR.co_out K Y k (Nat.le_trans (Nat.le_of_eq hY) h),
        HeatLR.co_out K P k (Nat.le_trans (Nat.le_of_eq hP) h)]
      lib_ring
    | inl h => rw [RatioStep.co_lmap K _ L 0 k h, Nat.zero_add]; lib_ring
  have lD := len_dfL K Y P L
  have b := FlowBridge.proj_err_bound K O h1 L Y P (dfL K Y P L) Y P (dfL K Y P L) t (Nat.le_of_eq hY) (Nat.le_of_eq hP)
    (Nat.le_of_eq lD) (Nat.le_of_eq hY) (Nat.le_of_eq hP) (Nat.le_of_eq lD) sp sp hPn (fun k => (dD k).1) hYn
    (fun k => (dD k).1)
  rw [dot_const K (dot K 0 Y (fun _ => K.one)) 0 (dfL K Y P L), dot_const K (dot K 0 (dfL K Y P L) (fun _ => K.one)) 0 P] at b
  have sD := dot_one_le K O e (dfL K Y P L) 0 (fun k => (dD k).2)
  rw [lD] at sD
  have nY := ConeBound.dot_nn K O _ (fun _ => h1) 0 Y (RatioStep.mem_nn K O Y hYn)
  have nP := ConeBound.dot_nn K O _ (fun _ => h1) 0 P (RatioStep.mem_nn K O P hPn)
  have t1 := O.mul_le_mul_right _ _ _ sD nY
  have t2 := O.mul_le_mul_right _ _ _ sD nP
  have s := O.add_le_add _ _ _ _ (O.le_refl (cgc K P P t)) (O.add_le_add _ _ _ _ t1 (TripleE.le_of_eq' K O _ _
    (K.mul_comm (dot K 0 P (fun _ => K.one)) (dot K 0 (dfL K Y P L) (fun _ => K.one)))))
  have s2 := O.add_le_add _ _ _ _ (O.le_refl (cgc K P P t)) (O.add_le_add _ _ _ _ (O.le_refl (K.mul (K.mul (cN K L) e)
    (dot K 0 Y (fun _ => K.one)))) t2)
  exact O.le_trans _ _ _ b (O.le_trans _ _ _ s (O.le_trans _ _ _ s2 (TripleE.le_of_eq' K O _ _ (by lib_ring))))

include F in
/-- **BelowL on the first N + 1 characters gives full Below for the truncation**: if X (length L, nonnegative)
  satisfies the cross inequality against B for n < N and B > 0 on [0, N], then trL X (N + 1) L ≼ B (weight
  g_k = X_k/B_k for k ≤ N, 0 after) -/
theorem trL_below (X B : List R) (N L : Nat) (hX : X.length = L) (hXn : ∀ k, O.le K.zero (co K X k))
    (hBp : ∀ k, k ≤ N → O.le K.zero (co K B k)) (hBne : ∀ k, k ≤ N → co K B k ≠ K.zero)
    (h : HeatStepMK.BelowL K O X B N) : FlowCmp.Below K O (trL K X (N + 1) L) B := by
  have gnn : ∀ k, k ≤ N → O.le K.zero (K.mul (co K X k) (F.inv (co K B k))) := fun k hk =>
    O.mul_nonneg _ _ (hXn k) (F.inv_pos _ (hBp k hk) (hBne k hk))
  refine ⟨fun k => if k < N + 1 then K.mul (co K X k) (F.inv (co K B k)) else K.zero, fun m => ?_, fun m => ?_, fun k => ?_⟩
  · cases Nat.lt_or_ge (m + 1) (N + 1) with
    | inl hm =>
      have hm' : m < N + 1 := Nat.lt_trans (Nat.lt_succ_self m) hm
      show O.le (if m + 1 < N + 1 then _ else _) (if m < N + 1 then _ else _)
      rw [if_pos hm, if_pos hm']
      have hmN : m < N := Nat.lt_of_succ_lt_succ hm
      have b0 := hBp m (Nat.le_of_lt hmN)
      have b1 := hBp (m + 1) (Nat.le_of_lt_succ hm)
      have n0 := hBne m (Nat.le_of_lt hmN)
      have n1 := hBne (m + 1) (Nat.le_of_lt_succ hm)
      have i0 := F.mul_inv _ n0
      have i1 := F.mul_inv _ n1
      have bb : O.le K.zero (K.mul (co K B m) (co K B (m + 1))) := O.mul_nonneg _ _ b0 b1
      have bbn : K.mul (co K B m) (co K B (m + 1)) ≠ K.zero := fun e => n1 (O.pos_mul_eq_zero _ _ b0 n0 e)
      refine O.pos_cancel _ _ _ bb bbn ?_
      have c := h m hmN
      refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ c (TripleE.le_of_eq' K O _ _ ?_))
      · rw [show K.mul (K.mul (co K X (m + 1)) (F.inv (co K B (m + 1)))) (K.mul (co K B m) (co K B (m + 1)))
            = K.mul (K.mul (co K X (m + 1)) (co K B m)) (K.mul (co K B (m + 1)) (F.inv (co K B (m + 1)))) by lib_ring, i1]
        lib_ring
      · rw [show K.mul (K.mul (co K X m) (F.inv (co K B m))) (K.mul (co K B m) (co K B (m + 1)))
            = K.mul (K.mul (co K X m) (co K B (m + 1))) (K.mul (co K B m) (F.inv (co K B m))) by lib_ring, i0]
        lib_ring
    | inr hm =>
      have hn : ¬ m + 1 < N + 1 := fun e => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le e hm)
      show O.le (if m + 1 < N + 1 then _ else _) (if m < N + 1 then _ else _)
      rw [if_neg hn]
      cases Nat.lt_or_ge m (N + 1) with
      | inl hl => rw [if_pos hl]; exact gnn m (Nat.le_of_lt_succ hl)
      | inr hg =>
        have hn' : ¬ m < N + 1 := fun e => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le e hg)
        rw [if_neg hn']; exact O.le_refl _
  · show O.le K.zero (if m < N + 1 then _ else _)
    cases Nat.lt_or_ge m (N + 1) with
    | inl hl => rw [if_pos hl]; exact gnn m (Nat.le_of_lt_succ hl)
    | inr hg =>
      have hn' : ¬ m < N + 1 := fun e => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le e hg)
      rw [if_neg hn']; exact O.le_refl _
  · show co K (trL K X (N + 1) L) k = K.mul (co K B k) (if k < N + 1 then _ else _)
    unfold trL
    cases Nat.lt_or_ge k (N + 1) with
    | inl hk =>
      rw [if_pos hk]
      have i := F.mul_inv _ (hBne k (Nat.le_of_lt_succ hk))
      cases Nat.lt_or_ge k L with
      | inl hL =>
        rw [RatioStep.co_lmap K _ L 0 k hL, Nat.zero_add, if_pos hk,
          show K.mul (co K B k) (K.mul (co K X k) (F.inv (co K B k))) = K.mul (co K X k) (K.mul (co K B k) (F.inv (co K B k))) by lib_ring, i]
      | inr hL =>
        rw [RatioStep.co_lmap_ge K _ L 0 k hL, HeatLR.co_out K X k (Nat.le_trans (Nat.le_of_eq hX) hL)]
        lib_ring
    | inr hk =>
      have hn' : ¬ k < N + 1 := fun e => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le e hk)
      rw [if_neg hn']
      cases Nat.lt_or_ge k L with
      | inl hL => rw [RatioStep.co_lmap K _ L 0 k hL, Nat.zero_add, if_neg hn']; lib_ring
      | inr hL => rw [RatioStep.co_lmap_ge K _ L 0 k hL]; lib_ring

end HeatTrunc

#print axioms HeatTrunc.prodL_mono
#print axioms HeatTrunc.mk_mono
#print axioms HeatTrunc.add_err_mul
#print axioms HeatTrunc.len_trL
#print axioms HeatTrunc.trL_le
#print axioms HeatTrunc.trL_eq
#print axioms HeatTrunc.mk_trL_le
#print axioms HeatTrunc.len_tlL
#print axioms HeatTrunc.tlL_nn
#print axioms HeatTrunc.split_trL
#print axioms HeatTrunc.prod_trunc_err
#print axioms HeatTrunc.pw_slack
#print axioms HeatTrunc.decM_slack
#print axioms HeatTrunc.dot_one_le
#print axioms HeatTrunc.dot_const
#print axioms HeatTrunc.sub_nn
#print axioms HeatTrunc.sub_le
#print axioms HeatTrunc.len_dfL
#print axioms HeatTrunc.prod_add_err
#print axioms HeatTrunc.trL_below

/-
  ym/BDom — T45, G56e-4b3 (ii): first-term dominance of the weighted sum of BRed.  With y = Q², x = 1 − y ≤ 1/100
  and 8·j·x ≥ 3, for every window n
      Σ_{e<n} bT(j, e) ≥ 2(Σ_{e<n} P_e − P₀) + 2P₀(1 − 8x·S₂(n) − (4jx + 4x)·S₁(n)) ≥ 0,
  from: P_e ≤ P₀·r^e (r = Q^{8j}), the exact finite geometric sums
      (1−r)²S₁(n) + rⁿ(n(1−r) + r) = r,     (1−r)³S₂(n) + rⁿ(n²(1−r)² + 2nr(1−r) + r(1+r)) = r(1+r),
  Bernoulli y^j(1 + jx) ≤ 1 (so r·(1 + jx)⁴ ≤ 1), and one polynomial inequality in v = jx whose coefficients in
  w = 8v − 3 are all positive.  Hence comparison (B) holds for every window when 8jx ≥ 3 (BRed.b_red).
  Lean 4 core only, no axioms.
-/
import ym.BRed
import ym.RingZ

namespace BDom

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-! ## powers -/

theorem pwA (a : R) (m : Nat) : ∀ n, pwR K a (m + n) = K.mul (pwR K a m) (pwR K a n)
  | 0 => by show pwR K a m = K.mul (pwR K a m) K.one; rw [K.mul_comm, K.one_mul]
  | n + 1 => by
    show K.mul (pwR K a (m + n)) a = K.mul (pwR K a m) (K.mul (pwR K a n) a)
    rw [pwA a m n, K.mul_assoc]

theorem pwP (a : R) (m : Nat) : ∀ n, pwR K (pwR K a m) n = pwR K a (m * n)
  | 0 => rfl
  | n + 1 => by
    show K.mul (pwR K (pwR K a m) n) (pwR K a m) = pwR K a (m * n + m)
    rw [pwP a m n, pwA K a (m * n) m]

theorem pwM (a b : R) : ∀ n, pwR K (K.mul a b) n = K.mul (pwR K a n) (pwR K b n)
  | 0 => by show K.one = K.mul K.one K.one; rw [K.one_mul]
  | n + 1 => by
    show K.mul (pwR K (K.mul a b) n) (K.mul a b) = K.mul (K.mul (pwR K a n) a) (K.mul (pwR K b n) b)
    rw [pwM a b n]
    generalize pwR K a n = p; generalize pwR K b n = q; lib_ring

theorem pwN (h1 : O.le K.zero K.one) (a : R) (ha : O.le K.zero a) : ∀ n, O.le K.zero (pwR K a n)
  | 0 => h1
  | n + 1 => O.mul_nonneg _ _ (pwN h1 a ha n) ha

theorem pwL (a : R) (ha0 : O.le K.zero a) (ha1 : O.le a K.one) : ∀ n, O.le (pwR K a n) K.one
  | 0 => O.le_refl _
  | n + 1 => by
    show O.le (K.mul (pwR K a n) a) K.one
    have t := O.mul_le_mul_right _ _ _ (pwL a ha0 ha1 n) ha0
    rw [K.one_mul] at t; exact O.le_trans _ _ _ t ha1

/-! ## small order facts -/

theorem subNN (a b : R) (h : O.le a b) : O.le K.zero (K.add b (K.neg a)) := by
  have s := O.add_le_add _ _ _ _ h (O.le_refl (K.neg a))
  rw [K.add_neg] at s
  exact s

theorem cnn (h1 : O.le K.zero K.one) : ∀ n, O.le K.zero (cN K n)
  | 0 => O.le_refl _
  | n + 1 => by
    have s := O.add_le_add _ _ _ _ h1 (cnn h1 n)
    rw [K.zero_add] at s
    exact s

theorem posS (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (k : Nat) : YMChain.Pos K O (cN K (k + 1)) := by
  refine ⟨cnn K O h1 (k + 1), fun e => h10 (O.le_antisymm _ _ ?_ h1)⟩
  have s := O.add_le_add _ _ _ _ (O.le_refl K.one) (cnn K O h1 k)
  have e1 : K.add K.one K.zero = K.one := by lib_ring
  rw [e1] at s
  have s' : O.le K.one (cN K (k + 1)) := s
  rw [e] at s'
  exact s'

theorem posM (a b : R) (ha : YMChain.Pos K O a) (hb : YMChain.Pos K O b) : YMChain.Pos K O (K.mul a b) :=
  ⟨O.mul_nonneg _ _ ha.1 hb.1, fun e => hb.2 (O.pos_mul_eq_zero a b ha.1 ha.2 e)⟩

theorem nnC (P y : R) (hP : YMChain.Pos K O P) (h : O.le K.zero (K.mul P y)) : O.le K.zero y := by
  apply O.pos_cancel _ _ P hP.1 hP.2
  have e1 : K.mul K.zero P = K.zero := by lib_ring
  rw [e1, K.mul_comm y P]
  exact h

theorem subLe (a b : R) (hb : O.le K.zero b) : O.le (K.add a (K.neg b)) a := by
  have s := O.add_le_add _ _ _ _ (O.le_refl (K.add a (K.neg b))) hb
  have e1 : K.add (K.add a (K.neg b)) K.zero = K.add a (K.neg b) := by lib_ring
  have e2 : K.add (K.add a (K.neg b)) b = a := by lib_ring
  rw [e1, e2] at s; exact s

theorem diff_of (A B C : R) (h : K.add A B = C) : K.add C (K.neg A) = B := by
  rw [← h]; lib_ring

theorem pos_of_one (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (a : R) (h : O.le K.one a) : YMChain.Pos K O a :=
  ⟨O.le_trans _ _ _ h1 h, fun e => by rw [e] at h; exact h10 (O.le_antisymm _ _ h h1)⟩

theorem nn_of_eq (a b : R) (e : a = b) (h : O.le K.zero b) : O.le K.zero a := by rw [e]; exact h

/-! ## definitions -/

def om (r : R) : R := K.add K.one (K.neg r)

def S1 (r : R) (n : Nat) : R := QBinom.sumN K (fun e => K.mul (cN K e) (pwR K r e)) n

def S2 (r : R) (n : Nat) : R := QBinom.sumN K (fun e => K.mul (K.mul (cN K e) (cN K e)) (pwR K r e)) n

def T1 (r : R) (n : Nat) : R := K.add (K.mul (cN K n) (om K r)) r

def T2 (r : R) (n : Nat) : R :=
  K.add (K.add (K.mul (K.mul (K.mul (cN K n) (cN K n)) (om K r)) (om K r))
    (K.mul (K.mul (K.mul (cN K 2) (cN K n)) r) (om K r))) (K.mul r (K.add K.one r))

/-! ## exact finite geometric sums -/

theorem geo1 (r : R) : ∀ n, K.add (K.mul (K.mul (om K r) (om K r)) (S1 K r n)) (K.mul (pwR K r n) (T1 K r n)) = r
  | 0 => by
    show K.add (K.mul (K.mul (om K r) (om K r)) K.zero) (K.mul K.one (K.add (K.mul K.zero (om K r)) r)) = r
    unfold om; lib_ring
  | n + 1 => by
    refine Eq.trans ?_ (geo1 r n)
    show K.add (K.mul (K.mul (om K r) (om K r)) (K.add (S1 K r n) (K.mul (cN K n) (pwR K r n))))
        (K.mul (K.mul (pwR K r n) r) (K.add (K.mul (K.add K.one (cN K n)) (om K r)) r)) =
      K.add (K.mul (K.mul (om K r) (om K r)) (S1 K r n)) (K.mul (pwR K r n) (K.add (K.mul (cN K n) (om K r)) r))
    unfold om
    generalize S1 K r n = s; generalize cN K n = m; generalize pwR K r n = p
    lib_ring

theorem geo2 (r : R) : ∀ n, K.add (K.mul (K.mul (K.mul (om K r) (om K r)) (om K r)) (S2 K r n))
    (K.mul (pwR K r n) (T2 K r n)) = K.mul r (K.add K.one r)
  | 0 => by
    show K.add (K.mul (K.mul (K.mul (om K r) (om K r)) (om K r)) K.zero)
      (K.mul K.one (K.add (K.add (K.mul (K.mul (K.mul K.zero K.zero) (om K r)) (om K r))
        (K.mul (K.mul (K.mul (cN K 2) K.zero) r) (om K r))) (K.mul r (K.add K.one r)))) = K.mul r (K.add K.one r)
    unfold om; generalize cN K 2 = c; lib_ring
  | n + 1 => by
    refine Eq.trans ?_ (geo2 r n)
    show K.add (K.mul (K.mul (K.mul (om K r) (om K r)) (om K r))
          (K.add (S2 K r n) (K.mul (K.mul (cN K n) (cN K n)) (pwR K r n))))
        (K.mul (K.mul (pwR K r n) r) (K.add (K.add (K.mul (K.mul (K.mul (K.add K.one (cN K n)) (K.add K.one (cN K n)))
          (om K r)) (om K r)) (K.mul (K.mul (K.mul (cN K 2) (K.add K.one (cN K n))) r) (om K r)))
          (K.mul r (K.add K.one r)))) =
      K.add (K.mul (K.mul (K.mul (om K r) (om K r)) (om K r)) (S2 K r n)) (K.mul (pwR K r n) (T2 K r n))
    unfold T2 om
    have c2 : cN K 2 = K.add K.one K.one := by show K.add K.one (K.add K.one K.zero) = _; lib_ring
    rw [c2]
    generalize S2 K r n = s; generalize cN K n = m; generalize pwR K r n = p
    lib_ring

theorem T1_nn (h1 : O.le K.zero K.one) (r : R) (hr0 : O.le K.zero r) (hr1 : O.le K.zero (om K r)) (n : Nat) :
    O.le K.zero (T1 K r n) :=
  HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (cnn K O h1 n) hr1) hr0

theorem T2_nn (h1 : O.le K.zero K.one) (r : R) (hr0 : O.le K.zero r) (hr1 : O.le K.zero (om K r)) (n : Nat) :
    O.le K.zero (T2 K r n) :=
  HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _
    (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (cnn K O h1 n) (cnn K O h1 n)) hr1) hr1)
    (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (cnn K O h1 2) (cnn K O h1 n)) hr0) hr1))
    (O.mul_nonneg _ _ hr0 (HeatGoodL.add_nn K O _ _ h1 hr0))

/-! ## Bernoulli -/

theorem bern (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le K.zero (om K y)) :
    ∀ j, O.le (K.mul (pwR K y j) (K.add K.one (K.mul (cN K j) (om K y)))) K.one
  | 0 => by
    show O.le (K.mul K.one (K.add K.one (K.mul K.zero (om K y)))) K.one
    exact N0Close.le_eq K O _ _ (by lib_ring)
  | j + 1 => by
    have ih := bern h1 y hy0 hy1 j
    have u : O.le K.zero (K.mul (K.mul (K.mul (pwR K y j) (cN K (j + 1))) (om K y)) (om K y)) :=
      O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (pwN K O h1 y hy0 j) (cnn K O h1 _)) hy1) hy1
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ (subLe K O _ _ u) ih)
    show K.mul (K.mul (pwR K y j) y) (K.add K.one (K.mul (K.add K.one (cN K j)) (om K y))) =
      K.add (K.mul (pwR K y j) (K.add K.one (K.mul (cN K j) (om K y))))
        (K.neg (K.mul (K.mul (K.mul (pwR K y j) (K.add K.one (cN K j))) (om K y)) (om K y)))
    unfold om; generalize pwR K y j = p; generalize cN K j = m; lib_ring

/-! ## the polynomial inequality in v = jx -/

/-- W = (1 + v)⁴ written out -/
def W4 (v : R) : R := K.mul (K.mul (K.mul (K.mul K.one (K.add K.one v)) (K.add K.one v)) (K.add K.one v)) (K.add K.one v)

/-- h(1) = (W − 1)³ − 8xW(W + 1) − (4v + 4x)W(W − 1) ≥ 0 for 8v ≥ 3, 0 ≤ x ≤ 1/100 -/
theorem h1_nn (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (v x : R) (hv : O.le K.zero v)
    (hw : O.le K.zero (K.add (K.mul (cN K 8) v) (K.neg (cN K 3))))
    (hx1 : O.le K.zero (K.add K.one (K.neg (K.mul (cN K 100) x)))) :
    O.le K.zero (K.add (K.add (K.mul (K.mul (K.add (W4 K v) (K.neg K.one)) (K.add (W4 K v) (K.neg K.one)))
        (K.add (W4 K v) (K.neg K.one)))
      (K.neg (K.mul (K.mul (K.mul (cN K 8) x) (W4 K v)) (K.add (W4 K v) K.one))))
      (K.neg (K.mul (K.mul (K.add (K.mul (cN K 4) v) (K.mul (cN K 4) x)) (W4 K v)) (K.add (W4 K v) (K.neg K.one))))) := by
  -- 8^12 (100 A − B') = Horner(w) with positive coefficients
  have hA : O.le K.zero (K.add (K.mul (cN K 100) (K.add (K.mul (K.mul (K.add (W4 K v) (K.neg K.one))
      (K.add (W4 K v) (K.neg K.one))) (K.add (W4 K v) (K.neg K.one)))
      (K.neg (K.mul (K.mul (K.mul (cN K 4) v) (W4 K v)) (K.add (W4 K v) (K.neg K.one))))))
      (K.neg (K.add (K.mul (cN K 12) (K.mul (W4 K v) (W4 K v))) (K.mul (cN K 4) (W4 K v))))) := by
    have key : ∀ u : R, K.mul (cN K 8) v = u → O.le K.zero (K.add u (K.neg (cN K 3))) →
        O.le K.zero (K.add (K.mul (cN K 100) (K.add (K.mul (K.mul (K.add (W4 K v) (K.neg K.one))
      (K.add (W4 K v) (K.neg K.one))) (K.add (W4 K v) (K.neg K.one)))
      (K.neg (K.mul (K.mul (K.mul (cN K 4) v) (W4 K v)) (K.add (W4 K v) (K.neg K.one))))))
      (K.neg (K.add (K.mul (cN K 12) (K.mul (W4 K v) (W4 K v))) (K.mul (cN K 4) (W4 K v))))) := by
      intro u eu hw
      have eW : W4 K v = (K.add (K.add (K.add (K.add K.one (K.mul (cN K 4) v)) (K.mul (cN K 6) (K.mul v v))) (K.mul (cN K 4) (K.mul (K.mul v v) v))) (K.mul (K.mul (K.mul v v) v) v)) := by unfold W4; unfold SU2Char.cN; ring_z
      have eP : K.mul (cN K 68719476736) (K.add (K.mul (cN K 100) (K.add (K.mul (K.mul (K.add (W4 K v) (K.neg K.one)) (K.add (W4 K v) (K.neg K.one))) (K.add (W4 K v) (K.neg K.one))) (K.neg (K.mul (K.mul (K.mul (cN K 4) v) (W4 K v)) (K.add (W4 K v) (K.neg K.one)))))) (K.neg (K.add (K.mul (cN K 12) (K.mul (W4 K v) (W4 K v))) (K.mul (cN K 4) (W4 K v))))) = (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.neg (cN K 1099511627776)) (K.neg (K.mul (cN K 962072674304) u))) (K.neg (K.mul (cN K 2104533975040) (K.mul u u)))) (K.neg (K.mul (cN K 414464344064) (K.mul (K.mul u u) u)))) (K.mul (cN K 120057757696) (K.mul (K.mul (K.mul u u) u) u))) (K.mul (cN K 71571603456) (K.mul (K.mul (K.mul (K.mul u u) u) u) u))) (K.mul (cN K 16059990016) (K.mul (K.mul (K.mul (K.mul (K.mul u u) u) u) u) u))) (K.mul (cN K 2146435072) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul u u) u) u) u) u) u))) (K.mul (cN K 188366848) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul u u) u) u) u) u) u) u))) (K.mul (cN K 11059200) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul u u) u) u) u) u) u) u) u))) (K.mul (cN K 422400) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul u u) u) u) u) u) u) u) u) u))) (K.mul (cN K 9600) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul u u) u) u) u) u) u) u) u) u) u))) (K.mul (cN K 100) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul u u) u) u) u) u) u) u) u) u) u) u))) := by
        rw [← eu, eW]; unfold SU2Char.cN; ring_z
      have n12 : O.le K.zero (cN K 100) := cnn K O h1 100
      have n11 : O.le K.zero (K.add (cN K 12900) (K.mul (cN K 100) u)) := by
        refine nn_of_eq K O _ _ ?_ (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ hw n12) (cnn K O h1 13200))
        unfold SU2Char.cN; ring_z
      have n10 : O.le K.zero (K.add (K.add (cN K 759900) (K.mul (cN K 12600) u)) (K.mul (cN K 100) (K.mul u u))) := by
        refine nn_of_eq K O _ _ ?_ (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ hw n11) (cnn K O h1 798600))
        unfold SU2Char.cN; ring_z
      have n9 : O.le K.zero (K.add (K.add (K.add (cN K 26797500) (K.mul (cN K 722100) u)) (K.mul (cN K 12300) (K.mul u u))) (K.mul (cN K 100) (K.mul (K.mul u u) u))) := by
        refine nn_of_eq K O _ _ ?_ (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ hw n10) (cnn K O h1 29077200))
        unfold SU2Char.cN; ring_z
      have n8 : O.le K.zero (K.add (K.add (K.add (K.add (cN K 624422248) (K.mul (cN K 24631200) u)) (K.mul (cN K 685200) (K.mul u u))) (K.mul (cN K 12000) (K.mul (K.mul u u) u))) (K.mul (cN K 100) (K.mul (K.mul (K.mul u u) u) u))) := by
        refine nn_of_eq K O _ _ ?_ (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ hw n9) (cnn K O h1 704814748))
        unfold SU2Char.cN; ring_z
      have n7 : O.le K.zero (K.add (K.add (K.add (K.add (K.add (cN K 10021583080) (K.mul (cN K 550528648) u)) (K.mul (cN K 22575600) (K.mul u u))) (K.mul (cN K 649200) (K.mul (K.mul u u) u))) (K.mul (cN K 11700) (K.mul (K.mul (K.mul u u) u) u))) (K.mul (cN K 100) (K.mul (K.mul (K.mul (K.mul u u) u) u) u))) := by
        refine nn_of_eq K O _ _ ?_ (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ hw n8) (cnn K O h1 11894849824))
        unfold SU2Char.cN; ring_z
      have n6 : O.le K.zero (K.add (K.add (K.add (K.add (K.add (K.add (cN K 111951225784) (K.mul (cN K 8369997136) u)) (K.mul (cN K 482801848) (K.mul u u))) (K.mul (cN K 20628000) (K.mul (K.mul u u) u))) (K.mul (cN K 614100) (K.mul (K.mul (K.mul u u) u) u))) (K.mul (cN K 11400) (K.mul (K.mul (K.mul (K.mul u u) u) u) u))) (K.mul (cN K 100) (K.mul (K.mul (K.mul (K.mul (K.mul u u) u) u) u) u))) := by
        refine nn_of_eq K O _ _ ?_ (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ hw n7) (cnn K O h1 142015975024))
        unfold SU2Char.cN; ring_z
      have n5 : O.le K.zero (K.add (K.add (K.add (K.add (K.add (K.add (K.add (cN K 857427401976) (K.mul (cN K 86841234376) u)) (K.mul (cN K 6921591592) (K.mul u u))) (K.mul (cN K 420917848) (K.mul (K.mul u u) u))) (K.mul (cN K 18785700) (K.mul (K.mul (K.mul u u) u) u))) (K.mul (cN K 579900) (K.mul (K.mul (K.mul (K.mul u u) u) u) u))) (K.mul (cN K 11100) (K.mul (K.mul (K.mul (K.mul (K.mul u u) u) u) u) u))) (K.mul (cN K 100) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul u u) u) u) u) u) u))) := by
        refine nn_of_eq K O _ _ ?_ (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ hw n6) (cnn K O h1 1193281079328))
        unfold SU2Char.cN; ring_z
      have n4 : O.le K.zero (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (cN K 4296398414068) (K.mul (cN K 596903698848) u)) (K.mul (cN K 66076459600) (K.mul u u))) (K.mul (cN K 5658838048) (K.mul (K.mul u u) u))) (K.mul (cN K 364560748) (K.mul (K.mul (K.mul u u) u) u))) (K.mul (cN K 17046000) (K.mul (K.mul (K.mul (K.mul u u) u) u) u))) (K.mul (cN K 546600) (K.mul (K.mul (K.mul (K.mul (K.mul u u) u) u) u) u))) (K.mul (cN K 10800) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul u u) u) u) u) u) u))) (K.mul (cN K 100) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul u u) u) u) u) u) u) u))) := by
        refine nn_of_eq K O _ _ ?_ (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ hw n5) (cnn K O h1 6868680619996))
        unfold SU2Char.cN; ring_z
      have n3 : O.le K.zero (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (cN K 12698213399668) (K.mul (cN K 2505687317524) u)) (K.mul (cN K 398674320048) (K.mul u u))) (K.mul (cN K 49099945456) (K.mul (K.mul u u) u))) (K.mul (cN K 4565155804) (K.mul (K.mul (K.mul u u) u) u))) (K.mul (cN K 313422748) (K.mul (K.mul (K.mul (K.mul u u) u) u) u))) (K.mul (cN K 15406200) (K.mul (K.mul (K.mul (K.mul (K.mul u u) u) u) u) u))) (K.mul (cN K 514200) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul u u) u) u) u) u) u))) (K.mul (cN K 10500) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul u u) u) u) u) u) u) u))) (K.mul (cN K 100) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul u u) u) u) u) u) u) u) u))) := by
        refine nn_of_eq K O _ _ ?_ (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ hw n4) (cnn K O h1 25587408641872))
        unfold SU2Char.cN; ring_z
      have n2 : O.le K.zero (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (cN K 17195395491116) (K.mul (cN K 5181151447096) u)) (K.mul (cN K 1309664357380) (K.mul u u))) (K.mul (cN K 251374483680) (K.mul (K.mul u u) u))) (K.mul (cN K 35404478044) (K.mul (K.mul (K.mul u u) u) u))) (K.mul (cN K 3624887560) (K.mul (K.mul (K.mul (K.mul u u) u) u) u))) (K.mul (cN K 267204148) (K.mul (K.mul (K.mul (K.mul (K.mul u u) u) u) u) u))) (K.mul (cN K 13863600) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul u u) u) u) u) u) u))) (K.mul (cN K 482700) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul u u) u) u) u) u) u) u))) (K.mul (cN K 10200) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul u u) u) u) u) u) u) u) u))) (K.mul (cN K 100) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul u u) u) u) u) u) u) u) u) u))) := by
        refine nn_of_eq K O _ _ ?_ (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ hw n3) (cnn K O h1 55290035690120))
        unfold SU2Char.cN; ring_z
      have n1 : O.le K.zero (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (cN K 3993750775180) (K.mul (cN K 1651941149828) u)) (K.mul (cN K 1252158374956) (K.mul u u))) (K.mul (cN K 555540906340) (K.mul (K.mul u u) u))) (K.mul (cN K 145161049548) (K.mul (K.mul (K.mul u u) u) u))) (K.mul (cN K 24529815364) (K.mul (K.mul (K.mul (K.mul u u) u) u) u))) (K.mul (cN K 2823275116) (K.mul (K.mul (K.mul (K.mul (K.mul u u) u) u) u) u))) (K.mul (cN K 225613348) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul u u) u) u) u) u) u))) (K.mul (cN K 12415500) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul u u) u) u) u) u) u) u))) (K.mul (cN K 452100) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul u u) u) u) u) u) u) u) u))) (K.mul (cN K 9900) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul u u) u) u) u) u) u) u) u) u))) (K.mul (cN K 100) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul u u) u) u) u) u) u) u) u) u) u))) := by
        refine nn_of_eq K O _ _ ?_ (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ hw n2) (cnn K O h1 55579937248528))
        unfold SU2Char.cN; ring_z
      have n0 : O.le K.zero (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.neg (cN K 1099511627776)) (K.neg (K.mul (cN K 962072674304) u))) (K.neg (K.mul (cN K 2104533975040) (K.mul u u)))) (K.neg (K.mul (cN K 414464344064) (K.mul (K.mul u u) u)))) (K.mul (cN K 120057757696) (K.mul (K.mul (K.mul u u) u) u))) (K.mul (cN K 71571603456) (K.mul (K.mul (K.mul (K.mul u u) u) u) u))) (K.mul (cN K 16059990016) (K.mul (K.mul (K.mul (K.mul (K.mul u u) u) u) u) u))) (K.mul (cN K 2146435072) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul u u) u) u) u) u) u))) (K.mul (cN K 188366848) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul u u) u) u) u) u) u) u))) (K.mul (cN K 11059200) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul u u) u) u) u) u) u) u) u))) (K.mul (cN K 422400) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul u u) u) u) u) u) u) u) u) u))) (K.mul (cN K 9600) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul u u) u) u) u) u) u) u) u) u) u))) (K.mul (cN K 100) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul u u) u) u) u) u) u) u) u) u) u) u))) := by
        refine nn_of_eq K O _ _ ?_ (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ hw n1) (cnn K O h1 10881740697764))
        unfold SU2Char.cN; ring_z
      rw [← eP] at n0
      have P : YMChain.Pos K O (cN K 68719476736) := posS K O h1 h10 68719476735
      exact nnC K O _ _ P n0
    exact key _ rfl hw
  have hB : O.le K.zero (K.add (K.mul (cN K 12) (K.mul (W4 K v) (W4 K v))) (K.mul (cN K 4) (W4 K v))) := by
    have hW : O.le K.zero (W4 K v) := by
      have a : O.le K.zero (K.add K.one v) := HeatGoodL.add_nn K O _ _ h1 hv
      unfold W4
      exact O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 a) a) a) a
    exact HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (cnn K O h1 12) (O.mul_nonneg _ _ hW hW))
      (O.mul_nonneg _ _ (cnn K O h1 4) hW)
  have t := HeatGoodL.add_nn K O _ _ hA (O.mul_nonneg _ _ hx1 hB)
  have P100 : YMChain.Pos K O (cN K 100) := posS K O h1 h10 99
  apply nnC K O _ _ P100
  refine nn_of_eq K O _ _ ?_ t
  generalize W4 K v = W
  unfold SU2Char.cN; ring_z

/-- W ≥ 2 (as W − 2 ≥ 0) for 8v ≥ 3 -/
theorem W_ge2 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (v : R) (hv : O.le K.zero v)
    (hw : O.le K.zero (K.add (K.mul (cN K 8) v) (K.neg (cN K 3)))) :
    O.le K.zero (K.add (W4 K v) (K.neg (cN K 2))) := by
  have v2 := O.mul_nonneg _ _ hv hv
  have v3 := O.mul_nonneg _ _ v2 hv
  have v4 := O.mul_nonneg _ _ v3 hv
  have t := HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ hw h1)
    (O.mul_nonneg _ _ (cnn K O h1 2) (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _
      (O.mul_nonneg _ _ (cnn K O h1 6) v2) (O.mul_nonneg _ _ (cnn K O h1 4) v3)) v4))
  have P2 : YMChain.Pos K O (cN K 2) := posS K O h1 h10 1
  apply nnC K O _ _ P2
  refine nn_of_eq K O _ _ ?_ t
  unfold W4; unfold SU2Char.cN; ring_z

/-- g(r) = (1−r)³ − 8x r(1+r) − (4v+4x) r(1−r) ≥ 0 when r·W ≤ 1 -/
theorem g_nn (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (r v x : R) (hr : O.le K.zero r) (hv : O.le K.zero v)
    (hx0 : O.le K.zero x)
    (hw : O.le K.zero (K.add (K.mul (cN K 8) v) (K.neg (cN K 3))))
    (hx1 : O.le K.zero (K.add K.one (K.neg (K.mul (cN K 100) x))))
    (hs : O.le (K.mul r (W4 K v)) K.one) :
    O.le K.zero (K.add (K.add (K.mul (K.mul (om K r) (om K r)) (om K r))
      (K.neg (K.mul (K.mul (cN K 8) x) (K.mul r (K.add K.one r)))))
      (K.neg (K.mul (K.add (K.mul (cN K 4) v) (K.mul (cN K 4) x)) (K.mul r (om K r))))) := by
  have hh := h1_nn K O h1 h10 v x hv hw hx1
  have w2 := W_ge2 K O h1 h10 v hv hw
  have hW1 : O.le K.one (W4 K v) := by
    apply DiagCIg.le_of_sub K O
    refine nn_of_eq K O _ _ ?_ (HeatGoodL.add_nn K O _ _ w2 h1)
    show K.add (W4 K v) (K.neg K.one) = K.add (K.add (W4 K v) (K.neg (K.add K.one (K.add K.one K.zero)))) K.one
    generalize W4 K v = W; lib_ring
  have hP := pos_of_one K O h1 h10 _ hW1
  have s1 := subNN K O _ _ hs
  have a1 : O.le K.zero (K.add (W4 K v) (K.neg K.one)) := by
    refine nn_of_eq K O _ _ ?_ (HeatGoodL.add_nn K O _ _ w2 h1)
    show _ = K.add (K.add (W4 K v) (K.neg (K.add K.one (K.add K.one K.zero)))) K.one
    generalize W4 K v = W; lib_ring
  have a2 : O.le K.zero (K.add (K.add (W4 K v) (K.neg K.one)) (K.neg (K.mul r (W4 K v)))) := by
    refine nn_of_eq K O _ _ ?_ (HeatGoodL.add_nn K O _ _ w2 s1)
    show _ = K.add (K.add (W4 K v) (K.neg (K.add K.one (K.add K.one K.zero)))) (K.add K.one (K.neg (K.mul r (W4 K v))))
    generalize W4 K v = W; lib_ring
  have a3 : O.le K.zero (K.add (W4 K v) (K.neg (K.mul r (W4 K v)))) := by
    refine nn_of_eq K O _ _ ?_ (HeatGoodL.add_nn K O _ _ a1 s1)
    generalize W4 K v = W; lib_ring
  have W0 := hP.1
  have Kf : O.le K.zero (K.add (K.add (K.add (K.add
      (K.mul (K.add (W4 K v) (K.neg (K.mul r (W4 K v)))) (K.add (W4 K v) (K.neg (K.mul r (W4 K v)))))
      (K.mul (K.add (W4 K v) (K.neg (K.mul r (W4 K v)))) (K.add (W4 K v) (K.neg K.one))))
      (K.mul (K.add (W4 K v) (K.neg K.one)) (K.add (W4 K v) (K.neg K.one))))
      (K.mul (K.mul (K.mul (cN K 8) x) (W4 K v)) (K.add (K.add (W4 K v) K.one) (K.mul r (W4 K v)))))
      (K.mul (K.mul (K.add (K.mul (cN K 4) v) (K.mul (cN K 4) x)) (W4 K v)) (K.add (K.add (W4 K v) (K.neg K.one)) (K.neg (K.mul r (W4 K v)))))) :=
    HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _
      (O.mul_nonneg _ _ a3 a3) (O.mul_nonneg _ _ a3 a1)) (O.mul_nonneg _ _ a1 a1))
      (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (cnn K O h1 8) hx0) W0)
        (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ W0 h1) (O.mul_nonneg _ _ hr W0))))
      (O.mul_nonneg _ _ (O.mul_nonneg _ _ (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (cnn K O h1 4) hv)
        (O.mul_nonneg _ _ (cnn K O h1 4) hx0)) W0) a2)
  have t := HeatGoodL.add_nn K O _ _ hh (O.mul_nonneg _ _ s1 Kf)
  apply nnC K O _ _ (posM K O _ _ (posM K O _ _ hP hP) hP)
  refine nn_of_eq K O _ _ ?_ t
  unfold om
  generalize W4 K v = W; generalize cN K 8 = c8; generalize cN K 4 = c4
  lib_ring

/-! ## the weighted sum -/

def xq (Q : R) : R := K.add K.one (K.neg (pwR K Q 2))

def Pe (Q : R) (j e : Nat) : R := pwR K Q (2 * (2 * e + j) * (2 * e + j) + (4 * j + 2))

theorem Pe_le (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (j e : Nat) :
    O.le (Pe K Q j e) (K.mul (pwR K Q (2 * j * j + (4 * j + 2))) (pwR K (pwR K Q (8 * j)) e)) := by
  have ex : 2 * (2 * e + j) * (2 * e + j) + (4 * j + 2) = (2 * j * j + (4 * j + 2)) + (8 * j * e + 8 * e * e) := by lib_nat
  unfold Pe
  rw [ex, pwA K Q (2 * j * j + (4 * j + 2)) (8 * j * e + 8 * e * e), pwA K Q (8 * j * e) (8 * e * e), ← pwP K Q (8 * j) e]
  have c := O.mul_nonneg _ _ (pwN K O h1 Q hQ0 (2 * j * j + (4 * j + 2))) (pwN K O h1 _ (pwN K O h1 Q hQ0 (8 * j)) e)
  have t := O.mul_le_mul_right _ _ _ (pwL K O Q hQ0 hQ1 (8 * e * e)) c
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ t (N0Close.le_eq K O _ _ ?_))
  · generalize pwR K Q (2 * j * j + (4 * j + 2)) = a; generalize pwR K (pwR K Q (8 * j)) e = b
    generalize pwR K Q (8 * e * e) = d; lib_ring
  · generalize pwR K Q (2 * j * j + (4 * j + 2)) = a; generalize pwR K (pwR K Q (8 * j)) e = b
    lib_ring

theorem subMono (z a b : R) (h : O.le a b) : O.le (K.add z (K.neg b)) (K.add z (K.neg a)) := by
  have s := O.add_le_add _ _ _ _ h (O.le_refl (K.add (K.add z (K.neg a)) (K.neg b)))
  have e1 : K.add a (K.add (K.add z (K.neg a)) (K.neg b)) = K.add z (K.neg b) := by lib_ring
  have e2 : K.add b (K.add (K.add z (K.neg a)) (K.neg b)) = K.add z (K.neg a) := by lib_ring
  rw [e1, e2] at s; exact s

/-- the coefficient 8x e² + (4jx + 4x) e -/
def Ce (Q : R) (j e : Nat) : R :=
  K.add (K.mul (K.mul (cN K 8) (xq K Q)) (K.mul (cN K e) (cN K e)))
    (K.mul (K.add (K.mul (cN K 4) (K.mul (cN K j) (xq K Q))) (K.mul (cN K 4) (xq K Q))) (cN K e))

def P0 (Q : R) (j : Nat) : R := pwR K Q (2 * j * j + (4 * j + 2))

def rr (Q : R) (j : Nat) : R := pwR K Q (8 * j)

/-- the termwise lower bound bT ≥ 2P_e − 2P₀ r^e (8x e² + (4jx + 4x) e) -/
theorem termB (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (j e : Nat) :
    O.le (K.add (K.mul (cN K 2) (Pe K Q j e)) (K.neg (K.mul (K.mul (cN K 2) (P0 K Q j))
      (K.mul (pwR K (rr K Q j) e) (Ce K Q j e))))) (BRed.bT K Q j e) := by
  have hx0 : O.le K.zero (xq K Q) := subNN K O _ _ (pwL K O Q hQ0 hQ1 2)
  have hc : O.le K.zero (K.mul (cN K 2) (K.mul (K.mul (cN K (4 * e)) (K.add (cN K (2 * e + j)) K.one)) (xq K Q))) :=
    O.mul_nonneg _ _ (cnn K O h1 2)
      (O.mul_nonneg _ _ (O.mul_nonneg _ _ (cnn K O h1 _) (HeatGoodL.add_nn K O _ _ (cnn K O h1 _) h1)) hx0)
  have t := O.mul_le_mul_right _ _ _ (Pe_le K O h1 Q hQ0 hQ1 j e) hc
  have s := subMono K O (K.mul (cN K 2) (Pe K Q j e)) _ _ t
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_))
  · unfold Ce P0 rr xq
    rw [SU2CharExp.cN_mul K 4 e, SU2Char.cN_add K (2 * e) j, SU2CharExp.cN_mul K 2 e]
    generalize pwR K Q (2 * j * j + (4 * j + 2)) = a; generalize pwR K (pwR K Q (8 * j)) e = b
    generalize Pe K Q j e = q; generalize K.add K.one (K.neg (pwR K Q 2)) = x
    generalize cN K e = m; generalize cN K j = J
    unfold SU2Char.cN; ring_z
  · unfold BRed.bT Pe xq
    generalize pwR K Q (2 * (2 * e + j) * (2 * e + j) + (4 * j + 2)) = q
    generalize K.mul (K.mul (cN K (4 * e)) (K.add (cN K (2 * e + j)) K.one)) (K.add K.one (K.neg (pwR K Q 2))) = c
    generalize cN K 2 = c2
    lib_ring

def SP (Q : R) (j n : Nat) : R := QBinom.sumN K (Pe K Q j) n

def Xs (Q : R) (j n : Nat) : R :=
  K.add (K.mul (K.mul (cN K 8) (xq K Q)) (S2 K (rr K Q j) n))
    (K.mul (K.add (K.mul (cN K 4) (K.mul (cN K j) (xq K Q))) (K.mul (cN K 4) (xq K Q))) (S1 K (rr K Q j) n))

theorem sum_lo (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (j : Nat) : ∀ n,
    O.le (K.add (K.mul (cN K 2) (SP K Q j n)) (K.neg (K.mul (K.mul (cN K 2) (P0 K Q j)) (Xs K Q j n))))
      (QBinom.sumN K (BRed.bT K Q j) n)
  | 0 => by
    refine N0Close.le_eq K O _ _ ?_
    show K.add (K.mul (cN K 2) K.zero) (K.neg (K.mul (K.mul (cN K 2) (P0 K Q j))
      (K.add (K.mul (K.mul (cN K 8) (xq K Q)) K.zero)
        (K.mul (K.add (K.mul (cN K 4) (K.mul (cN K j) (xq K Q))) (K.mul (cN K 4) (xq K Q))) K.zero)))) = K.zero
    generalize cN K 2 = c2; generalize P0 K Q j = P; generalize K.mul (cN K 8) (xq K Q) = a
    generalize K.add (K.mul (cN K 4) (K.mul (cN K j) (xq K Q))) (K.mul (cN K 4) (xq K Q)) = b
    lib_ring
  | n + 1 => by
    have s := O.add_le_add _ _ _ _ (sum_lo h1 Q hQ0 hQ1 j n) (termB K O h1 Q hQ0 hQ1 j n)
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) s
    show K.add (K.mul (cN K 2) (K.add (SP K Q j n) (Pe K Q j n))) (K.neg (K.mul (K.mul (cN K 2) (P0 K Q j))
      (K.add (K.mul (K.mul (cN K 8) (xq K Q)) (K.add (S2 K (rr K Q j) n)
          (K.mul (K.mul (cN K n) (cN K n)) (pwR K (rr K Q j) n))))
        (K.mul (K.add (K.mul (cN K 4) (K.mul (cN K j) (xq K Q))) (K.mul (cN K 4) (xq K Q)))
          (K.add (S1 K (rr K Q j) n) (K.mul (cN K n) (pwR K (rr K Q j) n))))))) = _
    unfold Xs Ce
    generalize cN K 2 = c2; generalize P0 K Q j = P; generalize K.mul (cN K 8) (xq K Q) = a
    generalize K.add (K.mul (cN K 4) (K.mul (cN K j) (xq K Q))) (K.mul (cN K 4) (xq K Q)) = b
    generalize SP K Q j n = sp; generalize Pe K Q j n = q; generalize S2 K (rr K Q j) n = s2
    generalize S1 K (rr K Q j) n = s1; generalize pwR K (rr K Q j) n = p; generalize cN K n = m
    lib_ring

theorem sp_ge (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (j : Nat) : ∀ n,
    O.le K.zero (K.add (SP K Q j (n + 1)) (K.neg (P0 K Q j)))
  | 0 => by
    refine N0Close.le_eq K O _ _ ?_
    have ex : 2 * (2 * 0 + j) * (2 * 0 + j) + (4 * j + 2) = 2 * j * j + (4 * j + 2) := by lib_nat
    show K.zero = K.add (K.add K.zero (pwR K Q (2 * (2 * 0 + j) * (2 * 0 + j) + (4 * j + 2))))
      (K.neg (pwR K Q (2 * j * j + (4 * j + 2))))
    rw [ex]; generalize pwR K Q (2 * j * j + (4 * j + 2)) = a; lib_ring
  | n + 1 => by
    have t := HeatGoodL.add_nn K O _ _ (sp_ge h1 Q hQ0 j n) (pwN K O h1 Q hQ0 (2 * (2 * (n + 1) + j) * (2 * (n + 1) + j) + (4 * j + 2)))
    refine nn_of_eq K O _ _ ?_ t
    show K.add (K.add (SP K Q j (n + 1)) (Pe K Q j (n + 1))) (K.neg (P0 K Q j)) = _
    unfold Pe
    generalize SP K Q j (n + 1) = a; generalize P0 K Q j = b
    generalize pwR K Q (2 * (2 * (n + 1) + j) * (2 * (n + 1) + j) + (4 * j + 2)) = c
    lib_ring

/-- **first-term dominance**: for 8jx ≥ 3 and x = 1 − Q² ≤ 1/100 the weighted sum is ≥ 0 on every window. -/
theorem dom (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (j n : Nat) (hx1 : O.le K.zero (K.add K.one (K.neg (K.mul (cN K 100) (xq K Q)))))
    (hj : O.le K.zero (K.add (K.mul (cN K 8) (K.mul (cN K j) (xq K Q))) (K.neg (cN K 3)))) :
    O.le K.zero (QBinom.sumN K (BRed.bT K Q j) n) := by
  cases n with
  | zero => exact O.le_refl _
  | succ n =>
    have hy0 : O.le K.zero (pwR K Q 2) := pwN K O h1 Q hQ0 2
    have hx0 : O.le K.zero (xq K Q) := subNN K O _ _ (pwL K O Q hQ0 hQ1 2)
    have hv : O.le K.zero (K.mul (cN K j) (xq K Q)) := O.mul_nonneg _ _ (cnn K O h1 j) hx0
    -- r·W ≤ 1
    have hb := bern K O h1 (pwR K Q 2) hy0 hx0 j
    have hb0 : O.le K.zero (K.mul (pwR K (pwR K Q 2) j) (K.add K.one (K.mul (cN K j) (om K (pwR K Q 2))))) :=
      O.mul_nonneg _ _ (pwN K O h1 _ hy0 j) (HeatGoodL.add_nn K O _ _ h1 hv)
    have hs4 := pwL K O _ hb0 hb 4
    rw [pwM, pwP, pwP, show 2 * (j * 4) = 8 * j by lib_nat] at hs4
    have hs : O.le (K.mul (rr K Q j) (W4 K (K.mul (cN K j) (xq K Q)))) K.one := hs4
    have hr0 : O.le K.zero (rr K Q j) := pwN K O h1 Q hQ0 (8 * j)
    have ho0 : O.le K.zero (om K (rr K Q j)) := subNN K O _ _ (pwL K O Q hQ0 hQ1 (8 * j))
    have hg := g_nn K O h1 h10 (rr K Q j) _ (xq K Q) hr0 hv hx0 hj hx1 hs
    -- 1 − X ≥ 0
    have g1 := diff_of K _ _ _ (geo1 K (rr K Q j) (n + 1))
    have g2 := diff_of K _ _ _ (geo2 K (rr K Q j) (n + 1))
    have hp := pwN K O h1 _ hr0 (n + 1)
    have q1 : O.le K.zero (K.add (K.add (K.add (K.mul (K.mul (om K (rr K Q j)) (om K (rr K Q j))) (om K (rr K Q j)))
        (K.neg (K.mul (K.mul (cN K 8) (xq K Q)) (K.mul (rr K Q j) (K.add K.one (rr K Q j))))))
        (K.neg (K.mul (K.add (K.mul (cN K 4) (K.mul (cN K j) (xq K Q))) (K.mul (cN K 4) (xq K Q)))
          (K.mul (rr K Q j) (om K (rr K Q j))))))
        (K.add (K.mul (K.mul (cN K 8) (xq K Q)) (K.mul (pwR K (rr K Q j) (n + 1)) (T2 K (rr K Q j) (n + 1))))
          (K.mul (K.add (K.mul (cN K 4) (K.mul (cN K j) (xq K Q))) (K.mul (cN K 4) (xq K Q)))
            (K.mul (om K (rr K Q j)) (K.mul (pwR K (rr K Q j) (n + 1)) (T1 K (rr K Q j) (n + 1))))))) :=
      HeatGoodL.add_nn K O _ _ hg (HeatGoodL.add_nn K O _ _
        (O.mul_nonneg _ _ (O.mul_nonneg _ _ (cnn K O h1 8) hx0) (O.mul_nonneg _ _ hp (T2_nn K O h1 _ hr0 ho0 _)))
        (O.mul_nonneg _ _ (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (cnn K O h1 4) hv) (O.mul_nonneg _ _ (cnn K O h1 4) hx0))
          (O.mul_nonneg _ _ ho0 (O.mul_nonneg _ _ hp (T1_nn K O h1 _ hr0 ho0 _)))))
    rw [← g1, ← g2] at q1
    have hX : O.le K.zero (K.mul (K.mul (K.mul (om K (rr K Q j)) (om K (rr K Q j))) (om K (rr K Q j)))
        (K.add K.one (K.neg (Xs K Q j (n + 1))))) := by
      refine nn_of_eq K O _ _ ?_ q1
      unfold Xs
      generalize om K (rr K Q j) = o; generalize K.mul (cN K 8) (xq K Q) = a
      generalize K.add (K.mul (cN K 4) (K.mul (cN K j) (xq K Q))) (K.mul (cN K 4) (xq K Q)) = b
      generalize S1 K (rr K Q j) (n + 1) = s1; generalize S2 K (rr K Q j) (n + 1) = s2
      generalize rr K Q j = r
      lib_ring
    -- om r > 0 from om·W ≥ 1
    have w2 := W_ge2 K O h1 h10 _ hv hj
    have hoW : O.le K.one (K.mul (om K (rr K Q j)) (W4 K (K.mul (cN K j) (xq K Q)))) := by
      apply DiagCIg.le_of_sub K O
      refine nn_of_eq K O _ _ ?_ (HeatGoodL.add_nn K O _ _ w2 (subNN K O _ _ hs))
      unfold om
      generalize W4 K (K.mul (cN K j) (xq K Q)) = W; generalize rr K Q j = r
      show _ = K.add (K.add W (K.neg (K.add K.one (K.add K.one K.zero)))) (K.add K.one (K.neg (K.mul r W)))
      lib_ring
    have hoP : YMChain.Pos K O (om K (rr K Q j)) := ⟨ho0, fun e => by
      rw [e] at hoW
      have z : K.mul K.zero (W4 K (K.mul (cN K j) (xq K Q))) = K.zero := by
        generalize W4 K (K.mul (cN K j) (xq K Q)) = W; lib_ring
      rw [z] at hoW; exact h10 (O.le_antisymm _ _ hoW h1)⟩
    have h1X := nnC K O _ _ (posM K O _ _ (posM K O _ _ hoP hoP) hoP) hX
    have hsp := sp_ge K O h1 Q hQ0 j n
    have hP0 : O.le K.zero (P0 K Q j) := pwN K O h1 Q hQ0 _
    have fin := HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (cnn K O h1 2) hsp)
      (O.mul_nonneg _ _ (O.mul_nonneg _ _ (cnn K O h1 2) hP0) h1X)
    have e : K.add (K.mul (cN K 2) (SP K Q j (n + 1))) (K.neg (K.mul (K.mul (cN K 2) (P0 K Q j)) (Xs K Q j (n + 1)))) =
        K.add (K.mul (cN K 2) (K.add (SP K Q j (n + 1)) (K.neg (P0 K Q j))))
          (K.mul (K.mul (cN K 2) (P0 K Q j)) (K.add K.one (K.neg (Xs K Q j (n + 1))))) := by
      generalize cN K 2 = c; generalize SP K Q j (n + 1) = a; generalize P0 K Q j = b; generalize Xs K Q j (n + 1) = d
      lib_ring
    exact O.le_trans _ _ _ (nn_of_eq K O _ _ e fin) (sum_lo K O h1 Q hQ0 hQ1 j (n + 1))

/-- **comparison (B) for 8jx ≥ 3**, every window. -/
theorem b_dom (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (j n : Nat) (hx1 : O.le K.zero (K.add K.one (K.neg (K.mul (cN K 100) (xq K Q)))))
    (hj : O.le K.zero (K.add (K.mul (cN K 8) (K.mul (cN K j) (xq K Q))) (K.neg (cN K 3)))) :
    O.le (K.mul (pwR K Q (4 * j + 2)) (DiagWin.Ew K Q j n)) (DiagWin.Ew K Q (j + 1) n) :=
  BRed.b_red K O h1 Q hQ0 hQ1 j n (dom K O h1 h10 Q hQ0 hQ1 j n hx1 hj)

end BDom

#print axioms BDom.pwA
#print axioms BDom.pwP
#print axioms BDom.pwM
#print axioms BDom.pwN
#print axioms BDom.pwL
#print axioms BDom.subNN
#print axioms BDom.cnn
#print axioms BDom.posS
#print axioms BDom.posM
#print axioms BDom.nnC
#print axioms BDom.subLe
#print axioms BDom.diff_of
#print axioms BDom.pos_of_one
#print axioms BDom.nn_of_eq
#print axioms BDom.geo1
#print axioms BDom.geo2
#print axioms BDom.T1_nn
#print axioms BDom.T2_nn
#print axioms BDom.bern
#print axioms BDom.h1_nn
#print axioms BDom.W_ge2
#print axioms BDom.g_nn
#print axioms BDom.Pe_le
#print axioms BDom.subMono
#print axioms BDom.termB
#print axioms BDom.sum_lo
#print axioms BDom.sp_ge
#print axioms BDom.dom
#print axioms BDom.b_dom

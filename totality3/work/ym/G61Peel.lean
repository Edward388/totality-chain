/-
  ym/G61Peel — T45, G61a: uniform peeling of the top index, for every level.
  At level N = n+1 the deficit D_N = W_n W_{n+2} S_{n+1}² − W_{n+1}² S_n S_{n+2} (G61Upto.Stmt, W_m = C(m+3,3)) carries
  A_{n+2} only through −W_{n+1}²·S_n·2(n+3)A_0A_{n+2}; the explicit sum
    P_n = Σ_{i+d=n} 2(n+3) W_{n+1}² (i+1)(d+1) · (A_{i+1}A_{i+d+1} − A_iA_{i+d+2}) · A_0 A_d
  of gapped log-concavity minors (nonnegative by G61Minor) removes it:
    `peel_reduce`  D_N − P_n ≥ 0 implies the level-N inequality;
    `peeled_indep` D_N − P_n is the same for two sequences agreeing on 0..n+1 (it does not involve A_{n+2}).
  Lean 4 core only, no axioms.
-/
import ym.G61Upto
import lib.NatSub

namespace G61Peel

open YMChain LinkIntegral SU2Char G61Upto

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- the minor-times-monomial term with index i and gap d, scaled by κ -/
def term (A : Nat → R) (κ : R) (i d : Nat) : R :=
  K.mul κ (K.mul (K.mul (cN K (i + 1)) (cN K (d + 1)))
    (K.mul (K.add (K.mul (A (i + 1)) (A (i + d + 1))) (K.neg (K.mul (A i) (A (i + d + 2)))))
      (K.mul (A 0) (A d))))

/-- Σ_{k=0}^{d} term (i+k) (d−k), written without subtraction -/
def pAux (A : Nat → R) (κ : R) : Nat → Nat → R
  | i, 0 => term K A κ i 0
  | i, d + 1 => K.add (term K A κ i (d + 1)) (pAux A κ (i + 1) d)

/-- the peeling constant 2(n+3)W_{n+1}² -/
def kap (n : Nat) : R := K.mul (K.mul (cN K 2) (cN K (n + 3))) (K.mul (cN K (wt (n + 1))) (cN K (wt (n + 1))))

/-- the peeling sum at level n+1 -/
def peel (A : Nat → R) (n : Nat) : R := pAux K A (kap K n) 0 n

/-- the peeled deficit D_{n+1} − P_n -/
def peeled (A : Nat → R) (n : Nat) : R :=
  K.add (K.add (K.mul (cN K (wt n * wt (n + 2))) (K.mul (sq K A (n + 1)) (sq K A (n + 1))))
    (K.neg (K.mul (cN K (wt (n + 1) * wt (n + 1))) (K.mul (sq K A n) (sq K A (n + 2))))))
    (K.neg (peel K A n))

theorem add_nn (x y : R) (hx : O.le K.zero x) (hy : O.le K.zero y) : O.le K.zero (K.add x y) := by
  have := O.add_le_add _ _ _ _ hx hy
  rw [show K.add K.zero K.zero = K.zero by lib_ring] at this; exact this

theorem kap_nn (h1 : O.le K.zero K.one) (n : Nat) : O.le K.zero (kap K n) :=
  O.mul_nonneg _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (SU2CharExp.cN_nn K O h1 _))
    (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (SU2CharExp.cN_nn K O h1 _))

theorem term_nn (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (N : Nat)
    (hne : ∀ i, i ≤ N → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (κ : R) (hκ : O.le K.zero κ) (i d : Nat) (h : i + d + 1 ≤ N) : O.le K.zero (term K A κ i d) := by
  have m := G61Minor.minor K O A N hnn hne hlc d i h
  exact O.mul_nonneg _ _ hκ (O.mul_nonneg _ _
    (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (SU2CharExp.cN_nn K O h1 _))
    (O.mul_nonneg _ _ (HeatV.sub_nn K O _ _ m) (O.mul_nonneg _ _ (hnn 0) (hnn d))))

theorem pAux_nn (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (N : Nat)
    (hne : ∀ i, i ≤ N → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) (κ : R) (hκ : O.le K.zero κ) :
    ∀ d i, i + d + 1 ≤ N → O.le K.zero (pAux K A κ i d)
  | 0, i, h => term_nn K O h1 A hnn N hne hlc κ hκ i 0 h
  | d + 1, i, h => by
    have h' : (i + 1) + d + 1 ≤ N := by
      have e : (i + 1) + d + 1 = i + (d + 1) + 1 := by lib_nat
      rw [e]; exact h
    exact add_nn K O _ _ (term_nn K O h1 A hnn N hne hlc κ hκ i (d + 1) h)
      (pAux_nn h1 A hnn N hne hlc κ hκ d (i + 1) h')

/-- the peeling sum is nonnegative for adjacent-log-concave A ≥ 0, nonzero on 0..n+1 -/
theorem peel_nn (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 1 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) :
    O.le K.zero (peel K A n) :=
  pAux_nn K O h1 A hnn (n + 1) hne hlc _ (kap_nn K O h1 n) n 0 (by
    have e : 0 + n + 1 = n + 1 := by lib_nat
    rw [e]; exact Nat.le_refl _)

/-- **reduction**: if the peeled deficit is nonnegative then the level-(n+1) inequality holds -/
theorem peel_reduce (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 1 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (hD : O.le K.zero (peeled K A n)) : Stmt K O A n := by
  have hP := peel_nn K O h1 A hnn n hne hlc
  have s := O.add_le_add _ _ _ _ hD hP
  have s2 := O.add_le_add _ _ _ _ s
    (O.le_refl (K.mul (cN K (wt (n + 1) * wt (n + 1))) (K.mul (sq K A n) (sq K A (n + 2)))))
  unfold Stmt
  unfold peeled at s2
  exact (show K.add (K.add K.zero K.zero) (K.mul (cN K (wt (n + 1) * wt (n + 1))) (K.mul (sq K A n) (sq K A (n + 2))))
      = K.mul (cN K (wt (n + 1) * wt (n + 1))) (K.mul (sq K A n) (sq K A (n + 2))) by lib_ring) ▸
    (show K.add (K.add (K.add (K.add (K.mul (cN K (wt n * wt (n + 2))) (K.mul (sq K A (n + 1)) (sq K A (n + 1))))
        (K.neg (K.mul (cN K (wt (n + 1) * wt (n + 1))) (K.mul (sq K A n) (sq K A (n + 2))))))
        (K.neg (peel K A n))) (peel K A n)) (K.mul (cN K (wt (n + 1) * wt (n + 1))) (K.mul (sq K A n) (sq K A (n + 2))))
      = K.mul (cN K (wt n * wt (n + 2))) (K.mul (sq K A (n + 1)) (sq K A (n + 1))) by lib_ring) ▸ s2

/-! ### independence of A_{n+2} -/

theorem sumS_congr (f g : Nat → R) : ∀ m, (∀ j, j ≤ m → f j = g j) → sumS K f m = sumS K g m
  | 0, h => h 0 (Nat.le_refl 0)
  | m + 1, h => by
    show K.add (sumS K f m) (f (m + 1)) = K.add (sumS K g m) (g (m + 1))
    rw [sumS_congr f g m (fun j hj => h j (Nat.le_succ_of_le hj)), h (m + 1) (Nat.le_refl _)]

/-- sums agreeing except at index 0 -/
theorem sumS_diff (f g : Nat → R) : ∀ m, (∀ j, 1 ≤ j → j ≤ m → f j = g j) →
    sumS K f m = K.add (sumS K g m) (K.add (f 0) (K.neg (g 0)))
  | 0, _ => by show f 0 = K.add (g 0) (K.add (f 0) (K.neg (g 0))); lib_ring
  | m + 1, h => by
    show K.add (sumS K f m) (f (m + 1)) = K.add (K.add (sumS K g m) (g (m + 1))) (K.add (f 0) (K.neg (g 0)))
    rw [sumS_diff f g m (fun j h1 hj => h j h1 (Nat.le_succ_of_le hj)), h (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) (Nat.le_refl _)]
    lib_ring

theorem sub_le' (a b : Nat) : a - b ≤ a := by
  cases Nat.le_total b a with
  | inl hba => exact Nat.le.intro (LibNatSub.sub_add hba)
  | inr hab => rw [LibNatSub.sub_eq_zero hab]; exact Nat.zero_le a

theorem sq_agree (A B : Nat → R) (M : Nat) (hAB : ∀ j, j ≤ M → A j = B j) (m : Nat) (hm : m ≤ M) :
    sq K A m = sq K B m := by
  unfold G61Upto.sq
  apply sumS_congr
  intro j hj
  show K.mul (K.mul (cN K (j + 1)) (A j)) (K.mul (cN K (m - j + 1)) (A (m - j)))
    = K.mul (K.mul (cN K (j + 1)) (B j)) (K.mul (cN K (m - j + 1)) (B (m - j)))
  rw [hAB j (Nat.le_trans hj hm), hAB (m - j) (Nat.le_trans (sub_le' m j) hm)]

theorem self_sub (a : Nat) : a - a = 0 := by
  have := LibNatSub.add_sub_r 0 a
  rw [Nat.zero_add] at this; exact this

/-- the top sum changes only through the two corner terms -/
theorem sq_top (A B : Nat → R) (n : Nat) (hAB : ∀ j, j ≤ n + 1 → A j = B j) :
    sq K A (n + 2) = K.add (sq K B (n + 2))
      (K.mul (K.mul (cN K 2) (cN K (n + 3))) (K.mul (B 0) (K.add (A (n + 2)) (K.neg (B (n + 2)))))) := by
  have key := sumS_diff K (fun j => K.mul (K.mul (cN K (j + 1)) (A j)) (K.mul (cN K (n + 2 - j + 1)) (A (n + 2 - j))))
    (fun j => K.mul (K.mul (cN K (j + 1)) (B j)) (K.mul (cN K (n + 2 - j + 1)) (B (n + 2 - j)))) (n + 1)
    (fun j h1 hj => by
      cases j with
      | zero => exact absurd h1 (Nat.not_succ_le_zero 0)
      | succ j' =>
        have e : n + 2 - (j' + 1) = n + 1 - j' := Nat.succ_sub_succ (n + 1) j'
        show K.mul (K.mul (cN K (j' + 1 + 1)) (A (j' + 1))) (K.mul (cN K (n + 2 - (j' + 1) + 1)) (A (n + 2 - (j' + 1))))
          = K.mul (K.mul (cN K (j' + 1 + 1)) (B (j' + 1))) (K.mul (cN K (n + 2 - (j' + 1) + 1)) (B (n + 2 - (j' + 1))))
        rw [e, hAB (j' + 1) hj, hAB (n + 1 - j') (sub_le' (n + 1) j')])
  have e0 : n + 2 - (n + 2) = 0 := self_sub (n + 2)
  have e01 : n + 2 - (n + 2) + 1 = 1 := by rw [e0]
  have e2 : cN K 2 = K.add (cN K 1) (cN K 1) := cN_add K 1 1
  unfold G61Upto.sq
  show K.add (sumS K (fun j => K.mul (K.mul (cN K (j + 1)) (A j)) (K.mul (cN K (n + 2 - j + 1)) (A (n + 2 - j)))) (n + 1))
      (K.mul (K.mul (cN K (n + 3)) (A (n + 2))) (K.mul (cN K (n + 2 - (n + 2) + 1)) (A (n + 2 - (n + 2)))))
    = K.add (K.add (sumS K (fun j => K.mul (K.mul (cN K (j + 1)) (B j)) (K.mul (cN K (n + 2 - j + 1)) (B (n + 2 - j)))) (n + 1))
      (K.mul (K.mul (cN K (n + 3)) (B (n + 2))) (K.mul (cN K (n + 2 - (n + 2) + 1)) (B (n + 2 - (n + 2))))))
      (K.mul (K.mul (cN K 2) (cN K (n + 3))) (K.mul (B 0) (K.add (A (n + 2)) (K.neg (B (n + 2))))))
  rw [key]
  show K.add (K.add (sumS K _ (n + 1)) (K.add (K.mul (K.mul (cN K 1) (A 0)) (K.mul (cN K (n + 3)) (A (n + 2))))
      (K.neg (K.mul (K.mul (cN K 1) (B 0)) (K.mul (cN K (n + 3)) (B (n + 2)))))))
      (K.mul (K.mul (cN K (n + 3)) (A (n + 2))) (K.mul (cN K (n + 2 - (n + 2) + 1)) (A (n + 2 - (n + 2))))) = _
  rw [e01, e0, hAB 0 (Nat.zero_le _), e2]
  lib_ring

/-- the weight sum Σ_{k} (i+k+1)(d−k+1) B_{i+k} B_{d−k}, written without subtraction -/
def aux (g : Nat → Nat → R) : Nat → Nat → R
  | i, 0 => g i 0
  | i, d + 1 => K.add (g i (d + 1)) (aux g (i + 1) d)

theorem sumS_shift (h : Nat → R) : ∀ d, sumS K h (d + 1) = K.add (h 0) (sumS K (fun k => h (k + 1)) d)
  | 0 => rfl
  | d + 1 => by
    show K.add (sumS K h (d + 1)) (h (d + 1 + 1)) = K.add (h 0) (K.add (sumS K (fun k => h (k + 1)) d) (h (d + 1 + 1)))
    rw [sumS_shift h d]; lib_ring

theorem aux_rev (g : Nat → Nat → R) : ∀ d i, aux K g i d = sumS K (fun k => g (k + i) (d - k)) d
  | 0, i => by
    show g i 0 = g (0 + i) (0 - 0)
    rw [Nat.zero_add]
  | d + 1, i => by
    show K.add (g i (d + 1)) (aux K g (i + 1) d) = _
    rw [aux_rev g d (i + 1), sumS_shift K _ d]
    show _ = K.add (g (0 + i) (d + 1 - 0)) _
    rw [Nat.zero_add]
    have c := sumS_congr K (fun k => g (k + (i + 1)) (d - k)) (fun k => g (k + 1 + i) (d + 1 - (k + 1))) d
      (fun k _ => by
        show g (k + (i + 1)) (d - k) = g (k + 1 + i) (d + 1 - (k + 1))
        have e1 : k + 1 + i = k + (i + 1) := by lib_nat
        rw [e1, Nat.succ_sub_succ d k])
    rw [c]; rfl

theorem term_diff (A B : Nat → R) (n : Nat) (hAB : ∀ j, j ≤ n + 1 → A j = B j) (κ : R) (i d : Nat)
    (hid : i + d = n) :
    term K A κ i d = K.add (term K B κ i d)
      (K.neg (K.mul (K.mul κ (K.mul (B 0) (K.add (A (n + 2)) (K.neg (B (n + 2))))))
        (K.mul (K.mul (cN K (i + 1)) (B i)) (K.mul (cN K (d + 1)) (B d))))) := by
  have e : i + d + 2 = n + 2 := by rw [hid]
  have hid1 : i + d + 1 ≤ n + 1 := Nat.le_of_eq (by rw [hid])
  have hi1 : i + 1 ≤ n + 1 := Nat.succ_le_succ (hid ▸ Nat.le_add_right i d)
  have hi : i ≤ n + 1 := Nat.le_trans (Nat.le_succ i) hi1
  have hd : d ≤ n + 1 := Nat.le_trans (hid ▸ Nat.le_add_left d i) (Nat.le_succ n)
  unfold term
  rw [e, hAB (i + 1) hi1, hAB (i + d + 1) hid1, hAB i hi, hAB 0 (Nat.zero_le _), hAB d hd]
  lib_ring

theorem pAux_diff (A B : Nat → R) (n : Nat) (hAB : ∀ j, j ≤ n + 1 → A j = B j) (κ : R) :
    ∀ d i, i + d = n → pAux K A κ i d = K.add (pAux K B κ i d)
      (K.neg (K.mul (K.mul κ (K.mul (B 0) (K.add (A (n + 2)) (K.neg (B (n + 2))))))
        (aux K (fun k e => K.mul (K.mul (cN K (k + 1)) (B k)) (K.mul (cN K (e + 1)) (B e))) i d)))
  | 0, i, hid => term_diff K A B n hAB κ i 0 hid
  | d + 1, i, hid => by
    have hid' : i + 1 + d = n := by rw [← hid]; lib_nat
    show K.add (term K A κ i (d + 1)) (pAux K A κ (i + 1) d) = K.add (K.add (term K B κ i (d + 1)) (pAux K B κ (i + 1) d))
      (K.neg (K.mul (K.mul κ (K.mul (B 0) (K.add (A (n + 2)) (K.neg (B (n + 2))))))
        (K.add (K.mul (K.mul (cN K (i + 1)) (B i)) (K.mul (cN K (d + 1 + 1)) (B (d + 1))))
          (aux K (fun k e => K.mul (K.mul (cN K (k + 1)) (B k)) (K.mul (cN K (e + 1)) (B e))) (i + 1) d))))
    rw [term_diff K A B n hAB κ i (d + 1) hid, pAux_diff A B n hAB κ d (i + 1) hid']
    lib_ring

/-- **independence**: the peeled deficit D_{n+1} − P_n does not involve A_{n+2} (nor anything above n+1) -/
theorem peeled_indep (A B : Nat → R) (n : Nat) (hAB : ∀ j, j ≤ n + 1 → A j = B j) :
    peeled K A n = peeled K B n := by
  have r : aux K (fun k e => K.mul (K.mul (cN K (k + 1)) (B k)) (K.mul (cN K (e + 1)) (B e))) 0 n = sq K B n :=
    (aux_rev K _ n 0).trans rfl
  unfold peeled peel
  rw [sq_agree K A B (n + 1) hAB n (Nat.le_succ n), sq_agree K A B (n + 1) hAB (n + 1) (Nat.le_refl _),
    sq_top K A B n hAB, pAux_diff K A B n hAB (kap K n) n 0 (Nat.zero_add n), r,
    SU2CharExp.cN_mul K (wt (n + 1)) (wt (n + 1))]
  unfold kap
  lib_ring

end G61Peel

#print axioms G61Peel.add_nn
#print axioms G61Peel.kap_nn
#print axioms G61Peel.term_nn
#print axioms G61Peel.pAux_nn
#print axioms G61Peel.peel_nn
#print axioms G61Peel.peel_reduce
#print axioms G61Peel.sumS_congr
#print axioms G61Peel.sumS_diff
#print axioms G61Peel.sub_le'
#print axioms G61Peel.sq_agree
#print axioms G61Peel.self_sub
#print axioms G61Peel.sq_top
#print axioms G61Peel.sumS_shift
#print axioms G61Peel.aux_rev
#print axioms G61Peel.term_diff
#print axioms G61Peel.pAux_diff
#print axioms G61Peel.peeled_indep

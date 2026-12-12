/-
  lib/RevRes.lean — T46 shared library: the resultant of reversed polynomials (any commutative ring).
  revP m f = (f_m, f_(m−1), …, f_0) (formal degree m). Reversing all rows and all columns of the Sylvester matrix
  of (f, g) gives that of (revP g, revP f); with lib/ResSwap:
    Res_n(revP_m f, revP_n g) = (−1)^(n m) Res_n(f, g)     (m ≥ 1, f.length ≤ m + 1, g.length ≤ n + 1)
    revF, det_revF        reversing the first L rows multiplies det by (−1)^(tri L)
    det_revRows, det_revCols, det_revBoth
    cf_rev_shift          cf (0^a ++ f) b = cf (0^a' ++ revP f) b'  when a + a' + m = b + b'
    sylv_rev              the entry identity
    res_rev               the theorem
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ResSwap
import lib.ResScaleUnit
import lib.ResZeroCommon
import lib.DetCol

namespace LibRevRes
open DetChain LibRing LibDet LibPoly LibDetPolyList LibSylvRes LibUnitRow LibResSwap LibResScaleUnit LibResZeroCommon

variable {R : Type} (K : CRing R)

/-! ### Row and column reversal -/

def revF (L : Nat) (A : Nat → Nat → R) : Nat → Nat → R := fun i j => cond (Nat.blt i L) (A (L - 1 - i) j) (A i j)

theorem blt_succ_false (i L : Nat) (h : Nat.blt i L = false) : Nat.blt (i + 1) L = false := by
  cases e : Nat.blt (i + 1) L with
  | false => rfl
  | true =>
    have : Nat.blt i L = true := Nat.ble_eq_true_of_le (Nat.le_of_succ_le (Nat.le_of_ble_eq_true e))
    rw [h] at this; exact absurd this Bool.noConfusion

theorem det_revF (S : Nat) (A : Nat → Nat → R) : ∀ L, L ≤ S → det K S (revF L A) = K.mul (sg K (tri L)) (det K S A)
  | 0, _ => by
    rw [det_ext K S (revF 0 A) A (fun i j _ _ => rfl)]
    show _ = K.mul K.one _; lib_ring
  | L + 1, hL => by
    have e : det K S (revF (L + 1) A) = det K S (moveR L (revF L A)) := det_ext K S _ _ (fun r j _ _ => by
      cases r with
      | zero =>
        rw [moveR_zero]
        show A (L + 1 - 1 - 0) j = cond (Nat.blt L L) (A (L - 1 - L) j) (A L j)
        rw [show Nat.blt L L = false from blt_add_false L 0]; rfl
      | succ i =>
        rw [moveR_succ]
        show cond (Nat.blt i L) (A (L + 1 - 1 - (i + 1)) j) (A (i + 1) j)
          = cond (Nat.blt i L) (revF L A i j) (revF L A (i + 1) j)
        cases hb : Nat.blt i L with
        | true =>
          show A (L - (i + 1)) j = cond (Nat.blt i L) (A (L - 1 - i) j) (A i j)
          rw [hb, sub_one_sub]; rfl
        | false =>
          show A (i + 1) j = cond (Nat.blt (i + 1) L) (A (L - 1 - (i + 1)) j) (A (i + 1) j)
          rw [blt_succ_false i L hb]; rfl)
    rw [e, det_moveR K S L _ hL, det_revF S A L (Nat.le_of_succ_le hL)]
    show _ = K.mul (sg K (tri L + L)) _
    rw [sg_add]; lib_ring

theorem det_revRows (N : Nat) (A : Nat → Nat → R) :
    det K N (fun i j => A (N - 1 - i) j) = K.mul (sg K (tri N)) (det K N A) := by
  rw [← det_revF K N A N (Nat.le_refl N)]
  exact det_ext K N _ _ (fun i j hi _ => by
    show _ = cond (Nat.blt i N) _ _
    rw [LibResMulA.blt_of_lt hi]; rfl)

theorem det_revCols (N : Nat) (A : Nat → Nat → R) :
    det K N (fun i j => A i (N - 1 - j)) = K.mul (sg K (tri N)) (det K N A) := by
  rw [← LibDetCol.tr K (fun i j => A i (N - 1 - j)) N, det_revRows K N (fun i j => A j i), LibDetCol.tr K A N]

theorem det_revBoth (N : Nat) (A : Nat → Nat → R) :
    det K N (fun i j => A (N - 1 - i) (N - 1 - j)) = det K N A := by
  rw [det_revRows K N (fun i j => A i (N - 1 - j)), det_revCols]
  calc _ = K.mul (K.mul (sg K (tri N)) (sg K (tri N))) (det K N A) := by lib_ring
    _ = _ := by rw [sg_sq]; lib_ring

/-! ### Coefficients of the reversal -/

def revP (m : Nat) (f : List R) : List R := vl (fun j => cf K f (m - j)) (m + 1)

theorem add_cancel_r : ∀ b x y : Nat, x + b = y + b → x = y
  | 0, _, _, h => h
  | b + 1, x, y, h => add_cancel_r b x y (Nat.succ.inj h)

theorem cf_rev_shift (m : Nat) (f : List R) (hf : f.length ≤ m + 1) (a a' b b' : Nat) (h : a + a' + m = b + b') :
    cf K (zeros K a ++ f) b = cf K (zeros K a' ++ revP K m f) b' := by
  have hlen : (revP K m f).length = m + 1 := len_vl _ _
  cases Nat.lt_or_ge b a with
  | inl hba =>
    obtain ⟨s, hs⟩ := Nat.le.dest hba
    have hb' : b' = a' + (m + 1 + s) := by
      rw [← hs] at h
      exact add_cancel_r b _ _ ((show b' + b = b + b' by lib_nat).trans (h.symm.trans (by lib_nat)))
    rw [LibResRed.cf_zeros_lt K f a b hba, hb', LibResRed.cf_zeros_add,
      LibResTop.cf_ge K _ _ (by rw [hlen]; exact Nat.le_add_right _ _)]
  | inr hab =>
    obtain ⟨d, hd⟩ := Nat.le.dest hab
    rw [← hd] at h
    rw [← hd, LibResRed.cf_zeros_add]
    have h2 : a' + m = d + b' :=
      add_cancel_r a _ _ ((show a' + m + a = a + a' + m by lib_nat).trans (h.trans (by lib_nat)))
    cases Nat.lt_or_ge m d with
    | inl hmd =>
      obtain ⟨s, hs⟩ := Nat.le.dest hmd
      rw [← hs] at h2
      have e3 : a' = b' + 1 + s :=
        add_cancel_r m _ _ (h2.trans (by lib_nat))
      rw [← hs, LibResTop.cf_ge K f _ (Nat.le_trans hf (Nat.le_add_right _ _))]
      exact (LibResRed.cf_zeros_lt K _ a' b' (by rw [e3]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self b') (Nat.le_add_right _ _))).symm
    | inr hdm =>
      obtain ⟨e, he⟩ := Nat.le.dest hdm
      rw [← he] at h2
      have hb' : b' = a' + e :=
        (add_cancel_r d _ _ ((show b' + d = d + b' by lib_nat).trans (h2.symm.trans (by lib_nat))))
      rw [hb', LibResRed.cf_zeros_add]
      show _ = cf K (vl (fun j => cf K f (m - j)) (m + 1)) e
      rw [cf_vl K (m + 1) _ e (Nat.lt_succ_of_le (by rw [← he]; exact Nat.le_add_left _ _))]
      show cf K f d = cf K f (m - e)
      rw [← he, LibResMulFirstAll.add_sub_r]

theorem sub_of_eq (N k c : Nat) (h : k + 1 + c = N) : N - 1 - k = c := by
  rw [sub_one_sub, ← h]; exact LibSylvRes.add_sub_left' (k + 1) c

/-! ### The Sylvester matrix of the reversals -/

theorem sylv_rev (n m : Nat) (f g : List R) (hf : f.length ≤ m + 1) (hg : g.length ≤ n + 1) (i k : Nat)
    (hi : i < n + m) (hk : k < n + m) :
    sylv K n f g (n + m - 1 - i) (n + m - 1 - k) = sylv K m (revP K n g) (revP K m f) i k := by
  obtain ⟨c, hc⟩ := Nat.le.dest hk
  rw [sub_of_eq (n + m) k c hc]
  cases Nat.lt_or_ge i m with
  | inl him =>
    obtain ⟨s, hs⟩ := Nat.le.dest him
    have hr : n + m - 1 - i = n + s := sub_of_eq (n + m) i (n + s) (by rw [← hs]; lib_nat)
    rw [hr]
    show cf K (cond (Nat.blt (n + s) n) (zeros K (n + s) ++ f) (zeros K (n + s - n) ++ g)) c
      = cf K (cond (Nat.blt i m) (zeros K i ++ revP K n g) (zeros K (i - m) ++ revP K m f)) k
    rw [blt_add_false, LibSylvRes.add_sub_left', LibResMulA.blt_of_lt him]
    exact cf_rev_shift K n g hg s i c k (add_cancel_r 1 _ _ (by rw [← hs] at hc; exact (show s + i + n + 1 = k + 1 + c by rw [hc]; lib_nat).trans (by lib_nat)))
  | inr him =>
    obtain ⟨t, ht⟩ := Nat.le.dest him
    have htn : t < n := by
      cases Nat.lt_or_ge t n with
      | inl h => exact h
      | inr h => exact absurd hi (Nat.not_lt_of_le (by rw [← ht]; exact Nat.le_trans (Nat.le_of_eq (Nat.add_comm n m)) (Nat.add_le_add_left h m)))
    obtain ⟨q, hq⟩ := Nat.le.dest htn
    have hr : n + m - 1 - i = q := sub_of_eq (n + m) i q (by rw [← ht, ← hq]; lib_nat)
    rw [hr]
    show cf K (cond (Nat.blt q n) (zeros K q ++ f) (zeros K (q - n) ++ g)) c
      = cf K (cond (Nat.blt i m) (zeros K i ++ revP K n g) (zeros K (i - m) ++ revP K m f)) k
    rw [LibResMulA.blt_of_lt (show q < n by rw [← hq]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self q) (by lib_nat_le)),
      ← ht, blt_add_false, LibSylvRes.add_sub_left']
    exact cf_rev_shift K m f hf q t c k (add_cancel_r 1 _ _ (by rw [← hq] at hc; exact (show q + t + m + 1 = k + 1 + c by rw [hc]; lib_nat).trans (by lib_nat)))

/-- **Res_n(revP f, revP g) = (−1)^(m n) Res_n(f, g)**, m = m' + 1. -/
theorem res_rev (n m' : Nat) (f g : List R) (hf : f.length ≤ m' + 2) (hg : g.length ≤ n + 1) :
    det K (n + (m' + 1)) (sylv K n (revP K (m' + 1) f) (revP K n g))
      = K.mul (sg K ((m' + 1) * n)) (det K (n + (m' + 1)) (sylv K n f g)) := by
  have hT : det K (n + (m' + 1)) (sylv K n f g) = det K (n + (m' + 1)) (sylv K (m' + 1) (revP K n g) (revP K (m' + 1) f)) :=
    (det_revBoth K (n + (m' + 1)) (sylv K n f g)).symm.trans
      (det_ext K _ _ _ (fun i k hi hk => sylv_rev K n (m' + 1) f g hf hg i k hi hk))
  have hs := res_swap K n m' (revP K (m' + 1) f) (revP K n g)
  rw [show m' + 1 + n = n + (m' + 1) by lib_nat] at hs
  rw [hT, hs]
  calc _ = K.mul (K.mul (sg K ((m' + 1) * n)) (sg K ((m' + 1) * n)))
          (det K (n + (m' + 1)) (sylv K n (revP K (m' + 1) f) (revP K n g))) := by rw [sg_sq]; lib_ring
    _ = _ := by lib_ring

end LibRevRes
#print axioms LibRevRes.blt_succ_false
#print axioms LibRevRes.det_revF
#print axioms LibRevRes.det_revRows
#print axioms LibRevRes.det_revCols
#print axioms LibRevRes.det_revBoth
#print axioms LibRevRes.add_cancel_r
#print axioms LibRevRes.cf_rev_shift
#print axioms LibRevRes.sub_of_eq
#print axioms LibRevRes.sylv_rev
#print axioms LibRevRes.res_rev

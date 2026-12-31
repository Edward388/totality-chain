/-
  lib/DavenportPolya.lean — T46 shared library (G1342): the Davenport–Pólya theorem.

  Ordered commutative ring (YMChain.ORing) with 1 ≠ 0; a, b with a_k, b_k > 0 and a_k a_(k+2) ≤ a_(k+1)² (same for b):
    bx n u v           binomial convolution, recursive form: bx (n+1) u v = bx n (S u) v + bx n u (S v)
    bx_symm            bx n u v = bx n v u
    bx_closed          bx n u v = Σ_j C(n,j) v_j u_(n−j)   (= cv (bw n 1 v) u n)
    conv_fin_lc        u positive log-concave, w = C(n,·) v: (w ⋆ u) log-concave
    cross_lc           Z_(s,t) = bx n (S^s a) (S^t b):  Z_00 Z_11 ≤ Z_10 Z_01      (2×2 Cauchy–Binet)
    davenport_polya    c_n = Σ_k C(n,k) a_k b_(n−k):  c_n c_(n+2) ≤ c_(n+1)²
  Proof: c_(n+1) = Z_10 + Z_01, c_(n+2) = Z_20 + 2 Z_11 + Z_02, c_n = Z_00, and the three inequalities
  Z_00 Z_20 ≤ Z_10², Z_00 Z_02 ≤ Z_01², Z_00 Z_11 ≤ Z_10 Z_01.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LCBinomConv
import lib.PascalLC

namespace LibDavenportPolya
open DetChain LibRing LibSum LibSemi LibNewton YMChain LibCauchyBinet2 LibToeplitzLC LibLCSpread LibLCConv LibLCFin
  LibMacMahon LibLCBinomConv LibLCBinom LibLCProd LibLCHeat LibPascalLC

variable {R : Type} (K : CRing R) (O : ORing K)

/-- Binomial convolution, recursive form. -/
def bx : Nat → (Nat → R) → (Nat → R) → R
  | 0, u, v => K.mul (u 0) (v 0)
  | n + 1, u, v => K.add (bx n (fun i => u (i + 1)) v) (bx n u (fun i => v (i + 1)))

theorem bx_symm : ∀ (n : Nat) (u v : Nat → R), bx K n u v = bx K n v u
  | 0, u, v => by show K.mul (u 0) (v 0) = K.mul (v 0) (u 0); lib_ring
  | n + 1, u, v => by
    show K.add (bx K n (fun i => u (i + 1)) v) (bx K n u (fun i => v (i + 1)))
      = K.add (bx K n (fun i => v (i + 1)) u) (bx K n v (fun i => u (i + 1)))
    rw [bx_symm n (fun i => u (i + 1)) v, bx_symm n u (fun i => v (i + 1))]; lib_ring

theorem bw_zero (n : Nat) (v : Nat → R) (k : Nat) (h : n < k) : bw K n K.one v k = K.zero := by
  obtain ⟨d, hd⟩ := exists_add (Nat.succ_le_of_lt h)
  show K.mul (K.mul (castN K (LibBinom.C n k)) (pw K K.one k)) (v k) = K.zero
  rw [hd, LibBinom.C_gt n d]; show K.mul (K.mul K.zero _) _ = K.zero; lib_ring

/-- Shift: if f vanishes beyond n, then (f ⋆ S g)_n = (f ⋆ g)_(n+1). -/
theorem cv_shift_g (g : Nat → R) : ∀ (n : Nat) (f : Nat → R), (∀ k, n < k → f k = K.zero) →
    cv K f (fun i => g (i + 1)) n = cv K f g (n + 1)
  | 0, f, hf => by
    show K.mul (f 0) (g 1) = K.add (K.mul (f 0) (g 1)) (K.mul (f 1) (g 0))
    rw [hf 1 Nat.zero_lt_one]; lib_ring
  | n + 1, f, hf => by
    show K.add (K.mul (f 0) (g (n + 1 + 1))) (cv K (fun i => f (i + 1)) (fun i => g (i + 1)) n)
      = K.add (K.mul (f 0) (g (n + 1 + 1))) (cv K (fun i => f (i + 1)) g (n + 1))
    rw [cv_shift_g g n (fun i => f (i + 1)) (fun k hk => hf (k + 1) (Nat.succ_lt_succ hk))]

/-- Pascal on the weights: C(m+1, ·) v = C(m, ·) v + shift of C(m, ·) (S v). -/
theorem bw_pascal (m : Nat) (v : Nat → R) : ∀ j,
    bw K (m + 1) K.one v j = K.add (bw K m K.one v j) (sh K (bw K m K.one (fun i => v (i + 1))) j)
  | 0 => by
    show K.mul (K.mul (castN K 1) (pw K K.one 0)) (v 0) = K.add (K.mul (K.mul (castN K (LibBinom.C m 0)) (pw K K.one 0)) (v 0)) K.zero
    rw [LibBinom.C_zero_right]; lib_ring
  | j + 1 => by
    show K.mul (K.mul (castN K (LibBinom.C m j + LibBinom.C m (j + 1))) (pw K K.one (j + 1))) (v (j + 1))
      = K.add (K.mul (K.mul (castN K (LibBinom.C m (j + 1))) (pw K K.one (j + 1))) (v (j + 1)))
          (K.mul (K.mul (castN K (LibBinom.C m j)) (pw K K.one j)) (v (j + 1)))
    rw [LibBinom.castN_add, pw_one, pw_one]; lib_ring

theorem cv_pascal (m : Nat) (v g : Nat → R) (r : Nat) :
    cv K (bw K (m + 1) K.one v) g (r + 1)
      = K.add (cv K (bw K m K.one v) g (r + 1)) (cv K (bw K m K.one (fun i => v (i + 1))) g r) := by
  rw [cv_ext K (r + 1) _ _ g g (bw_pascal K m v) (fun _ => rfl), cv_add_l, cv_sh_l]

/-- Closed form: bx n u v = Σ_j C(n,j) v_j u_(n−j). -/
theorem bx_closed : ∀ (n : Nat) (u v : Nat → R), bx K n u v = cv K (bw K n K.one v) u n
  | 0, u, v => by
    show K.mul (u 0) (v 0) = K.mul (K.mul (K.mul (castN K 1) K.one) (v 0)) (u 0)
    show K.mul (u 0) (v 0) = K.mul (K.mul (K.mul (K.add K.one K.zero) K.one) (v 0)) (u 0)
    lib_ring
  | n + 1, u, v => by
    show K.add (bx K n (fun i => u (i + 1)) v) (bx K n u (fun i => v (i + 1))) = _
    rw [bx_closed n (fun i => u (i + 1)) v, bx_closed n u (fun i => v (i + 1)),
      cv_shift_g K u n _ (fun k hk => bw_zero K n v k hk), cv_pascal]

/-- Shifted closed form: bx n (S^s u) v = (C(n,·) v ⋆ u)_(n+s), s = 1, 2. -/
theorem bx_shift1 (n : Nat) (u v : Nat → R) : bx K n (fun i => u (i + 1)) v = cv K (bw K n K.one v) u (n + 1) := by
  rw [bx_closed, cv_shift_g K u n _ (fun k hk => bw_zero K n v k hk)]

theorem bx_shift2 (n : Nat) (u v : Nat → R) : bx K n (fun i => u (i + 1 + 1)) v = cv K (bw K n K.one v) u (n + 2) := by
  rw [bx_closed, cv_shift_g K (fun i => u (i + 1)) n _ (fun k hk => bw_zero K n v k hk),
    cv_shift_g K u (n + 1) _ (fun k hk => bw_zero K n v k (Nat.lt_trans (Nat.lt_succ_self n) hk))]

section Pos
variable (h10 : K.one ≠ K.zero)

include h10 in
/-- Hypotheses of LCFin for the weights w = C(n, ·) v of a positive log-concave v. -/
theorem w_inner (n : Nat) (v : Nat → R) (hv : ∀ k, Pos K O (v k))
    (hlv : ∀ k, O.le (K.mul (v k) (v (k + 2))) (K.mul (v (k + 1)) (v (k + 1)))) :
    (∀ k, O.le K.zero (bw K n K.one v k)) ∧
    ∀ x t w, O.le (K.mul (bw K n K.one v x) (bw K n K.one v (x + t + t + w)))
      (K.mul (bw K n K.one v (x + t)) (bw K n K.one v (x + t + w))) := by
  have wb := binom_weight_lc K O h10 K.one (one_pos K O h10) n v (fun k => (hv k).1) hlv
  exact ⟨wb.1, fun x t w => lc_inner_fin K O (bw K n K.one v) n wb.1
    (fun k hk => wb.2.2.1 k hk (hv k).2) (fun k hk => wb.2.1 k hk) wb.2.2.2 x t w⟩

include h10 in
/-- **(C(n,·) v) ⋆ u is log-concave at n** (u, v positive log-concave). -/
theorem conv_fin_lc (n : Nat) (u v : Nat → R)
    (hu : ∀ k, Pos K O (u k)) (hlu : ∀ k, O.le (K.mul (u k) (u (k + 2))) (K.mul (u (k + 1)) (u (k + 1))))
    (hv : ∀ k, Pos K O (v k)) (hlv : ∀ k, O.le (K.mul (v k) (v (k + 2))) (K.mul (v (k + 1)) (v (k + 1)))) (k : Nat) :
    O.le (K.mul (cv K (bw K n K.one v) u k) (cv K (bw K n K.one v) u (k + 2)))
      (K.mul (cv K (bw K n K.one v) u (k + 1)) (cv K (bw K n K.one v) u (k + 1))) := by
  have wi := w_inner K O h10 n v hv hlv
  apply le_of_sub_nonneg K O
  rw [conv_lc K u (bw K n K.one v) k 0]
  apply sum_nonneg K O; intro j _
  apply sum_nonneg K O; intro j' _
  unfold lt
  cases Nat.lt_or_ge j j' with
  | inl h =>
    rw [decide_eq_true h]
    show O.le K.zero (K.mul K.one _)
    rw [show ∀ z : R, K.mul K.one z = z from fun z => by lib_ring]
    exact O.mul_nonneg _ _ (minor_rows K O u hu hlu k j j' h) (minor_cols' K O (bw K n K.one v) wi.1 wi.2 j j' h)
  | inr h =>
    rw [decide_eq_false (Nat.not_lt_of_ge h)]
    show O.le K.zero (K.mul K.zero _)
    rw [show ∀ z : R, K.mul K.zero z = K.zero from fun z => by lib_ring]
    exact O.le_refl _

end Pos

/-- Toeplitz minor with rows (r, r+1), any r (u ≥ 0 with the inner inequality). -/
theorem minor_rows_r (u : Nat → R) (hnn : ∀ n, O.le K.zero (u n))
    (hin : ∀ x t w, O.le (K.mul (u x) (u (x + t + t + w))) (K.mul (u (x + t)) (u (x + t + w))))
    (r j j' : Nat) (hj : j < j') : O.le K.zero (det2A K (tz K u) r (r + 1) j j') := by
  unfold det2A
  apply sub_nonneg_of_le K O
  cases Nat.lt_or_ge r j' with
  | inl h =>
    rw [tz_zero K u r j' h, show K.mul K.zero (tz K u (r + 1) j) = K.zero by lib_ring]
    exact O.mul_nonneg _ _ (tz_nonneg' K O u hnn _ _) (tz_nonneg' K O u hnn _ _)
  | inr h =>
    obtain ⟨x, hx⟩ := exists_add h
    obtain ⟨p, hp⟩ := exists_add (Nat.succ_le_of_lt hj)
    rw [tz_eval K u r j (x + p + 1) (by rw [hx, hp]; lib_nat), tz_eval K u (r + 1) j' (x + 1) (by rw [hx]; lib_nat),
      tz_eval K u r j' x hx, tz_eval K u (r + 1) j (x + p + 2) (by rw [hx, hp]; lib_nat)]
    have h2 := hin x 1 p
    rw [show x + 1 + 1 + p = x + p + 2 by lib_nat, show x + 1 + p = x + p + 1 by lib_nat] at h2
    rw [show K.mul (u (x + p + 1)) (u (x + 1)) = K.mul (u (x + 1)) (u (x + p + 1)) by lib_ring]
    exact h2

theorem tz_col0 (f : Nat → R) (j : Nat) : tz K f j 0 = f j := tz_eval K f j 0 j (by lib_nat)

/-- **Cross inequality** Z_00 Z_11 ≤ Z_10 Z_01, Z_(s,t) = bx n (S^s a) (S^t b). -/
theorem cross_lc (n : Nat) (a b : Nat → R)
    (ha : ∀ k, Pos K O (a k)) (hla : ∀ k, O.le (K.mul (a k) (a (k + 2))) (K.mul (a (k + 1)) (a (k + 1))))
    (hb : ∀ k, Pos K O (b k)) (hlb : ∀ k, O.le (K.mul (b k) (b (k + 2))) (K.mul (b (k + 1)) (b (k + 1)))) :
    O.le (K.mul (bx K n a b) (bx K n (fun i => a (i + 1)) (fun i => b (i + 1))))
      (K.mul (bx K n (fun i => a (i + 1)) b) (bx K n a (fun i => b (i + 1)))) := by
  let B : Nat → Nat → R := fun j t => tz K (bw K n K.one (fun i => b (i + t))) j 0
  have hm : ∀ s t e, 0 + (n + s + 1) + e = n + 3 →
      mm K (n + 3) (tz K a) B (n + s) t = cv K (bw K n K.one (fun i => b (i + t))) a (n + s) := by
    intro s t e he
    have m := tz_mm K a (bw K n K.one (fun i => b (i + t))) 0 (n + s) e
    rw [he, show 0 + (n + s) = n + s by lib_nat] at m
    exact m
  have cb := cauchy_binet2 K (n + 3) (tz K a) B n (n + 1) 1 0
  have h00 := hm 0 0 2 (by lib_nat)
  have h01 := hm 0 1 2 (by lib_nat)
  have h10 := hm 1 0 1 (by lib_nat)
  have h11 := hm 1 1 1 (by lib_nat)
  rw [show n + 0 = n by lib_nat] at h00 h01
  rw [h01, h10, h00, h11] at cb
  have e00 : bx K n a b = cv K (bw K n K.one (fun i => b (i + 0))) a n := by
    rw [bx_closed]; rfl
  have e11 : bx K n (fun i => a (i + 1)) (fun i => b (i + 1)) = cv K (bw K n K.one (fun i => b (i + 1))) a (n + 1) :=
    bx_shift1 K n a _
  have e10 : bx K n (fun i => a (i + 1)) b = cv K (bw K n K.one (fun i => b (i + 0))) a (n + 1) := by
    rw [bx_shift1]; rfl
  have e01 : bx K n a (fun i => b (i + 1)) = cv K (bw K n K.one (fun i => b (i + 1))) a n := bx_closed K n a _
  rw [e00, e11, e10, e01]
  apply le_of_sub_nonneg K O
  rw [show K.mul (cv K (bw K n K.one (fun i => b (i + 0))) a (n + 1)) (cv K (bw K n K.one (fun i => b (i + 1))) a n)
      = K.mul (cv K (bw K n K.one (fun i => b (i + 1))) a n) (cv K (bw K n K.one (fun i => b (i + 0))) a (n + 1)) by lib_ring, cb]
  have hin := fun x t w => lc_inner K O a ha hla x t w
  apply sum_nonneg K O; intro j _
  apply sum_nonneg K O; intro j' _
  unfold lt
  cases Nat.lt_or_ge j j' with
  | inl h =>
    rw [decide_eq_true h]
    show O.le K.zero (K.mul K.one _)
    rw [show ∀ z : R, K.mul K.one z = z from fun z => by lib_ring]
    apply O.mul_nonneg _ _ (minor_rows_r K O a (fun k => (ha k).1) hin n j j' h)
    obtain ⟨p, hp⟩ := exists_add (show j + 1 ≤ j' from h)
    unfold det2B
    show O.le K.zero (sub K (K.mul (tz K (bw K n K.one (fun i => b (i + 1))) j 0) (tz K (bw K n K.one (fun i => b (i + 0))) j' 0))
      (K.mul (tz K (bw K n K.one (fun i => b (i + 0))) j 0) (tz K (bw K n K.one (fun i => b (i + 1))) j' 0)))
    rw [tz_col0, tz_col0, tz_col0, tz_col0]
    show O.le K.zero (sub K (K.mul (K.mul (K.mul (castN K (LibBinom.C n j)) (pw K K.one j)) (b (j + 1)))
        (K.mul (K.mul (castN K (LibBinom.C n j')) (pw K K.one j')) (b (j' + 0))))
      (K.mul (K.mul (K.mul (castN K (LibBinom.C n j)) (pw K K.one j)) (b (j + 0)))
        (K.mul (K.mul (castN K (LibBinom.C n j')) (pw K K.one j')) (b (j' + 1)))))
    rw [pw_one, pw_one, hp, show j + 1 + p + 0 = j + 1 + p by lib_nat, show j + 0 = j by lib_nat]
    have l := lc_inner K O b hb hlb j 1 p
    rw [show j + 1 + 1 + p = j + 1 + p + 1 by lib_nat] at l
    have d := sub_nonneg_of_le K O _ _ l
    have c0 := O.mul_nonneg _ _ (castN_nonneg K O (LibBinom.C n j)) (castN_nonneg K O (LibBinom.C n (j + 1 + p)))
    have hh := O.mul_nonneg _ _ c0 d
    unfold sub at hh ⊢
    exact congr_le K O rfl (by lib_ring) hh
  | inr h =>
    rw [decide_eq_false (Nat.not_lt_of_ge h)]
    show O.le K.zero (K.mul K.zero _)
    rw [show ∀ z : R, K.mul K.zero z = K.zero from fun z => by lib_ring]
    exact O.le_refl _

section Main
variable (h10 : K.one ≠ K.zero)

include h10 in
/-- **Davenport–Pólya**: the binomial convolution c_n = Σ_k C(n,k) a_k b_(n−k) of positive log-concave
    sequences is log-concave. -/
theorem davenport_polya (a b : Nat → R)
    (ha : ∀ k, Pos K O (a k)) (hla : ∀ k, O.le (K.mul (a k) (a (k + 2))) (K.mul (a (k + 1)) (a (k + 1))))
    (hb : ∀ k, Pos K O (b k)) (hlb : ∀ k, O.le (K.mul (b k) (b (k + 2))) (K.mul (b (k + 1)) (b (k + 1)))) (n : Nat) :
    O.le (K.mul (bx K n a b) (bx K (n + 2) a b)) (K.mul (bx K (n + 1) a b) (bx K (n + 1) a b)) := by
  -- (i) Z_00 Z_20 ≤ Z_10²
  have i1 := conv_fin_lc K O h10 n a b ha hla hb hlb n
  rw [← bx_closed, ← bx_shift1, ← bx_shift2] at i1
  -- (ii) Z_00 Z_02 ≤ Z_01²
  have i2 := conv_fin_lc K O h10 n b a hb hlb ha hla n
  rw [← bx_closed, ← bx_shift1, ← bx_shift2, bx_symm K n b a, bx_symm K n (fun i => b (i + 1)) a,
    bx_symm K n (fun i => b (i + 1 + 1)) a] at i2
  -- (iii) Z_00 Z_11 ≤ Z_10 Z_01
  have i3 := cross_lc K O n a b ha hla hb hlb
  have i3' := O.add_le_add _ _ _ _ i3 i3
  have s := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ i1 i2) i3'
  show O.le (K.mul (bx K n a b)
      (K.add (K.add (bx K n (fun i => a (i + 1 + 1)) b) (bx K n (fun i => a (i + 1)) (fun i => b (i + 1))))
        (K.add (bx K n (fun i => a (i + 1)) (fun i => b (i + 1))) (bx K n a (fun i => b (i + 1 + 1))))))
    (K.mul (K.add (bx K n (fun i => a (i + 1)) b) (bx K n a (fun i => b (i + 1))))
      (K.add (bx K n (fun i => a (i + 1)) b) (bx K n a (fun i => b (i + 1)))))
  exact congr_le K O (by lib_ring) (by lib_ring) s

include h10 in
/-- Davenport–Pólya, closed form: c_n = Σ_j C(n,j) b_j a_(n−j). -/
theorem davenport_polya_closed (a b : Nat → R)
    (ha : ∀ k, Pos K O (a k)) (hla : ∀ k, O.le (K.mul (a k) (a (k + 2))) (K.mul (a (k + 1)) (a (k + 1))))
    (hb : ∀ k, Pos K O (b k)) (hlb : ∀ k, O.le (K.mul (b k) (b (k + 2))) (K.mul (b (k + 1)) (b (k + 1)))) (n : Nat) :
    O.le (K.mul (cv K (bw K n K.one b) a n) (cv K (bw K (n + 2) K.one b) a (n + 2)))
      (K.mul (cv K (bw K (n + 1) K.one b) a (n + 1)) (cv K (bw K (n + 1) K.one b) a (n + 1))) := by
  have h := davenport_polya K O h10 a b ha hla hb hlb n
  rw [bx_closed, bx_closed, bx_closed] at h
  exact h

end Main

end LibDavenportPolya

#print axioms LibDavenportPolya.bx_symm
#print axioms LibDavenportPolya.bx_closed
#print axioms LibDavenportPolya.conv_fin_lc
#print axioms LibDavenportPolya.cross_lc
#print axioms LibDavenportPolya.davenport_polya
#print axioms LibDavenportPolya.davenport_polya_closed

#print axioms LibDavenportPolya.bw_zero
#print axioms LibDavenportPolya.cv_shift_g
#print axioms LibDavenportPolya.bw_pascal
#print axioms LibDavenportPolya.cv_pascal
#print axioms LibDavenportPolya.bx_shift1
#print axioms LibDavenportPolya.bx_shift2
#print axioms LibDavenportPolya.w_inner
#print axioms LibDavenportPolya.minor_rows_r
#print axioms LibDavenportPolya.tz_col0

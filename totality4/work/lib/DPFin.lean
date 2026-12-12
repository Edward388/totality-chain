/-
  lib/DPFin.lean — T46 shared library (G1345): Davenport–Pólya for finitely supported sequences.

  Ordered commutative ring (YMChain.ORing) with 1 ≠ 0. Inner u: u_x u_(x+t+t+w) ≤ u_(x+t) u_(x+t+w) for all x, t, w.
    conv_hin_lc        u, w ≥ 0 with Inner: (w ⋆ u) log-concave
    cross_hin          Z_00 Z_11 ≤ Z_10 Z_01 (Z_(s,t) = bx n (S^s a) (S^t b)), a ≥ 0, Inner a, Inner b
    dp_hin             c_n c_(n+2) ≤ c_(n+1)² from Inner of a, b and of the weights C(n,·)a, C(n,·)b
    weight_inner       v ≥ 0 log-concave, v_k ≠ 0 exactly for k ≤ M ⇒ C(n,·) v ≥ 0 with Inner
    dp_fin             **Davenport–Pólya** for a, b ≥ 0 log-concave with supports exactly [0, M], [0, N]
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DavenportPolya

namespace LibDPFin
open DetChain LibRing LibSum LibSemi LibNewton YMChain LibCauchyBinet2 LibToeplitzLC LibLCSpread LibLCConv LibLCFin
  LibMacMahon LibLCBinomConv LibLCBinom LibLCProd LibLCHeat LibPascalLC LibDavenportPolya

variable {R : Type} (K : CRing R) (O : ORing K)

/-- The inner (spreading) inequality of a log-concave sequence. -/
def Inner (u : Nat → R) : Prop :=
  ∀ x t w, O.le (K.mul (u x) (u (x + t + t + w))) (K.mul (u (x + t)) (u (x + t + w)))

/-- (w ⋆ u) is log-concave for u, w ≥ 0 with the inner inequality. -/
theorem conv_hin_lc (u w : Nat → R) (hu0 : ∀ k, O.le K.zero (u k)) (hiu : Inner K O u)
    (hw0 : ∀ k, O.le K.zero (w k)) (hiw : Inner K O w) (k : Nat) :
    O.le (K.mul (cv K w u k) (cv K w u (k + 2))) (K.mul (cv K w u (k + 1)) (cv K w u (k + 1))) := by
  apply le_of_sub_nonneg K O
  rw [conv_lc K u w k 0]
  apply sum_nonneg K O; intro j _
  apply sum_nonneg K O; intro j' _
  unfold lt
  cases Nat.lt_or_ge j j' with
  | inl h =>
    rw [decide_eq_true h]
    show O.le K.zero (K.mul K.one _)
    rw [show ∀ z : R, K.mul K.one z = z from fun z => by lib_ring]
    exact O.mul_nonneg _ _ (minor_rows' K O u hu0 hiu k j j' h) (minor_cols' K O w hw0 hiw j j' h)
  | inr h =>
    rw [decide_eq_false (Nat.not_lt_of_ge h)]
    show O.le K.zero (K.mul K.zero _)
    rw [show ∀ z : R, K.mul K.zero z = K.zero from fun z => by lib_ring]
    exact O.le_refl _

/-- Cross inequality Z_00 Z_11 ≤ Z_10 Z_01 under the inner-inequality hypotheses. -/
theorem cross_hin (n : Nat) (a b : Nat → R) (ha0 : ∀ k, O.le K.zero (a k)) (hia : Inner K O a) (hib : Inner K O b) :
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
  apply sum_nonneg K O; intro j _
  apply sum_nonneg K O; intro j' _
  unfold lt
  cases Nat.lt_or_ge j j' with
  | inl h =>
    rw [decide_eq_true h]
    show O.le K.zero (K.mul K.one _)
    rw [show ∀ z : R, K.mul K.one z = z from fun z => by lib_ring]
    apply O.mul_nonneg _ _ (minor_rows_r K O a ha0 hia n j j' h)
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
    have l := hib j 1 p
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

/-- Davenport–Pólya from the inner inequalities of a, b and of their binomial weights. -/
theorem dp_hin (a b : Nat → R) (n : Nat) (ha0 : ∀ k, O.le K.zero (a k)) (hia : Inner K O a)
    (hb0 : ∀ k, O.le K.zero (b k)) (hib : Inner K O b)
    (hwa0 : ∀ k, O.le K.zero (bw K n K.one a k)) (hwia : Inner K O (bw K n K.one a))
    (hwb0 : ∀ k, O.le K.zero (bw K n K.one b k)) (hwib : Inner K O (bw K n K.one b)) :
    O.le (K.mul (bx K n a b) (bx K (n + 2) a b)) (K.mul (bx K (n + 1) a b) (bx K (n + 1) a b)) := by
  have i1 := conv_hin_lc K O a (bw K n K.one b) ha0 hia hwb0 hwib n
  rw [← bx_closed, ← bx_shift1, ← bx_shift2] at i1
  have i2 := conv_hin_lc K O b (bw K n K.one a) hb0 hib hwa0 hwia n
  rw [← bx_closed, ← bx_shift1, ← bx_shift2, bx_symm K n b a, bx_symm K n (fun i => b (i + 1)) a,
    bx_symm K n (fun i => b (i + 1 + 1)) a] at i2
  have i3 := cross_hin K O n a b ha0 hia hib
  have i3' := O.add_le_add _ _ _ _ i3 i3
  have s := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ i1 i2) i3'
  show O.le (K.mul (bx K n a b)
      (K.add (K.add (bx K n (fun i => a (i + 1 + 1)) b) (bx K n (fun i => a (i + 1)) (fun i => b (i + 1))))
        (K.add (bx K n (fun i => a (i + 1)) (fun i => b (i + 1))) (bx K n a (fun i => b (i + 1 + 1))))))
    (K.mul (K.add (bx K n (fun i => a (i + 1)) b) (bx K n a (fun i => b (i + 1))))
      (K.add (bx K n (fun i => a (i + 1)) b) (bx K n a (fun i => b (i + 1)))))
  exact congr_le K O (by lib_ring) (by lib_ring) s

section Fin
variable (h10 : K.one ≠ K.zero)

include h10 in
/-- Binomial weights of a finitely supported nonnegative log-concave sequence satisfy the inner inequality. -/
theorem weight_inner (n : Nat) (v : Nat → R) (M : Nat) (hv0 : ∀ k, O.le K.zero (v k))
    (hlv : ∀ k, O.le (K.mul (v k) (v (k + 2))) (K.mul (v (k + 1)) (v (k + 1))))
    (hpv : ∀ k, k ≤ M → v k ≠ K.zero) (hzv : ∀ k, M < k → v k = K.zero) :
    (∀ k, O.le K.zero (bw K n K.one v k)) ∧ Inner K O (bw K n K.one v) := by
  have wb := binom_weight_lc K O h10 K.one (one_pos K O h10) n v hv0 hlv
  refine ⟨wb.1, ?_⟩
  cases Nat.le_total n M with
  | inl h =>
    have sp := bw_support K O h10 K.one (one_pos K O h10) n v M hv0 hlv hpv hzv n (Nat.le_refl n) h (Or.inl rfl)
    exact fun x t w => lc_inner_fin K O (bw K n K.one v) n wb.1 sp.1 sp.2 wb.2.2.2 x t w
  | inr h =>
    have sp := bw_support K O h10 K.one (one_pos K O h10) n v M hv0 hlv hpv hzv M h (Nat.le_refl M) (Or.inr rfl)
    exact fun x t w => lc_inner_fin K O (bw K n K.one v) M wb.1 sp.1 sp.2 wb.2.2.2 x t w

include h10 in
/-- **Davenport–Pólya, finite supports**: a, b ≥ 0 log-concave with a_k ≠ 0 exactly for k ≤ M and b_k ≠ 0 exactly
    for k ≤ N; then c_n = Σ_j C(n,j) b_j a_(n−j) is log-concave. -/
theorem dp_fin (a b : Nat → R) (M N : Nat)
    (ha0 : ∀ k, O.le K.zero (a k)) (hla : ∀ k, O.le (K.mul (a k) (a (k + 2))) (K.mul (a (k + 1)) (a (k + 1))))
    (hpa : ∀ k, k ≤ M → a k ≠ K.zero) (hza : ∀ k, M < k → a k = K.zero)
    (hb0 : ∀ k, O.le K.zero (b k)) (hlb : ∀ k, O.le (K.mul (b k) (b (k + 2))) (K.mul (b (k + 1)) (b (k + 1))))
    (hpb : ∀ k, k ≤ N → b k ≠ K.zero) (hzb : ∀ k, N < k → b k = K.zero) (n : Nat) :
    O.le (K.mul (cv K (bw K n K.one b) a n) (cv K (bw K (n + 2) K.one b) a (n + 2)))
      (K.mul (cv K (bw K (n + 1) K.one b) a (n + 1)) (cv K (bw K (n + 1) K.one b) a (n + 1))) := by
  have wa := weight_inner K O h10 n a M ha0 hla hpa hza
  have wb := weight_inner K O h10 n b N hb0 hlb hpb hzb
  have h := dp_hin K O a b n ha0 (fun x t w => lc_inner_fin K O a M ha0 hpa hza hla x t w) hb0
    (fun x t w => lc_inner_fin K O b N hb0 hpb hzb hlb x t w) wa.1 wa.2 wb.1 wb.2
  rw [bx_closed, bx_closed, bx_closed] at h
  exact h

end Fin

end LibDPFin

#print axioms LibDPFin.conv_hin_lc
#print axioms LibDPFin.cross_hin
#print axioms LibDPFin.dp_hin
#print axioms LibDPFin.weight_inner
#print axioms LibDPFin.dp_fin

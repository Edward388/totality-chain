/-
  lib/SelfConvNB1.lean — T46 shared library (G1372): T_n/(n+1) is log-concave for T = A ⋆ A, A positive log-concave.

  Ordered commutative ring (YMChain.ORing). Steps of the proof:
    pair_le_mid, cv_le_const   T_(n+1) ≤ (n+2) M, M = A_H A_(H+e), n+1 = 2H+e
    tel_low, tel_high          telescoping of reflected 2×2 minors to M
    kl_pair, double_ge2        KL inequality (DeltaTP2) ⇒ product of telescoped sums ≤ kept Cauchy–Binet terms
    cb_ge                      T_(n+1)² − T_n T_(n+2) ≥ M²
    nb1                        T_(n+1)² ≤ (n+2)² (T_(n+1)² − T_n T_(n+2))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DeltaTP2
import lib.LCGeom
import lib.SqMono

namespace LibSelfConvNB1
open DetChain LibRing LibSum LibSemi YMChain LibLCConv LibPascalLC

variable {R : Type} (K : CRing R) (O : ORing K)

theorem sum_le_mem {A : Type} (f g : A → R) : ∀ l : List A, (∀ x, x ∈ l → O.le (f x) (g x)) →
    O.le (sum (toSemi K) f l) (sum (toSemi K) g l)
  | [], _ => O.le_refl _
  | x :: l, h => by
    show O.le (K.add (f x) (sum (toSemi K) f l)) (K.add (g x) (sum (toSemi K) g l))
    exact O.add_le_add _ _ _ _ (h x (List.Mem.head l)) (sum_le_mem f g l (fun y hy => h y (List.Mem.tail x hy)))

theorem double_ge_sq (δ : Nat → R) (c : Nat → Nat → R) (l : List Nat)
    (h : ∀ p q, p ∈ l → q ∈ l → O.le (K.mul (δ p) (δ q)) (c p q)) :
    O.le (K.mul (sum (toSemi K) δ l) (sum (toSemi K) δ l)) (sum (toSemi K) (fun p => sum (toSemi K) (fun q => c p q) l) l) := by
  have e : K.mul (sum (toSemi K) δ l) (sum (toSemi K) δ l) = sum (toSemi K) (fun p => sum (toSemi K) (fun q => K.mul (δ p) (δ q)) l) l :=
    sum_mul_sum (toSemi K) δ δ l l
  rw [e]
  exact sum_le_mem K O _ _ l (fun p hp => sum_le_mem K O _ _ l (fun q hq => h p q hp hq))

theorem le_cancel_r (j H : Nat) : ∀ k, j + k ≤ H + k → j ≤ H
  | 0, h => h
  | k + 1, h => le_cancel_r j H k (Nat.le_of_succ_le_succ h)

theorem eq_cancel_l (a b c : Nat) : ∀ k, k + a = k + b → a = b
  | 0, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | k + 1, h => eq_cancel_l a b c k (Nat.succ.inj (by rw [Nat.succ_add, Nat.succ_add] at h; exact h))

theorem pair_le_mid_low (A : Nat → R) (hi : LibDPFin.Inner K O A) (H e i j : Nat) (hiH : i ≤ H) (hij : i + j = H + H + e) :
    O.le (K.mul (A i) (A j)) (K.mul (A H) (A (H + e))) := by
  obtain ⟨t, ht⟩ := LibMacMahon.exists_add hiH
  have l := hi i t e
  have hj : j = i + t + t + e := by
    apply eq_cancel_l j (i + t + t + e) 0 i
    rw [hij, ht]; lib_nat
  rw [hj, ht]; exact l

/-- Every antidiagonal product is at most the middle one: i + j = H + H + e, e ≤ 1 ⇒ A_i A_j ≤ A_H A_(H+e). -/
theorem pair_le_mid (A : Nat → R) (hi : LibDPFin.Inner K O A) (H e : Nat) (he : e ≤ 1) (i j : Nat) (hij : i + j = H + H + e) :
    O.le (K.mul (A i) (A j)) (K.mul (A H) (A (H + e))) := by
  cases Nat.le_total i H with
  | inl h => exact pair_le_mid_low K O A hi H e i j h hij
  | inr h =>
    cases Nat.lt_or_ge H i with
    | inl hlt =>
      have hjH : j ≤ H := by
        apply le_cancel_r j H (H + 1)
        have h1 : j + (H + 1) ≤ j + i := Nat.add_le_add_left hlt j
        have h2 : j + i = H + H + e := by rw [Nat.add_comm]; exact hij
        have h3 : H + H + e ≤ H + (H + 1) := by
          rw [show H + (H + 1) = H + H + 1 by lib_nat]; exact Nat.add_le_add_left he (H + H)
        exact Nat.le_trans h1 (h2 ▸ h3)
      have l := pair_le_mid_low K O A hi H e j i hjH (by rw [Nat.add_comm]; exact hij)
      exact congr_le K O (by lib_ring) rfl l
    | inr hge =>
      have hiH : i = H := Nat.le_antisymm hge h
      exact pair_le_mid_low K O A hi H e i j (hiH ▸ Nat.le_refl _) hij

/-- Constant bound for a convolution: f_i g_j ≤ M on i + j = n ⇒ (f ⋆ g)_n ≤ (n+1) M. -/
theorem cv_le_const (M : R) (g : Nat → R) : ∀ (n : Nat) (f : Nat → R),
    (∀ i j, i + j = n → O.le (K.mul (f i) (g j)) M) → O.le (LibNewton.cv K f g n) (K.mul (castN K (n + 1)) M)
  | 0, f, h => congr_le K O rfl (by show M = K.mul (K.add K.one K.zero) M; lib_ring) (h 0 0 rfl)
  | n + 1, f, h => by
    have h0 := h 0 (n + 1) (by lib_nat)
    have ih := cv_le_const M g n (fun i => f (i + 1)) (fun i j hij => h (i + 1) j (by rw [← hij]; lib_nat))
    show O.le (K.add (K.mul (f 0) (g (n + 1))) (LibNewton.cv K (fun i => f (i + 1)) g n)) (K.mul (K.add K.one (castN K (n + 1))) M)
    exact congr_le K O rfl (by lib_ring) (O.add_le_add _ _ _ _ h0 ih)

/-- The shift B = (0, A_0, A_1, …) keeps the inner inequality. -/
theorem inner_sh (A : Nat → R) (h0 : ∀ k, O.le K.zero (A k)) (hi : LibDPFin.Inner K O A) : LibDPFin.Inner K O (LibNewton.sh K A) := by
  have shnn : ∀ m, O.le K.zero (LibNewton.sh K A m) := fun m => by
    cases m with
    | zero => exact O.le_refl _
    | succ m => exact h0 m
  intro x t w
  cases x with
  | zero =>
    show O.le (K.mul K.zero _) _
    exact congr_le K O (by lib_ring) rfl (O.mul_nonneg _ _ (shnn _) (shnn _))
  | succ y =>
    have e1 : y + 1 + t + t + w = (y + t + t + w) + 1 := by lib_nat
    have e2 : y + 1 + t = (y + t) + 1 := by lib_nat
    have e3 : y + t + 1 + w = (y + t + w) + 1 := by lib_nat
    rw [e1, e2, e3]
    exact hi y t w

/-- Telescoping: with B_0 = 0, Σ_(p ≤ m) dl B p (N+1−p) = B_(m+1) B_(d+1) when m + d = N. -/
theorem tel_low (B : Nat → R) (hB : B 0 = K.zero) (N : Nat) : ∀ m d, m + d = N →
    sum (toSemi K) (fun p => LibDeltaTP2.dl K B p (N + 1 - p)) (rng (m + 1)) = K.mul (B (m + 1)) (B (d + 1))
  | 0, d, h => by
    rw [sum_rng_succ (toSemi K)]
    show K.add K.zero (sub K (K.mul (B (0 + 1)) (B (N + 1 - 0))) (K.mul (B 0) (B (N + 1 - 0 + 1)))) = _
    rw [hB, show N + 1 - 0 = N + 1 from rfl, ← h, show 0 + d = d by lib_nat]
    unfold sub; lib_ring
  | m + 1, d, h => by
    rw [sum_rng_succ (toSemi K), tel_low B hB N m (d + 1) (by rw [← h]; lib_nat)]
    have e : N + 1 - (m + 1) = d + 1 := by
      rw [← h, show m + 1 + d + 1 = (m + 1) + (d + 1) by lib_nat]; exact LibMacMahon.sub_left' (m + 1) (d + 1)
    show K.add (K.mul (B (m + 1)) (B (d + 1 + 1))) (sub K (K.mul (B (m + 1 + 1)) (B (N + 1 - (m + 1)))) (K.mul (B (m + 1)) (B (N + 1 - (m + 1) + 1)))) = _
    rw [e]; unfold sub; lib_ring

theorem high_step (B : Nat → R) (N j : Nat) (hj : j ≤ N + 1) :
    LibDeltaTP2.dl K B (N + 1 - j) j = sub K (K.mul (B (N + 2 - j)) (B j)) (K.mul (B (N + 2 - (j + 1))) (B (j + 1))) := by
  obtain ⟨k, hk⟩ := LibMacMahon.exists_add hj
  have e1 : N + 1 - j = k := by rw [hk]; exact LibMacMahon.sub_left' j k
  have e2 : N + 2 - j = k + 1 := by rw [show N + 2 = j + (k + 1) by rw [show N + 2 = N + 1 + 1 from rfl, hk]; lib_nat]; exact LibMacMahon.sub_left' j (k + 1)
  have e3 : N + 2 - (j + 1) = k := by rw [show N + 2 = (j + 1) + k by rw [show N + 2 = N + 1 + 1 from rfl, hk]; lib_nat]; exact LibMacMahon.sub_left' (j + 1) k
  rw [e1, e2, e3]; rfl

/-- Telescoping from the top: d + m ≤ N + 1 ⇒ Σ_(r ≤ m) dl B (N+1−(d+r)) (d+r) = u_d − u_(d+m+1), u_j = B_(N+2−j) B_j. -/
theorem tel_high (B : Nat → R) (N d : Nat) : ∀ m, d + m ≤ N + 1 →
    sum (toSemi K) (fun r => LibDeltaTP2.dl K B (N + 1 - (d + r)) (d + r)) (rng (m + 1))
      = sub K (K.mul (B (N + 2 - d)) (B d)) (K.mul (B (N + 2 - (d + m + 1))) (B (d + m + 1)))
  | 0, h => by
    rw [sum_rng_succ (toSemi K)]
    show K.add K.zero (LibDeltaTP2.dl K B (N + 1 - (d + 0)) (d + 0)) = _
    rw [show d + 0 = d from rfl, high_step K B N d h, show d + 0 + 1 = d + 1 from rfl]
    lib_ring
  | m + 1, h => by
    rw [sum_rng_succ (toSemi K), tel_high B N d m (Nat.le_trans (Nat.le_succ _) h)]
    show K.add _ (LibDeltaTP2.dl K B (N + 1 - (d + (m + 1))) (d + (m + 1))) = _
    rw [high_step K B N (d + (m + 1)) h, show d + (m + 1) = d + m + 1 by lib_nat, show d + m + 1 + 1 = d + (m + 1) + 1 by lib_nat]
    unfold sub; lib_ring

open LibToeplitzLC LibCauchyBinet2 in
theorem tz_col1 (A : Nat → R) : ∀ j, tz K A j 1 = LibNewton.sh K A j
  | 0 => tz_zero K A 0 1 Nat.zero_lt_one
  | i + 1 => tz_eval K A (i + 1) 1 i (by lib_nat)

open LibToeplitzLC LibCauchyBinet2 in
theorem det2B_eq (A : Nat → R) (j j' : Nat) :
    det2B K (tz K A) j j' 0 1 = LibDeltaTP2.dl K (LibNewton.sh K A) j j' := by
  unfold det2B LibDeltaTP2.dl
  rw [tz_col1, tz_col1, tz_eval K A j 0 j (by lib_nat), tz_eval K A j' 0 j' (by lib_nat)]
  show sub K (K.mul (A j) (LibNewton.sh K A j')) (K.mul (LibNewton.sh K A j) (A j'))
    = sub K (K.mul (A j) (LibNewton.sh K A j')) (K.mul (LibNewton.sh K A j) (A j'))
  rfl

open LibToeplitzLC in
theorem tz_succ (f : Nat → R) (r m : Nat) : tz K f (r + 1) (m + 1) = tz K f r m := by
  unfold tz
  cases Nat.lt_or_ge r m with
  | inl h =>
    rw [decide_eq_false (Nat.not_le_of_gt (Nat.succ_lt_succ h)), decide_eq_false (Nat.not_le_of_gt h)]
    rfl
  | inr h =>
    rw [decide_eq_true (Nat.succ_le_succ h), decide_eq_true h, Nat.succ_sub_succ]

open LibToeplitzLC LibCauchyBinet2 in
theorem det2A_eq (A : Nat → R) (N j j' : Nat) :
    det2A K (tz K A) N (N + 1) j j' = LibDeltaTP2.dl K (tz K A (N + 1)) j j' := by
  unfold det2A LibDeltaTP2.dl
  rw [← tz_succ K A N j, ← tz_succ K A N j']
  unfold sub; lib_ring

open LibToeplitzLC in
theorem D_eq (A : Nat → R) (N m : Nat) (hm : m ≤ N + 2) : tz K A (N + 1) m = LibNewton.sh K A (N + 2 - m) := by
  cases Nat.lt_or_ge (N + 1) m with
  | inl h =>
    have hm2 : m = N + 2 := Nat.le_antisymm hm h
    rw [hm2, tz_zero K A (N + 1) (N + 2) (Nat.lt_succ_self _), show N + 2 - (N + 2) = 0 from LibMacMahon.sub_left' (N + 2) 0]
    rfl
  | inr h =>
    obtain ⟨k, hk⟩ := LibMacMahon.exists_add h
    rw [tz_eval K A (N + 1) m k hk, show N + 2 - m = k + 1 by rw [show N + 2 = m + (k + 1) by rw [show N + 2 = N + 1 + 1 from rfl, hk]; lib_nat]; exact LibMacMahon.sub_left' m (k + 1)]
    rfl

theorem sub_succ' (N p : Nat) (hp : p ≤ N + 1) : N + 2 - p = (N + 1 - p) + 1 := by
  obtain ⟨k, hk⟩ := LibMacMahon.exists_add hp
  rw [show N + 2 = p + (k + 1) by rw [show N + 2 = N + 1 + 1 from rfl, hk]; lib_nat, hk, LibMacMahon.sub_left', LibMacMahon.sub_left']

theorem sub_succ2 (N p : Nat) : N + 2 - (p + 1) = N + 1 - p := Nat.succ_sub_succ (N + 1) p

/-- The row minor equals a reflected column minor: dl D p j' = dl B (N+1−j') (N+1−p). -/
theorem cross_eq (A : Nat → R) (N p j' : Nat) (hp : p ≤ N + 1) (hj : j' ≤ N + 1) :
    LibDeltaTP2.dl K (LibToeplitzLC.tz K A (N + 1)) p j' = LibDeltaTP2.dl K (LibNewton.sh K A) (N + 1 - j') (N + 1 - p) := by
  unfold LibDeltaTP2.dl
  rw [D_eq K A N (p + 1) (Nat.succ_le_succ hp), D_eq K A N j' (Nat.le_trans hj (Nat.le_succ _)),
    D_eq K A N p (Nat.le_trans hp (Nat.le_succ _)), D_eq K A N (j' + 1) (Nat.succ_le_succ hj),
    sub_succ2, sub_succ2, sub_succ' N j' hj, sub_succ' N p hp]
  unfold sub; lib_ring

/-- KL in pair form: p + p' = q + j' ⇒ dl B p p' · dl B q j' ≤ dl B p j' · dl B q p'. -/
theorem kl_pair (B : Nat → R) (hi : LibDPFin.Inner K O B) (p p' q j' : Nat) (hs : p + p' = q + j') :
    O.le (K.mul (LibDeltaTP2.dl K B p p') (LibDeltaTP2.dl K B q j')) (K.mul (LibDeltaTP2.dl K B p j') (LibDeltaTP2.dl K B q p')) := by
  cases Nat.lt_or_ge p q with
  | inl h =>
    have hk : j' < p' := by
      apply Nat.lt_of_not_le; intro hle
      have := Nat.add_lt_add_of_lt_of_le h hle
      rw [hs] at this; exact Nat.lt_irrefl _ this
    exact LibDeltaTP2.dl_tp2 K O B hi p q j' p' h hk
  | inr h =>
    cases Nat.lt_or_ge q p with
    | inl h2 =>
      have hk : p' < j' := by
        apply Nat.lt_of_not_le; intro hle
        have := Nat.add_lt_add_of_lt_of_le h2 hle
        rw [← hs] at this; exact Nat.lt_irrefl _ this
      have t := LibDeltaTP2.dl_tp2 K O B hi q p p' j' h2 hk
      exact congr_le K O (by lib_ring) (by lib_ring) t
    | inr h2 =>
      have e : p = q := Nat.le_antisymm h2 h
      subst e
      have e2 : p' = j' := eq_cancel_l p' j' 0 p hs
      subst e2
      exact O.le_refl _

theorem sum_nn {X : Type} (f : X → R) : ∀ l : List X, (∀ x, x ∈ l → O.le K.zero (f x)) → O.le K.zero (sum (toSemi K) f l)
  | [], _ => O.le_refl _
  | x :: l, h => by
    show O.le K.zero (K.add (f x) (sum (toSemi K) f l))
    exact congr_le K O (by lib_ring) rfl (O.add_le_add _ _ _ _ (h x (List.Mem.head l)) (sum_nn f l (fun y hy => h y (List.Mem.tail x hy))))

theorem sum_drop_right {X : Type} (f : X → R) (l1 l2 : List X) (h : ∀ x, x ∈ l2 → O.le K.zero (f x)) :
    O.le (sum (toSemi K) f l1) (sum (toSemi K) f (l1 ++ l2)) := by
  rw [sum_append (toSemi K)]
  exact congr_le K O (by lib_ring) rfl (O.add_le_add _ _ _ _ (O.le_refl (sum (toSemi K) f l1)) (sum_nn K O f l2 h))

theorem sum_drop_left {X : Type} (f : X → R) (l1 l2 : List X) (h : ∀ x, x ∈ l1 → O.le K.zero (f x)) :
    O.le (sum (toSemi K) f l2) (sum (toSemi K) f (l1 ++ l2)) := by
  rw [sum_append (toSemi K)]
  exact congr_le K O (by lib_ring) rfl (O.add_le_add _ _ _ _ (sum_nn K O f l1 h) (O.le_refl (sum (toSemi K) f l2)))

theorem double_ge2 {X Y : Type} (f : X → R) (g : Y → R) (c : X → Y → R) (L1 : List X) (L2 : List Y)
    (h : ∀ p x, p ∈ L1 → x ∈ L2 → O.le (K.mul (f p) (g x)) (c p x)) :
    O.le (K.mul (sum (toSemi K) f L1) (sum (toSemi K) g L2)) (sum (toSemi K) (fun p => sum (toSemi K) (fun x => c p x) L2) L1) := by
  have e : K.mul (sum (toSemi K) f L1) (sum (toSemi K) g L2) = sum (toSemi K) (fun p => sum (toSemi K) (fun x => K.mul (f p) (g x)) L2) L1 :=
    sum_mul_sum (toSemi K) f g L1 L2
  rw [e]
  exact sum_le_mem K O _ _ L1 (fun p hp => sum_le_mem K O _ _ L2 (fun x hx => h p x hp hx))

open LibToeplitzLC LibCauchyBinet2 in
theorem term_nonneg (A : Nat → R) (ha : ∀ k, Pos K O (A k))
    (hla : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) (n j j' : Nat) :
    O.le K.zero (K.mul (lt K j j') (K.mul (det2A K (tz K A) (n + 1) (n + 2) j j') (det2B K (tz K A) j j' 0 1))) := by
  unfold lt
  cases Nat.lt_or_ge j j' with
  | inl h =>
    rw [decide_eq_true h]
    show O.le K.zero (K.mul K.one _)
    rw [show ∀ z : R, K.mul K.one z = z from fun z => by lib_ring]
    exact O.mul_nonneg _ _ (minor_rows K O A ha hla n j j' h) (minor_cols K O A ha hla j j' h)
  | inr h =>
    rw [decide_eq_false (Nat.not_lt_of_ge h)]
    show O.le K.zero (K.mul K.zero _)
    rw [show ∀ z : R, K.mul K.zero z = K.zero from fun z => by lib_ring]
    exact O.le_refl _

open LibToeplitzLC LibCauchyBinet2 in
/-- **CB ≥ M²**: T_N² − T_(N−1) T_(N+1) ≥ (A_H A_(H+e))², N = n+1 = H+H+e, e ≤ 1. -/
theorem cb_ge (A : Nat → R) (ha : ∀ k, Pos K O (A k))
    (hla : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (n H e : Nat) (hN : n + 1 = H + H + e) :
    O.le (K.mul (K.mul (A H) (A (H + e))) (K.mul (A H) (A (H + e))))
      (sub K (K.mul (LibNewton.cv K A A (n + 1)) (LibNewton.cv K A A (n + 1))) (K.mul (LibNewton.cv K A A n) (LibNewton.cv K A A (n + 2)))) := by
  have hi : LibDPFin.Inner K O A := fun x t w => LibLCSpread.lc_inner K O A ha hla x t w
  have hiB := inner_sh K O A (fun k => (ha k).1) hi
  rw [conv_lc K A A n 0]
  let term : Nat → Nat → R := fun j j' => K.mul (lt K j j') (K.mul (det2A K (tz K A) (n + 1) (n + 2) j j') (det2B K (tz K A) j j' 0 1))
  show O.le _ (sum (toSemi K) (fun j => sum (toSemi K) (fun j' => term j j') (rng (n + 3 + 0))) (rng (n + 3 + 0)))
  have tnn : ∀ j j', O.le K.zero (term j j') := fun j j' => term_nonneg K O A ha hla n j j'
  let d := H + e + 1
  have e1 : n + 3 + 0 = (H + 1) + d := by show n + 3 + 0 = (H + 1) + (H + e + 1); rw [show n + 3 + 0 = (n + 1) + 2 by lib_nat, hN]; lib_nat
  have e2 : n + 3 + 0 = d + (H + 1) := by rw [e1]; lib_nat
  -- outer: keep j < H+1
  have step1 : O.le (sum (toSemi K) (fun j => sum (toSemi K) (fun j' => term j j') (rng (n + 3 + 0))) (rng (H + 1)))
      (sum (toSemi K) (fun j => sum (toSemi K) (fun j' => term j j') (rng (n + 3 + 0))) (rng (n + 3 + 0))) := by
    rw [e1, rng_add (H + 1) d]
    exact sum_drop_right K O _ _ _ (fun j _ => sum_nn K O _ _ (fun j' _ => tnn j j'))
  -- inner: keep j' = d + r
  have step2 : O.le (sum (toSemi K) (fun j => sum (toSemi K) (fun r => term j (d + r)) (rng (H + 1))) (rng (H + 1)))
      (sum (toSemi K) (fun j => sum (toSemi K) (fun j' => term j j') (rng (n + 3 + 0))) (rng (H + 1))) := by
    apply sum_le_mem K O _ _ _ (fun j _ => ?_)
    rw [e2, rng_add d (H + 1), sum_append (toSemi K), sum_map (toSemi K) (fun j' => term j j') (fun i => d + i) (rng (H + 1))]
    exact congr_le K O (by lib_ring) rfl (O.add_le_add _ _ _ _ (sum_nn K O _ _ (fun j' _ => tnn j j')) (O.le_refl _))
  -- termwise bound
  let B := LibNewton.sh K A
  let N := n + 1
  have hB0 : B 0 = K.zero := rfl
  have step3 := double_ge2 K O (fun p => LibDeltaTP2.dl K B p (N + 1 - p)) (fun r => LibDeltaTP2.dl K B (N + 1 - (d + r)) (d + r))
    (fun j r => term j (d + r)) (rng (H + 1)) (rng (H + 1)) (fun p r hp hr => by
      have hp' : p < H + 1 := LibBinom.mem_rng hp
      have hr' : r < H + 1 := LibBinom.mem_rng hr
      have hdH : d + H = N + 1 := by show H + e + 1 + H = n + 1 + 1; rw [hN]; lib_nat
      have hpj : p < d + r := Nat.lt_of_lt_of_le hp'
        (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_right H e)) (Nat.le_add_right (H + e + 1) r))
      have hp1 : p ≤ N + 1 := Nat.le_trans (Nat.le_of_lt_succ hp') (show H ≤ N + 1 by rw [← hdH]; exact Nat.le_add_left H d)
      have hj1 : d + r ≤ N + 1 := by rw [← hdH]; exact Nat.add_le_add_left (Nat.le_of_lt_succ hr') d
      obtain ⟨k1, hk1⟩ := LibMacMahon.exists_add hp1
      obtain ⟨k2, hk2⟩ := LibMacMahon.exists_add hj1
      have s1 : N + 1 - p = k1 := by rw [hk1]; exact LibMacMahon.sub_left' p k1
      have s2 : N + 1 - (d + r) = k2 := by rw [hk2]; exact LibMacMahon.sub_left' (d + r) k2
      have kl := kl_pair K O B hiB p k1 k2 (d + r) (by rw [← hk1, Nat.add_comm k2, ← hk2])
      show O.le (K.mul (LibDeltaTP2.dl K B p (N + 1 - p)) (LibDeltaTP2.dl K B (N + 1 - (d + r)) (d + r)))
        (K.mul (lt K p (d + r)) (K.mul (det2A K (tz K A) (n + 1) (n + 1 + 1) p (d + r)) (det2B K (tz K A) p (d + r) 0 1)))
      unfold lt
      rw [decide_eq_true hpj, det2A_eq K A (n + 1) p (d + r), det2B_eq K A p (d + r), cross_eq K A (n + 1) p (d + r) hp1 hj1, s1, s2]
      show O.le (K.mul (LibDeltaTP2.dl K B p k1) (LibDeltaTP2.dl K B k2 (d + r)))
        (K.mul K.one (K.mul (LibDeltaTP2.dl K B k2 k1) (LibDeltaTP2.dl K B p (d + r))))
      exact congr_le K O rfl (by lib_ring) kl)
  have tl := tel_low K B hB0 N H (H + e) (by show H + (H + e) = n + 1; rw [hN]; lib_nat)
  have th := tel_high K B N d H (by show H + e + 1 + H ≤ n + 1 + 1; rw [hN]; exact Nat.le_of_eq (by lib_nat))
  have f1 : N + 2 - d = H + 1 := by
    show n + 1 + 2 - (H + e + 1) = H + 1
    rw [hN, show H + H + e + 2 = (H + e + 1) + (H + 1) by lib_nat]; exact LibMacMahon.sub_left' _ _
  have f2 : N + 2 - (d + H + 1) = 0 := by
    show n + 1 + 2 - (H + e + 1 + H + 1) = 0
    rw [hN, show H + H + e + 2 = (H + e + 1 + H + 1) + 0 by lib_nat]; exact LibMacMahon.sub_left' _ _
  rw [f1, f2, hB0] at th
  rw [tl, th] at step3
  have eM : K.mul (K.mul (A H) (A (H + e))) (K.mul (A H) (A (H + e)))
      = K.mul (K.mul (B (H + 1)) (B (H + e + 1))) (sub K (K.mul (B (H + 1)) (B d)) (K.mul K.zero (B (d + H + 1)))) := by
    show _ = K.mul (K.mul (A H) (A (H + e))) (sub K (K.mul (A H) (A (H + e))) (K.mul K.zero (B (d + H + 1))))
    unfold sub; lib_ring
  rw [eM]
  exact O.le_trans _ _ _ step3 (O.le_trans _ _ _ step2 step1)

theorem half_split : ∀ m : Nat, ∃ H e, e ≤ 1 ∧ m = H + H + e
  | 0 => ⟨0, 0, Nat.zero_le _, rfl⟩
  | m + 1 => by
    obtain ⟨H, e, he, hm⟩ := half_split m
    match e, he, hm with
    | 0, _, hm => exact ⟨H, 1, Nat.le_refl _, by rw [hm]⟩
    | 1, _, hm => exact ⟨H + 1, 0, Nat.zero_le _, by rw [hm]; lib_nat⟩
    | k + 2, he, _ => exact absurd he (Nat.not_succ_le_zero k ∘ Nat.le_of_succ_le_succ)

/-- **G1372 (r = 1)**: for a positive log-concave A and T = A ⋆ A, T_(n+1)/(n+2) is log-concave:
    T_(n+1)² ≤ (n+2)² (T_(n+1)² − T_n T_(n+2)). -/
theorem nb1 (A : Nat → R) (ha : ∀ k, Pos K O (A k))
    (hla : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) (n : Nat) :
    O.le (K.mul (LibNewton.cv K A A (n + 1)) (LibNewton.cv K A A (n + 1)))
      (K.mul (K.mul (castN K (n + 2)) (castN K (n + 2)))
        (sub K (K.mul (LibNewton.cv K A A (n + 1)) (LibNewton.cv K A A (n + 1))) (K.mul (LibNewton.cv K A A n) (LibNewton.cv K A A (n + 2))))) := by
  obtain ⟨H, e, he, hN⟩ := half_split (n + 1)
  have hi : LibDPFin.Inner K O A := fun x t w => LibLCSpread.lc_inner K O A ha hla x t w
  let M := K.mul (A H) (A (H + e))
  have hT : O.le (LibNewton.cv K A A (n + 1)) (K.mul (castN K (n + 2)) M) :=
    cv_le_const K O M A (n + 1) A (fun i j hij => pair_le_mid K O A hi H e he i j (by rw [hij, hN]))
  have hT0 : O.le K.zero (LibNewton.cv K A A (n + 1)) :=
    LibLCGeom.cv_nonneg K O (n + 1) A A (fun i => (ha i).1) (fun j => (ha j).1)
  have sq := LibSqMono.sq_le_sq_O K O hT0 hT
  have cb := cb_ge K O A ha hla n H e hN
  have cc : O.le K.zero (K.mul (castN K (n + 2)) (castN K (n + 2))) :=
    O.mul_nonneg _ _ (LibLCHeat.castN_nonneg K O _) (LibLCHeat.castN_nonneg K O _)
  have m2 := O.mul_le_mul_right _ _ _ cb cc
  refine O.le_trans _ _ _ sq (congr_le K O (by lib_ring) (by lib_ring) m2)

end LibSelfConvNB1

#print axioms LibSelfConvNB1.sum_le_mem
#print axioms LibSelfConvNB1.double_ge_sq
#print axioms LibSelfConvNB1.pair_le_mid
#print axioms LibSelfConvNB1.cv_le_const
#print axioms LibSelfConvNB1.inner_sh
#print axioms LibSelfConvNB1.tel_low
#print axioms LibSelfConvNB1.tel_high
#print axioms LibSelfConvNB1.det2B_eq
#print axioms LibSelfConvNB1.det2A_eq
#print axioms LibSelfConvNB1.cross_eq
#print axioms LibSelfConvNB1.kl_pair
#print axioms LibSelfConvNB1.double_ge2
#print axioms LibSelfConvNB1.sum_drop_left
#print axioms LibSelfConvNB1.cb_ge
#print axioms LibSelfConvNB1.nb1

#print axioms LibSelfConvNB1.le_cancel_r
#print axioms LibSelfConvNB1.eq_cancel_l
#print axioms LibSelfConvNB1.pair_le_mid_low
#print axioms LibSelfConvNB1.high_step
#print axioms LibSelfConvNB1.tz_col1
#print axioms LibSelfConvNB1.tz_succ
#print axioms LibSelfConvNB1.D_eq
#print axioms LibSelfConvNB1.sub_succ'
#print axioms LibSelfConvNB1.sub_succ2
#print axioms LibSelfConvNB1.sum_nn
#print axioms LibSelfConvNB1.sum_drop_right
#print axioms LibSelfConvNB1.term_nonneg
#print axioms LibSelfConvNB1.half_split

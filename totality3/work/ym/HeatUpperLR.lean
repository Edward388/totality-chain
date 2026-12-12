/-
  ym/HeatUpperLR — T45, G56 (upper ratio bound for the heat bond-moving product, small Q):
  for 0 ≤ Q ≤ 1 with 16Q⁶ ≤ 1, every truncation L and every n,
    C_{n+1}(L) ≤ 6 Q^{2n+4} C_n(L),
  and hence, for 6Q ≤ 1, (n+1) C_{n+1}(L) ≤ (n+2) Q^{2n+3} C_n(L)  (H·H ≼_LR K_Q, upper side).
  Method: every pair (j,k) with j + k = n+1 is charged to the pair obtained by lowering its larger index
  (ratio H_{a+1} ≤ 2Q^{4a+6}H_a with 4a+6 ≥ 2n+4); the distance tail is bounded by H₁·H_{n+2}.
  Lean 4 core only, no axioms.
-/
import ym.HeatAssemble

namespace HeatUpperLR

open YMChain LinkIntegral SU2Char QBinom SecondRingC1 CgSplit

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (Q : R)

/-- left-lowered pair weight: gl(a+1,k) = g_n(a,k) -/
def gl (n : Nat) : Nat → Nat → R
  | 0, _ => K.zero
  | a + 1, k => HeatAssemble.g K Q n a k

/-- right-lowered pair weight: gr(j,b+1) = g_n(j,b) -/
def gr (n j : Nat) : Nat → R
  | 0 => K.zero
  | b + 1 => HeatAssemble.g K Q n j b

theorem mul_le_l (c a b : R) (hc : O.le K.zero c) (h : O.le a b) : O.le (K.mul c a) (K.mul c b) := by
  have := O.mul_le_mul_right _ _ c h hc
  rw [K.mul_comm a c, K.mul_comm b c] at this; exact this

theorem g_nn (h1 : O.le K.zero K.one) (hQ0 : O.le K.zero Q) (n j k : Nat) : O.le K.zero (HeatAssemble.g K Q n j k) := by
  unfold HeatAssemble.g
  exact O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (O.mul_nonneg _ _ (hH_nn K O h1 Q hQ0 j) (hH_nn K O h1 Q hQ0 k))

theorem gl_nn (h1 : O.le K.zero K.one) (hQ0 : O.le K.zero Q) (n : Nat) : ∀ j k, O.le K.zero (gl K Q n j k)
  | 0, _ => O.le_refl _
  | a + 1, k => g_nn K O Q h1 hQ0 n a k

theorem gr_nn (h1 : O.le K.zero K.one) (hQ0 : O.le K.zero Q) (n j : Nat) : ∀ k, O.le K.zero (gr K Q n j k)
  | 0 => O.le_refl _
  | b + 1 => g_nn K O Q h1 hQ0 n j b

theorem idx (a k s : Nat) (hs : a + 1 = k + s) : 4 * a + 6 = (2 * (a + k) + 4) + 2 * s := by
  have e : 4 * a + 6 = 2 * (a + 1) + (2 * a + 4) := by lib_nat
  rw [hs] at e
  rw [e]; lib_nat

/-- H_{a+1} ≤ 2 Q^e H_a whenever 4a + 6 = e + d -/
theorem ratio_up (h1 : O.le K.zero K.one) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (a e d : Nat)
    (he : 4 * a + 6 = e + d) :
    O.le (hH K Q (a + 1)) (K.mul (K.mul (cN K 2) (pwR K Q e)) (hH K Q a)) := by
  have r := HeatTail.ratio_m K O h1 Q hQ0 a
  rw [he] at r
  have p := SmallQ.pw_anti K O h1 Q hQ0 hQ1 e d
  have p2 := O.mul_le_mul_right _ _ (K.mul (cN K 2) (hH K Q a)) p
    (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 2) (hH_nn K O h1 Q hQ0 a))
  rw [show K.mul (pwR K Q (e + d)) (K.mul (cN K 2) (hH K Q a)) = K.mul (K.mul (cN K 2) (pwR K Q (e + d))) (hH K Q a) by lib_ring,
    show K.mul (pwR K Q e) (K.mul (cN K 2) (hH K Q a)) = K.mul (K.mul (cN K 2) (pwR K Q e)) (hH K Q a) by lib_ring] at p2
  exact O.le_trans _ _ _ r p2

/-- pointwise charge: g_{n+1}(j,k) ≤ 2Q^{2n+4} (gl(j,k) + gr(j,k)) -/
theorem pt (h1 : O.le K.zero K.one) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (n j k : Nat) :
    O.le (HeatAssemble.g K Q (n + 1) j k)
      (K.mul (K.mul (cN K 2) (pwR K Q (2 * n + 4))) (K.add (gl K Q n j k) (gr K Q n j k))) := by
  have hHn := hH_nn K O h1 Q hQ0
  have c0 : O.le K.zero (K.mul (cN K 2) (pwR K Q (2 * n + 4))) :=
    O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 2) (AreaLower.pw_nn K O Q hQ0 h1 _)
  have gln := gl_nn K O Q h1 hQ0 n j k
  have grn := gr_nn K O Q h1 hQ0 n j k
  cases Nat.decEq (j + k) (n + 1) with
  | isFalse h =>
    rw [HeatAssemble.g_ne K Q (n + 1) j k h]
    have := O.add_le_add _ _ _ _ gln grn
    rw [show K.add K.zero K.zero = K.zero by lib_ring] at this
    exact O.mul_nonneg _ _ c0 this
  | isTrue h =>
    rw [HeatAssemble.g_eq K Q (n + 1) j k h]
    cases Nat.lt_or_ge j k with
    | inr hkj =>
      cases j with
      | zero =>
        have t : 0 + k ≤ 0 + 0 := Nat.add_le_add (Nat.le_refl 0) hkj
        rw [h] at t
        exact absurd t (Nat.not_succ_le_zero n)
      | succ a =>
        have hn : a + k = n := Nat.succ.inj (show a + k + 1 = n + 1 by rw [show a + k + 1 = a + 1 + k by lib_nat]; exact h)
        obtain ⟨s, hs⟩ := HeatAssemble.ex_add k (a + 1) hkj
        have e := idx a k s hs
        rw [hn] at e
        have r := ratio_up K O Q h1 hQ0 hQ1 a (2 * n + 4) (2 * s) e
        have m := O.mul_le_mul_right _ _ (hH K Q k) r (hHn k)
        have m2 : O.le (K.mul (hH K Q (a + 1)) (hH K Q k))
            (K.mul (K.mul (cN K 2) (pwR K Q (2 * n + 4))) (K.mul (hH K Q a) (hH K Q k))) := by
          rw [show K.mul (K.mul (cN K 2) (pwR K Q (2 * n + 4))) (K.mul (hH K Q a) (hH K Q k))
            = K.mul (K.mul (K.mul (cN K 2) (pwR K Q (2 * n + 4))) (hH K Q a)) (hH K Q k) by lib_ring]
          exact m
        have gle : gl K Q n (a + 1) k = K.mul (hH K Q a) (hH K Q k) := HeatAssemble.g_eq K Q n a k hn
        have u : O.le (K.mul (hH K Q a) (hH K Q k)) (K.add (gl K Q n (a + 1) k) (gr K Q n (a + 1) k)) := by
          rw [gle]
          have := O.add_le_add _ _ _ _ (O.le_refl (K.mul (hH K Q a) (hH K Q k))) grn
          rw [show K.add (K.mul (hH K Q a) (hH K Q k)) K.zero = K.mul (hH K Q a) (hH K Q k) by lib_ring] at this
          exact this
        exact O.le_trans _ _ _ m2 (mul_le_l K O _ _ _ c0 u)
    | inl hjk =>
      cases k with
      | zero => exact absurd hjk (Nat.not_lt_zero j)
      | succ b =>
        have hn : j + b = n := Nat.succ.inj (by show j + b + 1 = n + 1; exact h)
        obtain ⟨s, hs⟩ := HeatAssemble.ex_add j (b + 1) (Nat.le_of_lt hjk)
        have e := idx b j s hs
        rw [Nat.add_comm b j, hn] at e
        have r := ratio_up K O Q h1 hQ0 hQ1 b (2 * n + 4) (2 * s) e
        have m := mul_le_l K O (hH K Q j) _ _ (hHn j) r
        have m2 : O.le (K.mul (hH K Q j) (hH K Q (b + 1)))
            (K.mul (K.mul (cN K 2) (pwR K Q (2 * n + 4))) (K.mul (hH K Q j) (hH K Q b))) := by
          rw [show K.mul (K.mul (cN K 2) (pwR K Q (2 * n + 4))) (K.mul (hH K Q j) (hH K Q b))
            = K.mul (hH K Q j) (K.mul (K.mul (cN K 2) (pwR K Q (2 * n + 4))) (hH K Q b)) by lib_ring]
          exact m
        have gre : gr K Q n j (b + 1) = K.mul (hH K Q j) (hH K Q b) := HeatAssemble.g_eq K Q n j b hn
        have u : O.le (K.mul (hH K Q j) (hH K Q b)) (K.add (gl K Q n j (b + 1)) (gr K Q n j (b + 1))) := by
          rw [gre]
          have := O.add_le_add _ _ _ _ gln (O.le_refl (K.mul (hH K Q j) (hH K Q b)))
          rw [show K.add K.zero (K.mul (hH K Q j) (hH K Q b)) = K.mul (hH K Q j) (hH K Q b) by lib_ring] at this
          exact this
        exact O.le_trans _ _ _ m2 (mul_le_l K O _ _ _ c0 u)

theorem S_eq (n L : Nat) :
    HeatUpper.S K (hH K Q) L n = sumN K (fun j => sumN K (fun k => HeatAssemble.g K Q n j k) L) L := rfl

theorem sum_gl (h1 : O.le K.zero K.one) (hQ0 : O.le K.zero Q) (n : Nat) : ∀ L,
    O.le (sumN K (fun j => sumN K (fun k => gl K Q n j k) L) L) (HeatUpper.S K (hH K Q) L n)
  | 0 => O.le_refl _
  | L + 1 => by
    rw [S_eq, sumN_shift K (fun j => sumN K (fun k => gl K Q n j k) (L + 1)) L]
    have z : sumN K (fun k => gl K Q n 0 k) (L + 1) = K.zero := by
      rw [SecondRing.sumN_ext_lt K (fun k => gl K Q n 0 k) (fun _ => K.zero) (L + 1) (fun k _ => rfl), SecondRingShift.sumN_zero]
    have e2 : sumN K (fun a => sumN K (fun k => gl K Q n (a + 1) k) (L + 1)) L
        = sumN K (fun a => sumN K (fun k => HeatAssemble.g K Q n a k) (L + 1)) L := rfl
    rw [z, e2, show K.add K.zero (sumN K (fun a => sumN K (fun k => HeatAssemble.g K Q n a k) (L + 1)) L)
      = sumN K (fun a => sumN K (fun k => HeatAssemble.g K Q n a k) (L + 1)) L by lib_ring]
    exact sumN_succ_ge K O (fun a => sumN K (fun k => HeatAssemble.g K Q n a k) (L + 1))
      (fun a => sumN_nn K O _ (g_nn K O Q h1 hQ0 n a) (L + 1)) L

theorem sum_gr (h1 : O.le K.zero K.one) (hQ0 : O.le K.zero Q) (n : Nat) : ∀ L,
    O.le (sumN K (fun j => sumN K (fun k => gr K Q n j k) L) L) (HeatUpper.S K (hH K Q) L n)
  | 0 => O.le_refl _
  | L + 1 => by
    rw [S_eq]
    apply SecondRingC1.sumN_mono K O; intro j
    show O.le (sumN K (fun k => gr K Q n j k) (L + 1)) (sumN K (fun k => HeatAssemble.g K Q n j k) (L + 1))
    rw [sumN_shift K (fun k => gr K Q n j k) L]
    have e2 : sumN K (fun b => gr K Q n j (b + 1)) L = sumN K (fun b => HeatAssemble.g K Q n j b) L := rfl
    have z : gr K Q n j 0 = K.zero := rfl
    rw [e2, z, show K.add K.zero (sumN K (fun b => HeatAssemble.g K Q n j b) L) = sumN K (fun b => HeatAssemble.g K Q n j b) L by
      lib_ring]
    exact sumN_succ_ge K O _ (g_nn K O Q h1 hQ0 n j) L

/-- main part: Σ_{j+k=n+1} H_j H_k ≤ 2Q^{2n+4} (S_n + S_n) -/
theorem main (h1 : O.le K.zero K.one) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (n L : Nat) :
    O.le (sumN K (fun j => sumN K (fun k => HeatAssemble.g K Q (n + 1) j k) L) L)
      (K.mul (K.mul (cN K 2) (pwR K Q (2 * n + 4))) (K.add (HeatUpper.S K (hH K Q) L n) (HeatUpper.S K (hH K Q) L n))) := by
  have c0 : O.le K.zero (K.mul (cN K 2) (pwR K Q (2 * n + 4))) :=
    O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 2) (AreaLower.pw_nn K O Q hQ0 h1 _)
  have s1 : O.le (sumN K (fun j => sumN K (fun k => HeatAssemble.g K Q (n + 1) j k) L) L)
      (sumN K (fun j => sumN K (fun k => K.mul (K.mul (cN K 2) (pwR K Q (2 * n + 4)))
        (K.add (gl K Q n j k) (gr K Q n j k))) L) L) :=
    SecondRingC1.sumN_mono K O _ _ (fun j => SecondRingC1.sumN_mono K O _ _ (fun k => pt K O Q h1 hQ0 hQ1 n j k) L) L
  rw [SecondRing.sumN_ext_lt K (fun j => sumN K (fun k => K.mul (K.mul (cN K 2) (pwR K Q (2 * n + 4)))
        (K.add (gl K Q n j k) (gr K Q n j k))) L)
      (fun j => K.mul (K.mul (cN K 2) (pwR K Q (2 * n + 4)))
        (K.add (sumN K (fun k => gl K Q n j k) L) (sumN K (fun k => gr K Q n j k) L))) L
      (fun j _ => by rw [sumN_mul, sumN_add]), sumN_mul, sumN_add] at s1
  have t := O.add_le_add _ _ _ _ (sum_gl K O Q h1 hQ0 n L) (sum_gr K O Q h1 hQ0 n L)
  exact O.le_trans _ _ _ s1 (mul_le_l K O _ _ _ c0 t)

/-- distance tail: TT_n ≤ (1+3Q¹⁰) H₁ R0_n (any n) -/
theorem tail_bd (h1 : O.le K.zero K.one) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h2 : O.le (K.mul (cN K 2) (pwR K Q 6)) K.one) (h6 : O.le (K.mul (cN K 6) (pwR K Q 10)) K.one) (n L : Nat) :
    O.le (HeatAssemble.TT K Q n L)
      (K.mul (K.mul (K.add K.one (K.mul (cN K 3) (pwR K Q 10))) (hH K Q 1)) (HeatAssemble.R0 K Q n L)) := by
  have hHn := hH_nn K O h1 Q hQ0
  have nn := fun k => SU2CharExp.cN_nn K O h1 k
  have R0n : O.le K.zero (HeatAssemble.R0 K Q n L) := by
    rw [HeatAssemble.R0_eq]; exact sumN_nn K O _ (fun b => O.mul_nonneg _ _ (nn _) (hHn b)) L
  have col : ∀ k, O.le (sumN K (fun j => K.mul (cN K (HeatAssemble.D n j k)) (K.mul (hH K Q j) (hH K Q k))) L)
      (K.mul (SecondRingShift.sh K (fun k' => hH K Q (k' + 1)) k) (HeatAssemble.R0 K Q n L)) := by
    intro k
    cases k with
    | zero =>
      rw [SecondRing.sumN_ext_lt K _ (fun _ => K.zero) L (fun j _ => by show K.mul (cN K 0) _ = _; unfold cN; lib_ring),
        SecondRingShift.sumN_zero]
      show O.le K.zero (K.mul K.zero (HeatAssemble.R0 K Q n L))
      rw [show K.mul K.zero (HeatAssemble.R0 K Q n L) = K.zero by lib_ring]
      exact O.le_refl _
    | succ k => exact HeatAssemble.tt_col K O Q h1 hQ0 hQ1 h2 n L (k + 1)
  have t1 : O.le (HeatAssemble.TT K Q n L)
      (K.mul (sumN K (SecondRingShift.sh K (fun k' => hH K Q (k' + 1))) L) (HeatAssemble.R0 K Q n L)) := by
    unfold HeatAssemble.TT
    rw [AbelLR.sum_swap K (fun j k => K.mul (cN K (HeatAssemble.D n j k)) (K.mul (hH K Q j) (hH K Q k))) L L,
      K.mul_comm, ← sumN_mul]
    apply SecondRingC1.sumN_mono K O; intro k
    rw [K.mul_comm (HeatAssemble.R0 K Q n L)]; exact col k
  have t2 := SecondRingShift.sh_sum_le K O (fun k' => hH K Q (k' + 1)) (fun k' => hHn _) L
  have t3 := HeatTail.tail K O h1 Q hQ0 hQ1 h6 L 1
  rw [HeatUpper.tl_eq] at t3
  rw [SecondRing.sumN_ext_lt K (fun i => hH K Q (1 + i)) (fun k' => hH K Q (k' + 1)) L (fun i _ => by rw [Nat.add_comm])] at t3
  exact O.le_trans _ _ _ t1 (O.mul_le_mul_right _ _ _ (O.le_trans _ _ _ t2 t3) R0n)

/-- R0_{n+1} = H_{n+2} (or 0) ≤ 2Q^{2n+4} C_n -/
theorem R0_bd (h1 : O.le K.zero K.one) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h2 : O.le (K.mul (cN K 2) (pwR K Q 6)) K.one) (n L : Nat) :
    O.le (HeatAssemble.R0 K Q (n + 1) L) (K.mul (K.mul (cN K 2) (pwR K Q (2 * n + 4))) (C K (hH K Q) L n)) := by
  have hHn := hH_nn K O h1 Q hQ0
  have c0 : O.le K.zero (K.mul (cN K 2) (pwR K Q (2 * n + 4))) :=
    O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 2) (AreaLower.pw_nn K O Q hQ0 h1 _)
  rw [HeatAssemble.R0_eq]
  cases Nat.lt_or_ge (n + 1 + 1) L with
  | inl h =>
    rw [dsum_eq K (hH K Q) (n + 1 + 1) L h]
    have d1 := HeatAssemble.hH_dec K O Q h1 hQ0 hQ1 h2 (n + 1) 1
    have r := ratio_up K O Q h1 hQ0 hQ1 n (2 * n + 4) (2 * n + 2) (by lib_nat)
    have ct := HeatLower.C_ge_term K O h1 (hH K Q) hHn L n 0
      (Nat.lt_of_le_of_lt (Nat.le_add_right n 2) h) (Nat.lt_of_le_of_lt (Nat.zero_le _) h)
    rw [HeatAssemble.hH0, show K.mul (hH K Q n) K.one = hH K Q n by lib_ring, Nat.add_zero] at ct
    exact O.le_trans _ _ _ d1 (O.le_trans _ _ _ r (mul_le_l K O _ _ _ c0 ct))
  | inr h =>
    rw [dsum_zero K (hH K Q) (n + 1 + 1) L h]
    exact O.mul_nonneg _ _ c0 (SecondRingA1.C_nn K O h1 (hH K Q) hHn L n)

/-- numerics: (1+3y)(4 + 2f·(2y)) ≤ 6 for 0 ≤ y, 16y ≤ 1, 0 ≤ f ≤ 2 -/
theorem num6 (h1 : O.le K.zero K.one) (y f : R) (hy : O.le K.zero y) (h16 : O.le (K.mul (cN K 16) y) K.one)
    (hf : O.le f (cN K 2)) :
    O.le (K.mul (K.add K.one (K.mul (cN K 3) y)) (K.add (cN K 4) (K.mul (cN K 2) (K.mul f (K.mul (cN K 2) y))))) (cN K 6) := by
  have nn := fun k => SU2CharExp.cN_nn K O h1 k
  have y4 : O.le K.zero (K.mul (cN K 4) y) := O.mul_nonneg _ _ (nn 4) hy
  have a := O.mul_le_mul_right _ _ _ hf y4
  rw [show K.mul f (K.mul (cN K 4) y) = K.mul (cN K 2) (K.mul f (K.mul (cN K 2) y)) by unfold cN; lib_ring,
    show K.mul (cN K 2) (K.mul (cN K 4) y) = K.mul (cN K 8) y by unfold cN; lib_ring] at a
  have b := O.add_le_add _ _ _ _ (O.le_refl (cN K 4)) a
  have f0 : O.le K.zero (K.add K.one (K.mul (cN K 3) y)) := by
    have := O.add_le_add _ _ _ _ h1 (O.mul_nonneg _ _ (nn 3) hy)
    rw [show K.add K.zero K.zero = K.zero by lib_ring] at this; exact this
  have c := mul_le_l K O _ _ _ f0 b
  rw [show K.mul (K.add K.one (K.mul (cN K 3) y)) (K.add (cN K 4) (K.mul (cN K 8) y))
    = K.add (cN K 4) (K.add (K.mul (cN K 20) y) (K.mul (cN K 24) (K.mul y y))) by unfold cN; lib_ring] at c
  -- 24 y² ≤ 2 y
  have e1 := mul_le_l K O y _ _ hy h16
  rw [show K.mul y (K.mul (cN K 16) y) = K.mul (cN K 16) (K.mul y y) by lib_ring, show K.mul y K.one = y by lib_ring] at e1
  have e2 := mul_le_l K O (cN K 2) _ _ (nn 2) e1
  rw [show K.mul (cN K 2) (K.mul (cN K 16) (K.mul y y)) = K.mul (cN K 32) (K.mul y y) by unfold cN; lib_ring] at e2
  have e3 := O.mul_le_mul_right _ _ (K.mul y y) (SU2CharExp.cN_mono K O h1 24 32 (by decide)) (O.mul_nonneg _ _ hy hy)
  have e4 := O.le_trans _ _ _ e3 e2
  -- 22 y ≤ 2
  have g1 := mul_le_l K O (cN K 2) _ _ (nn 2) h16
  rw [show K.mul (cN K 2) (K.mul (cN K 16) y) = K.mul (cN K 32) y by unfold cN; lib_ring,
    show K.mul (cN K 2) K.one = cN K 2 by unfold cN; lib_ring] at g1
  have g2 := O.mul_le_mul_right _ _ y (SU2CharExp.cN_mono K O h1 22 32 (by decide)) hy
  have g3 := O.le_trans _ _ _ g2 g1
  have s := O.add_le_add _ _ _ _ (O.le_refl (K.mul (cN K 20) y)) e4
  rw [show K.add (K.mul (cN K 20) y) (K.mul (cN K 2) y) = K.mul (cN K 22) y by unfold cN; lib_ring] at s
  have s2 := O.add_le_add _ _ _ _ (O.le_refl (cN K 4)) (O.le_trans _ _ _ s g3)
  rw [show K.add (cN K 4) (cN K 2) = cN K 6 by unfold cN; lib_ring] at s2
  exact O.le_trans _ _ _ c s2

/-- **G56 (ratio form)**: C_{n+1}(L) ≤ 6 Q^{2n+4} C_n(L) for 0 ≤ Q ≤ 1, 16Q⁶ ≤ 1, every n and L -/
theorem upper_ratio (h1 : O.le K.zero K.one) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h16 : O.le (K.mul (cN K 16) (pwR K Q 6)) K.one) (n L : Nat) :
    O.le (C K (hH K Q) L (n + 1)) (K.mul (K.mul (cN K 6) (pwR K Q (2 * n + 4))) (C K (hH K Q) L n)) := by
  have hHn := hH_nn K O h1 Q hQ0
  have nn := fun k => SU2CharExp.cN_nn K O h1 k
  have q6n := AreaLower.pw_nn K O Q hQ0 h1 6
  have up6 : ∀ c, c ≤ 16 → O.le (K.mul (cN K c) (pwR K Q 6)) K.one := fun c hc =>
    O.le_trans _ _ _ (O.mul_le_mul_right _ _ _ (SU2CharExp.cN_mono K O h1 c 16 hc) q6n) h16
  have h2 := up6 2 (by decide)
  have h6 : O.le (K.mul (cN K 6) (pwR K Q 10)) K.one := by
    have a := O.mul_le_mul_right _ _ (cN K 6) (SmallQ.pw_anti K O h1 Q hQ0 hQ1 6 4) (nn 6)
    rw [K.mul_comm, K.mul_comm (pwR K Q 6)] at a
    exact O.le_trans _ _ _ a (up6 6 (by decide))
  have f10le : O.le (K.add K.one (K.mul (cN K 3) (pwR K Q 10))) (cN K 2) := by
    have a := O.mul_le_mul_right _ _ (pwR K Q 10) (SU2CharExp.cN_mono K O h1 3 6 (by decide)) (AreaLower.pw_nn K O Q hQ0 h1 10)
    have b := O.add_le_add _ _ _ _ (O.le_refl K.one) (O.le_trans _ _ _ a h6)
    rw [show K.add K.one K.one = cN K 2 by unfold cN; lib_ring] at b; exact b
  have f10n : O.le K.zero (K.add K.one (K.mul (cN K 3) (pwR K Q 10))) := by
    have := O.add_le_add _ _ _ _ h1 (O.mul_nonneg _ _ (nn 3) (AreaLower.pw_nn K O Q hQ0 h1 10))
    rw [show K.add K.zero K.zero = K.zero by lib_ring] at this; exact this
  have f6n : O.le K.zero (K.add K.one (K.mul (cN K 3) (pwR K Q 6))) := by
    have := O.add_le_add _ _ _ _ h1 (O.mul_nonneg _ _ (nn 3) q6n)
    rw [show K.add K.zero K.zero = K.zero by lib_ring] at this; exact this
  -- (1) C_{n+1} ≤ f6 U
  have u1 := HeatAssemble.C_upper2 K O h1 Q hQ0 hQ1 h6 L (n + 1)
  -- (2) U ≤ Σ g_{n+1} + TT_{n+1}
  have u2 : O.le (sumN K (fun j => sumN K (fun k => K.mul (cN K (SU2Haar.dl k (dist j (n + 1)))) (K.mul (hH K Q j) (hH K Q k))) L) L)
      (K.add (sumN K (fun j => sumN K (fun k => HeatAssemble.g K Q (n + 1) j k) L) L) (HeatAssemble.TT K Q (n + 1) L)) := by
    unfold HeatAssemble.TT
    rw [← sumN_add]
    apply SecondRingC1.sumN_mono K O; intro j
    rw [← sumN_add]
    apply SecondRingC1.sumN_mono K O; intro k
    have := O.mul_le_mul_right _ _ (K.mul (hH K Q j) (hH K Q k))
      (SU2CharExp.cN_mono K O h1 _ _ (HeatAssemble.dl_split j k (n + 1))) (O.mul_nonneg _ _ (hHn j) (hHn k))
    rw [cN_add] at this
    unfold HeatAssemble.g
    rw [show K.mul (K.add (cN K (SU2Haar.dl (j + k) (n + 1))) (cN K (HeatAssemble.D (n + 1) j k))) (K.mul (hH K Q j) (hH K Q k))
      = K.add (K.mul (cN K (SU2Haar.dl (j + k) (n + 1))) (K.mul (hH K Q j) (hH K Q k)))
          (K.mul (cN K (HeatAssemble.D (n + 1) j k)) (K.mul (hH K Q j) (hH K Q k))) by lib_ring] at this
    exact this
  have m := main K O Q h1 hQ0 hQ1 n L
  have sc := HeatUpper.S_le_C K O h1 (hH K Q) hHn L n
  have tb := tail_bd K O Q h1 hQ0 hQ1 h2 h6 (n + 1) L
  have rb := R0_bd K O Q h1 hQ0 hQ1 h2 n L
  have Xn := SecondRingA1.C_nn K O h1 (hH K Q) hHn L n
  generalize sumN K (fun j => sumN K (fun k => K.mul (cN K (SU2Haar.dl k (dist j (n + 1)))) (K.mul (hH K Q j) (hH K Q k))) L) L = U at u1 u2
  generalize sumN K (fun j => sumN K (fun k => HeatAssemble.g K Q (n + 1) j k) L) L = M at u2 m
  generalize HeatAssemble.TT K Q (n + 1) L = T at u2 tb
  generalize HeatAssemble.R0 K Q (n + 1) L = r at tb rb
  generalize HeatUpper.S K (hH K Q) L n = S at m sc
  generalize C K (hH K Q) L (n + 1) = C1 at u1 ⊢
  generalize C K (hH K Q) L n = X at sc rb Xn ⊢
  generalize hP : pwR K Q (2 * n + 4) = P at m rb ⊢
  have P0 : O.le K.zero P := hP ▸ AreaLower.pw_nn K O Q hQ0 h1 _
  have c0 : O.le K.zero (K.mul (cN K 2) P) := O.mul_nonneg _ _ (nn 2) P0
  -- M ≤ 2P (X + X)
  have m2 := O.le_trans _ _ _ m (mul_le_l K O _ _ _ c0 (O.add_le_add _ _ _ _ sc sc))
  -- T ≤ f10 H₁ (2P X)
  have t2 := O.le_trans _ _ _ tb (mul_le_l K O _ _ _ (O.mul_nonneg _ _ f10n (hHn 1)) rb)
  have v := O.le_trans _ _ _ u2 (O.add_le_add _ _ _ _ m2 t2)
  have w := O.le_trans _ _ _ u1 (mul_le_l K O _ _ _ f6n v)
  have H1e : hH K Q 1 = K.mul (cN K 2) (pwR K Q 6) := rfl
  rw [H1e] at w
  have nm := num6 K O h1 (pwR K Q 6) (K.add K.one (K.mul (cN K 3) (pwR K Q 10))) q6n h16 f10le
  have PX : O.le K.zero (K.mul P X) := O.mul_nonneg _ _ P0 Xn
  have fin := O.mul_le_mul_right _ _ (K.mul P X) nm PX
  refine O.le_trans _ _ _ w (O.le_trans _ _ _ (by
    rw [show K.mul (K.add K.one (K.mul (cN K 3) (pwR K Q 6))) (K.add (K.mul (K.mul (cN K 2) P) (K.add X X))
        (K.mul (K.mul (K.add K.one (K.mul (cN K 3) (pwR K Q 10))) (K.mul (cN K 2) (pwR K Q 6))) (K.mul (K.mul (cN K 2) P) X)))
      = K.mul (K.mul (K.add K.one (K.mul (cN K 3) (pwR K Q 6))) (K.add (cN K 4) (K.mul (cN K 2)
          (K.mul (K.add K.one (K.mul (cN K 3) (pwR K Q 10))) (K.mul (cN K 2) (pwR K Q 6)))))) (K.mul P X) by unfold cN; lib_ring]
    exact fin) ?_)
  rw [show K.mul (cN K 6) (K.mul P X) = K.mul (K.mul (cN K 6) P) X by lib_ring]
  exact O.le_refl _

/-- **G56 (LR form, 6Q ≤ 1)**: (n+1) C_{n+1}(L) ≤ (n+2) Q^{2n+3} C_n(L) -/
theorem upper_lr (h1 : O.le K.zero K.one) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h16 : O.le (K.mul (cN K 16) (pwR K Q 6)) K.one) (h6Q : O.le (K.mul (cN K 6) (pwR K Q 1)) K.one) (n L : Nat) :
    O.le (K.mul (cN K (n + 1)) (C K (hH K Q) L (n + 1)))
      (K.mul (cN K (n + 2)) (K.mul (pwR K Q (2 * n + 3)) (C K (hH K Q) L n))) := by
  have nn := fun k => SU2CharExp.cN_nn K O h1 k
  have hHn := hH_nn K O h1 Q hQ0
  have Xn := SecondRingA1.C_nn K O h1 (hH K Q) hHn L n
  have u := upper_ratio K O Q h1 hQ0 hQ1 h16 n L
  rw [show 2 * n + 4 = 2 * n + 3 + 1 from rfl, GKS.pwR_add] at u
  have PX := O.mul_nonneg _ _ (AreaLower.pw_nn K O Q hQ0 h1 (2 * n + 3)) Xn
  have a := O.mul_le_mul_right _ _ (K.mul (pwR K Q (2 * n + 3)) (C K (hH K Q) L n)) h6Q PX
  rw [K.one_mul, show K.mul (K.mul (cN K 6) (pwR K Q 1)) (K.mul (pwR K Q (2 * n + 3)) (C K (hH K Q) L n))
    = K.mul (K.mul (cN K 6) (K.mul (pwR K Q (2 * n + 3)) (pwR K Q 1))) (C K (hH K Q) L n) by lib_ring] at a
  have b := O.le_trans _ _ _ u a
  have c := mul_le_l K O (cN K (n + 1)) _ _ (nn _) b
  have d := O.mul_le_mul_right _ _ (K.mul (pwR K Q (2 * n + 3)) (C K (hH K Q) L n))
    (SU2CharExp.cN_mono K O h1 (n + 1) (n + 2) (Nat.le_succ _)) PX
  exact O.le_trans _ _ _ c d

end HeatUpperLR

#print axioms HeatUpperLR.mul_le_l
#print axioms HeatUpperLR.g_nn
#print axioms HeatUpperLR.gl_nn
#print axioms HeatUpperLR.gr_nn
#print axioms HeatUpperLR.idx
#print axioms HeatUpperLR.ratio_up
#print axioms HeatUpperLR.pt
#print axioms HeatUpperLR.S_eq
#print axioms HeatUpperLR.sum_gl
#print axioms HeatUpperLR.sum_gr
#print axioms HeatUpperLR.main
#print axioms HeatUpperLR.tail_bd
#print axioms HeatUpperLR.R0_bd
#print axioms HeatUpperLR.num6
#print axioms HeatUpperLR.upper_ratio
#print axioms HeatUpperLR.upper_lr

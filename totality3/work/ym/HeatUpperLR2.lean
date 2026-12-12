/-
  ym/HeatUpperLR2 — T45, G56 for 0 ≤ Q ≤ 1/2 (upper LR comparison of the heat product with K_Q):
  for 0 ≤ Q with 2Q ≤ 1, every truncation L and every n,
    (n+1) C_{n+1}(L) ≤ (n+2) Q^{2n+3} C_n(L).
  Sharper charging than HeatUpperLR: a pair (a+1, k) with a+1 ≥ k is charged to (a, k) with the exact ratio
  (a+1) H_{a+1} = (a+2) Q^{4a+6} H_a and (n+1)(a+2) ≤ (n+3)(a+1); a pair (j, b+1) with j ≤ b is charged to (j, b)
  with H_{b+1} ≤ 2 Q^{2n+6} H_b.  Lean 4 core only, no axioms.
-/
import ym.HeatUpperLR
import ym.HeatStepQ58

namespace HeatUpperLR2

open YMChain LinkIntegral SU2Char QBinom SecondRingC1 CgSplit

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (Q : R)

/-- exact heat ratio: (a+1) H_{a+1} = (a+2) Q^{4a+6} H_a -/
theorem ratio_ex (a : Nat) :
    K.mul (cN K (a + 1)) (hH K Q (a + 1)) = K.mul (K.mul (cN K (a + 2)) (pwR K Q (4 * a + 6))) (hH K Q a) := by
  unfold hH
  have eE : (a + 1) * (a + 1 + 2) + (a + 1) * (a + 1 + 2) = (a * (a + 2) + a * (a + 2)) + (4 * a + 6) := by lib_nat
  rw [eE, GKS.pwR_add K Q (a * (a + 2) + a * (a + 2)) (4 * a + 6), show a + 1 + 1 = a + 2 from rfl]
  lib_ring

theorem nat_ineq (a k : Nat) (hk : k ≤ a + 1) : (a + k + 1) * (a + 2) ≤ (a + k + 3) * (a + 1) := by
  have e1 : (a + k + 1) * (a + 2) = (a + k + 1) * (a + 1) + (k + (a + 1)) := by lib_nat
  have e2 : (a + k + 3) * (a + 1) = (a + k + 1) * (a + 1) + ((a + 1) + (a + 1)) := by lib_nat
  rw [e1, e2]
  exact Nat.add_le_add (Nat.le_refl _) (Nat.add_le_add hk (Nat.le_refl _))

theorem idx2 (b j s : Nat) (hs : b = j + s) : 4 * b + 6 = (2 * (j + b) + 6) + 2 * s := by
  subst hs; lib_nat

theorem le_eq (a b : R) (h : a = b) : O.le a b := h ▸ O.le_refl a

theorem le_add_r (x B : R) (hB : O.le K.zero B) : O.le x (K.add x B) := by
  have := O.add_le_add _ _ _ _ (O.le_refl x) hB
  rw [show K.add x K.zero = x by lib_ring] at this; exact this

theorem le_add_l (A x : R) (hA : O.le K.zero A) : O.le x (K.add A x) := by
  have := O.add_le_add _ _ _ _ hA (O.le_refl x)
  rw [show K.add K.zero x = x by lib_ring] at this; exact this

/-- pointwise charge: (n+1) g_{n+1}(j,k) ≤ Q^{2n+4} ((n+3) gl + (n+1)·2Q²·gr) -/
theorem pt2 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (n j k : Nat) :
    O.le (K.mul (cN K (n + 1)) (HeatAssemble.g K Q (n + 1) j k))
      (K.mul (pwR K Q (2 * n + 4)) (K.add (K.mul (cN K (n + 3)) (HeatUpperLR.gl K Q n j k))
        (K.mul (K.mul (cN K (n + 1)) (K.mul (cN K 2) (pwR K Q 2))) (HeatUpperLR.gr K Q n j k)))) := by
  have hHn := hH_nn K O h1 Q hQ0
  have nn := fun k => SU2CharExp.cN_nn K O h1 k
  have P0 := AreaLower.pw_nn K O Q hQ0 h1 (2 * n + 4)
  have x20 := AreaLower.pw_nn K O Q hQ0 h1 2
  have gln := HeatUpperLR.gl_nn K O Q h1 hQ0 n j k
  have grn := HeatUpperLR.gr_nn K O Q h1 hQ0 n j k
  have A0 : O.le K.zero (K.mul (cN K (n + 3)) (HeatUpperLR.gl K Q n j k)) := O.mul_nonneg _ _ (nn _) gln
  have B0 : O.le K.zero (K.mul (K.mul (cN K (n + 1)) (K.mul (cN K 2) (pwR K Q 2))) (HeatUpperLR.gr K Q n j k)) :=
    O.mul_nonneg _ _ (O.mul_nonneg _ _ (nn _) (O.mul_nonneg _ _ (nn 2) x20)) grn
  cases Nat.decEq (j + k) (n + 1) with
  | isFalse h =>
    rw [HeatAssemble.g_ne K Q (n + 1) j k h, show K.mul (cN K (n + 1)) K.zero = K.zero by lib_ring]
    have := O.add_le_add _ _ _ _ A0 B0
    rw [show K.add K.zero K.zero = K.zero by lib_ring] at this
    exact O.mul_nonneg _ _ P0 this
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
        have e := HeatUpperLR.idx a k s hs
        rw [hn] at e
        have pe : O.le (pwR K Q (4 * a + 6)) (pwR K Q (2 * n + 4)) := by
          rw [e]; exact SmallQ.pw_anti K O h1 Q hQ0 hQ1 _ _
        have ni : (n + 1) * (a + 2) ≤ (n + 3) * (a + 1) := by rw [← hn]; exact nat_ineq a k hkj
        have cmono := SU2CharExp.cN_mono K O h1 _ _ ni
        rw [SU2CharExp.cN_mul, SU2CharExp.cN_mul] at cmono
        have Z0 := O.mul_nonneg _ _ (hHn a) (hHn k)
        have st1 := HeatUpperLR.mul_le_l K O (K.mul (cN K (n + 1)) (cN K (a + 2))) _ _ (O.mul_nonneg _ _ (nn _) (nn _))
          (O.mul_le_mul_right _ _ (K.mul (hH K Q a) (hH K Q k)) pe Z0)
        have st2 := O.mul_le_mul_right _ _ (K.mul (pwR K Q (2 * n + 4)) (K.mul (hH K Q a) (hH K Q k))) cmono
          (O.mul_nonneg _ _ P0 Z0)
        have st := O.le_trans _ _ _ st1 st2
        have lhs_eq : K.mul (K.mul (cN K (n + 1)) (K.mul (hH K Q (a + 1)) (hH K Q k))) (cN K (a + 1))
            = K.mul (K.mul (cN K (n + 1)) (cN K (a + 2))) (K.mul (pwR K Q (4 * a + 6)) (K.mul (hH K Q a) (hH K Q k))) := by
          rw [show K.mul (K.mul (cN K (n + 1)) (K.mul (hH K Q (a + 1)) (hH K Q k))) (cN K (a + 1))
            = K.mul (K.mul (cN K (n + 1)) (hH K Q k)) (K.mul (cN K (a + 1)) (hH K Q (a + 1))) by lib_ring, ratio_ex K Q a]
          lib_ring
        rw [← lhs_eq, show K.mul (K.mul (cN K (n + 3)) (cN K (a + 1))) (K.mul (pwR K Q (2 * n + 4)) (K.mul (hH K Q a) (hH K Q k)))
          = K.mul (K.mul (pwR K Q (2 * n + 4)) (K.mul (cN K (n + 3)) (K.mul (hH K Q a) (hH K Q k)))) (cN K (a + 1)) by lib_ring] at st
        have fin := O.pos_cancel _ _ _ (nn _) (GridQ.cN_pos K O h1 h10 a) st
        have gle : HeatUpperLR.gl K Q n (a + 1) k = K.mul (hH K Q a) (hH K Q k) := HeatAssemble.g_eq K Q n a k hn
        rw [gle]
        exact O.le_trans _ _ _ fin (HeatUpperLR.mul_le_l K O _ _ _ P0 (le_add_r K O _ _ B0))
    | inl hjk =>
      cases k with
      | zero => exact absurd hjk (Nat.not_lt_zero j)
      | succ b =>
        have hn : j + b = n := Nat.succ.inj (show j + b + 1 = n + 1 from h)
        obtain ⟨s, hs⟩ := HeatAssemble.ex_add j b (Nat.le_of_lt_succ hjk)
        have e := idx2 b j s hs
        rw [hn] at e
        have r := HeatUpperLR.ratio_up K O Q h1 hQ0 hQ1 b (2 * n + 6) (2 * s) e
        rw [show 2 * n + 6 = 2 * n + 4 + 2 from rfl, GKS.pwR_add K Q (2 * n + 4) 2] at r
        have m := HeatUpperLR.mul_le_l K O (K.mul (cN K (n + 1)) (hH K Q j)) _ _ (O.mul_nonneg _ _ (nn _) (hHn j)) r
        have gre : HeatUpperLR.gr K Q n j (b + 1) = K.mul (hH K Q j) (hH K Q b) := HeatAssemble.g_eq K Q n j b hn
        rw [gre]
        have m2 : O.le (K.mul (cN K (n + 1)) (K.mul (hH K Q j) (hH K Q (b + 1))))
            (K.mul (pwR K Q (2 * n + 4)) (K.mul (K.mul (cN K (n + 1)) (K.mul (cN K 2) (pwR K Q 2))) (K.mul (hH K Q j) (hH K Q b)))) := by
          rw [show K.mul (cN K (n + 1)) (K.mul (hH K Q j) (hH K Q (b + 1))) = K.mul (K.mul (cN K (n + 1)) (hH K Q j)) (hH K Q (b + 1)) by lib_ring,
            show K.mul (pwR K Q (2 * n + 4)) (K.mul (K.mul (cN K (n + 1)) (K.mul (cN K 2) (pwR K Q 2))) (K.mul (hH K Q j) (hH K Q b)))
              = K.mul (K.mul (cN K (n + 1)) (hH K Q j)) (K.mul (K.mul (cN K 2) (K.mul (pwR K Q (2 * n + 4)) (pwR K Q 2))) (hH K Q b)) by lib_ring]
          exact m
        exact O.le_trans _ _ _ m2 (HeatUpperLR.mul_le_l K O _ _ _ P0 (le_add_l K O _ _ A0))

/-- summed charge: (n+1) M_{n+1} ≤ Q^{2n+4} ((n+3) S_n + (n+1)·2Q²·S_n) -/
theorem main2 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (n L : Nat) :
    O.le (K.mul (cN K (n + 1)) (sumN K (fun j => sumN K (fun k => HeatAssemble.g K Q (n + 1) j k) L) L))
      (K.mul (pwR K Q (2 * n + 4)) (K.add (K.mul (cN K (n + 3)) (HeatUpper.S K (hH K Q) L n))
        (K.mul (K.mul (cN K (n + 1)) (K.mul (cN K 2) (pwR K Q 2))) (HeatUpper.S K (hH K Q) L n)))) := by
  have nn := fun k => SU2CharExp.cN_nn K O h1 k
  have P0 := AreaLower.pw_nn K O Q hQ0 h1 (2 * n + 4)
  have c10 : O.le K.zero (K.mul (cN K (n + 1)) (K.mul (cN K 2) (pwR K Q 2))) :=
    O.mul_nonneg _ _ (nn _) (O.mul_nonneg _ _ (nn 2) (AreaLower.pw_nn K O Q hQ0 h1 2))
  rw [← sumN_mul, SecondRing.sumN_ext_lt K (fun j => K.mul (cN K (n + 1)) (sumN K (fun k => HeatAssemble.g K Q (n + 1) j k) L))
    (fun j => sumN K (fun k => K.mul (cN K (n + 1)) (HeatAssemble.g K Q (n + 1) j k)) L) L (fun j _ => by rw [sumN_mul])]
  have s1 := SecondRingC1.sumN_mono K O _ _ (fun j => SecondRingC1.sumN_mono K O _ _ (fun k => pt2 K O Q h1 h10 hQ0 hQ1 n j k) L) L
  rw [SecondRing.sumN_ext_lt K (fun j => sumN K (fun k => K.mul (pwR K Q (2 * n + 4)) (K.add (K.mul (cN K (n + 3)) (HeatUpperLR.gl K Q n j k))
        (K.mul (K.mul (cN K (n + 1)) (K.mul (cN K 2) (pwR K Q 2))) (HeatUpperLR.gr K Q n j k)))) L)
      (fun j => K.mul (pwR K Q (2 * n + 4)) (K.add (K.mul (cN K (n + 3)) (sumN K (fun k => HeatUpperLR.gl K Q n j k) L))
        (K.mul (K.mul (cN K (n + 1)) (K.mul (cN K 2) (pwR K Q 2))) (sumN K (fun k => HeatUpperLR.gr K Q n j k) L)))) L
      (fun j _ => by rw [sumN_mul, sumN_add, sumN_mul, sumN_mul]), sumN_mul, sumN_add, sumN_mul, sumN_mul] at s1
  refine O.le_trans _ _ _ s1 (HeatUpperLR.mul_le_l K O _ _ _ P0 (O.add_le_add _ _ _ _ ?_ ?_))
  · exact HeatUpperLR.mul_le_l K O _ _ _ (nn _) (HeatUpperLR.sum_gl K O Q h1 hQ0 n L)
  · exact HeatUpperLR.mul_le_l K O _ _ _ c10 (HeatUpperLR.sum_gr K O Q h1 hQ0 n L)

/-- numerics: for 2x ≤ 1, 4x₂ ≤ 1, 16y ≤ x₂, 64y ≤ 1, 0 ≤ f ≤ 2, N ≥ 0:
    (1+3y)·x·[(N+3) + (N+1)(2x₂) + (N+1)(f·2y·2)] ≤ N + 2 -/
theorem numG (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (N x x2 y f : R) (hN : O.le K.zero N)
    (hx : O.le K.zero x) (hy : O.le K.zero y) (hf : O.le f (cN K 2))
    (h2x : O.le (K.mul (cN K 2) x) K.one) (h4 : O.le (K.mul (cN K 4) x2) K.one)
    (h16 : O.le (K.mul (cN K 16) y) x2) (h64 : O.le (K.mul (cN K 64) y) K.one) :
    O.le (K.mul (K.add K.one (K.mul (cN K 3) y)) (K.mul x (K.add (K.add N (cN K 3))
      (K.add (K.mul (K.add N K.one) (K.mul (cN K 2) x2)) (K.mul (K.add N K.one) (K.mul (K.mul f (K.mul (cN K 2) y)) (cN K 2)))))))
      (K.add N (cN K 2)) := by
  have nn := fun k => SU2CharExp.cN_nn K O h1 k
  have N1 : O.le K.zero (K.add N K.one) := by
    have := O.add_le_add _ _ _ _ hN h1; rw [show K.add K.zero K.zero = K.zero by lib_ring] at this; exact this
  -- 16 W ≤ 10
  have a1 := O.mul_le_mul_right _ _ (K.mul (cN K 4) y) hf (O.mul_nonneg _ _ (nn 4) hy)
  have b1 := HeatUpperLR.mul_le_l K O (cN K 16) _ _ (nn 16) a1
  rw [show K.mul (cN K 16) (K.mul (cN K 2) (K.mul (cN K 4) y)) = K.mul (cN K 8) (K.mul (cN K 16) y) by unfold cN; lib_ring] at b1
  have b2 := HeatUpperLR.mul_le_l K O (cN K 8) _ _ (nn 8) h16
  have b3 := HeatUpperLR.mul_le_l K O (cN K 10) _ _ (nn 10) h4
  rw [show K.mul (cN K 10) (K.mul (cN K 4) x2) = K.add (K.mul (cN K 32) x2) (K.mul (cN K 8) x2) by unfold cN; lib_ring,
    show K.mul (cN K 10) K.one = cN K 10 by lib_ring] at b3
  have hW := O.le_trans _ _ _ (O.add_le_add _ _ _ _ (O.le_refl (K.mul (cN K 32) x2)) (O.le_trans _ _ _ b1 b2)) b3
  rw [show K.add (K.mul (cN K 32) x2) (K.mul (cN K 16) (K.mul f (K.mul (cN K 4) y)))
    = K.mul (cN K 16) (K.add (K.mul (cN K 2) x2) (K.mul (K.mul f (K.mul (cN K 2) y)) (cN K 2))) by unfold cN; lib_ring] at hW
  -- 16 Bk ≤ 26N + 58
  have hB := O.add_le_add _ _ _ _ (O.le_refl (K.mul (cN K 16) (K.add N (cN K 3)))) (HeatUpperLR.mul_le_l K O _ _ _ N1 hW)
  rw [show K.add (K.mul (cN K 16) (K.add N (cN K 3))) (K.mul (K.add N K.one) (cN K 10)) = K.add (K.mul (cN K 26) N) (cN K 58) by
    unfold cN; lib_ring] at hB
  have Rn : O.le K.zero (K.add (K.mul (cN K 26) N) (cN K 58)) := by
    have := O.add_le_add _ _ _ _ (O.mul_nonneg _ _ (nn 26) hN) (nn 58)
    rw [show K.add K.zero K.zero = K.zero by lib_ring] at this; exact this
  -- (2x)(16Bk) ≤ 26N + 58
  have c1 := HeatUpperLR.mul_le_l K O (K.mul (cN K 2) x) _ _ (O.mul_nonneg _ _ (nn 2) hx) hB
  have c2 := O.mul_le_mul_right _ _ _ h2x Rn
  rw [K.one_mul] at c2
  have c3 := O.le_trans _ _ _ c1 c2
  -- 16 f6 ≤ 17
  have d1 := O.le_trans _ _ _ (O.mul_le_mul_right _ _ y (SU2CharExp.cN_mono K O h1 48 64 (by decide)) hy) h64
  have d2 := O.add_le_add _ _ _ _ (O.le_refl (cN K 16)) d1
  rw [show K.add (cN K 16) (K.mul (cN K 48) y) = K.mul (cN K 16) (K.add K.one (K.mul (cN K 3) y)) by unfold cN; lib_ring,
    show K.add (cN K 16) K.one = cN K 17 by unfold cN; lib_ring] at d2
  have f60 : O.le K.zero (K.mul (cN K 16) (K.add K.one (K.mul (cN K 3) y))) := by
    have := O.add_le_add _ _ _ _ h1 (O.mul_nonneg _ _ (nn 3) hy)
    rw [show K.add K.zero K.zero = K.zero by lib_ring] at this; exact O.mul_nonneg _ _ (nn 16) this
  have e1 := HeatUpperLR.mul_le_l K O _ _ _ f60 c3
  have e2 := O.mul_le_mul_right _ _ _ d2 Rn
  have e3 := O.le_trans _ _ _ e1 e2
  -- 17(26N + 58) ≤ 512 (N + 2)
  rw [show K.mul (cN K 17) (K.add (K.mul (cN K 26) N) (cN K 58))
    = K.add (K.mul (K.mul (cN K 17) (cN K 26)) N) (K.mul (cN K 17) (cN K 58)) by lib_ring,
    HeatStepQ58.cm K 17 26, HeatStepQ58.cm K 17 58] at e3
  have f1 := O.add_le_add _ _ _ _ (O.mul_le_mul_right _ _ N (SU2CharExp.cN_mono K O h1 (17 * 26) 512 (by decide)) hN)
    (SU2CharExp.cN_mono K O h1 (17 * 58) (512 * 2) (by decide))
  have g := O.le_trans _ _ _ e3 f1
  rw [show K.mul (K.mul (cN K 16) (K.add K.one (K.mul (cN K 3) y))) (K.mul (K.mul (cN K 2) x) (K.add (K.mul (cN K 16) (K.add N (cN K 3)))
      (K.mul (K.add N K.one) (K.mul (cN K 16) (K.add (K.mul (cN K 2) x2) (K.mul (K.mul f (K.mul (cN K 2) y)) (cN K 2)))))))
    = K.mul (K.mul (K.add K.one (K.mul (cN K 3) y)) (K.mul x (K.add (K.add N (cN K 3))
      (K.add (K.mul (K.add N K.one) (K.mul (cN K 2) x2)) (K.mul (K.add N K.one) (K.mul (K.mul f (K.mul (cN K 2) y)) (cN K 2)))))))
      (K.mul (K.mul (cN K 16) (cN K 2)) (cN K 16)) by lib_ring,
    HeatStepQ58.cm K 16 2, HeatStepQ58.cm K (16 * 2) 16,
    show K.add (K.mul (cN K 512) N) (cN K (512 * 2)) = K.mul (K.add N (cN K 2)) (cN K 512) by
      rw [← HeatStepQ58.cm K 512 2]; lib_ring] at g
  exact O.pos_cancel _ _ _ (nn _) (GridQ.cN_pos K O h1 h10 511) g

/-- **G56 for 0 ≤ Q ≤ 1/2**: (n+1) C_{n+1}(L) ≤ (n+2) Q^{2n+3} C_n(L) for every n and every truncation L -/
theorem upper_lr2 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (hQ0 : O.le K.zero Q)
    (h2Q : O.le (K.mul (cN K 2) Q) K.one) (n L : Nat) :
    O.le (K.mul (cN K (n + 1)) (C K (hH K Q) L (n + 1)))
      (K.mul (cN K (n + 2)) (K.mul (pwR K Q (2 * n + 3)) (C K (hH K Q) L n))) := by
  have hHn := hH_nn K O h1 Q hQ0
  have nn := fun k => SU2CharExp.cN_nn K O h1 k
  have hQ1 : O.le Q K.one := by
    have a := O.mul_le_mul_right _ _ Q (SU2CharExp.cN_mono K O h1 1 2 (by decide)) hQ0
    rw [show K.mul (cN K 1) Q = Q by unfold cN; lib_ring] at a
    exact O.le_trans _ _ _ a h2Q
  -- 4Q² ≤ 1, 16Q⁴ ≤ 1, 16Q⁶ ≤ Q², 64Q⁶ ≤ 1
  have s2 := SecondRingAlg.sq_mono K O _ _ (O.mul_nonneg _ _ (nn 2) hQ0) h2Q
  rw [show K.mul (K.mul (cN K 2) Q) (K.mul (cN K 2) Q) = K.mul (cN K 4) (pwR K Q 2) by
    show _ = K.mul (cN K 4) (K.mul (K.mul K.one Q) Q); unfold cN; lib_ring, K.one_mul] at s2
  have x20 := AreaLower.pw_nn K O Q hQ0 h1 2
  have s4 := SecondRingAlg.sq_mono K O _ _ (O.mul_nonneg _ _ (nn 4) x20) s2
  rw [show K.mul (K.mul (cN K 4) (pwR K Q 2)) (K.mul (cN K 4) (pwR K Q 2)) = K.mul (cN K 16) (pwR K Q 4) by
    rw [show (4 : Nat) = 2 + 2 from rfl, GKS.pwR_add K Q 2 2]; unfold cN; lib_ring, K.one_mul] at s4
  have y16 := HeatUpperLR.mul_le_l K O (pwR K Q 2) _ _ x20 s4
  rw [show K.mul (pwR K Q 2) (K.mul (cN K 16) (pwR K Q 4)) = K.mul (cN K 16) (pwR K Q 6) by
    rw [show (6 : Nat) = 4 + 2 from rfl, GKS.pwR_add K Q 4 2]; lib_ring, show K.mul (pwR K Q 2) K.one = pwR K Q 2 by lib_ring] at y16
  have y64 := O.le_trans _ _ _ (HeatUpperLR.mul_le_l K O (cN K 4) _ _ (nn 4) y16) s2
  rw [show K.mul (cN K 4) (K.mul (cN K 16) (pwR K Q 6)) = K.mul (cN K 64) (pwR K Q 6) by unfold cN; lib_ring] at y64
  have q6n := AreaLower.pw_nn K O Q hQ0 h1 6
  have h16 : O.le (K.mul (cN K 16) (pwR K Q 6)) K.one :=
    O.le_trans _ _ _ (O.mul_le_mul_right _ _ _ (SU2CharExp.cN_mono K O h1 16 64 (by decide)) q6n) y64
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
  -- C_{n+1} ≤ f6 U, U ≤ M + T
  have u1 := HeatAssemble.C_upper2 K O h1 Q hQ0 hQ1 h6 L (n + 1)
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
  have m := main2 K O Q h1 h10 hQ0 hQ1 n L
  have sc := HeatUpper.S_le_C K O h1 (hH K Q) hHn L n
  have tb := HeatUpperLR.tail_bd K O Q h1 hQ0 hQ1 h2 h6 (n + 1) L
  have rb := HeatUpperLR.R0_bd K O Q h1 hQ0 hQ1 h2 n L
  have Xn := SecondRingA1.C_nn K O h1 (hH K Q) hHn L n
  generalize sumN K (fun j => sumN K (fun k => K.mul (cN K (SU2Haar.dl k (dist j (n + 1)))) (K.mul (hH K Q j) (hH K Q k))) L) L = U at u1 u2
  generalize sumN K (fun j => sumN K (fun k => HeatAssemble.g K Q (n + 1) j k) L) L = M at u2 m
  generalize HeatAssemble.TT K Q (n + 1) L = T at u2 tb
  generalize HeatAssemble.R0 K Q (n + 1) L = r at tb rb
  generalize HeatUpper.S K (hH K Q) L n = S at m sc
  generalize C K (hH K Q) L (n + 1) = C1 at u1 ⊢
  generalize C K (hH K Q) L n = X at sc rb Xn ⊢
  have P0 := AreaLower.pw_nn K O Q hQ0 h1 (2 * n + 4)
  have c1n := nn (n + 1)
  -- (n+1) M ≤ P((n+3) X + (n+1)2Q² X)
  have m2 := O.le_trans _ _ _ m (HeatUpperLR.mul_le_l K O _ _ _ P0 (O.add_le_add _ _ _ _
    (HeatUpperLR.mul_le_l K O _ _ _ (nn _) sc)
    (HeatUpperLR.mul_le_l K O _ _ _ (O.mul_nonneg _ _ (nn _) (O.mul_nonneg _ _ (nn 2) x20)) sc)))
  -- (n+1) T ≤ (n+1) f10 H₁ (2 P X)
  have t2 := HeatUpperLR.mul_le_l K O (cN K (n + 1)) _ _ c1n
    (O.le_trans _ _ _ tb (HeatUpperLR.mul_le_l K O _ _ _ (O.mul_nonneg _ _ f10n (hHn 1)) rb))
  have v := HeatUpperLR.mul_le_l K O (cN K (n + 1)) _ _ c1n u2
  rw [show K.mul (cN K (n + 1)) (K.add M T) = K.add (K.mul (cN K (n + 1)) M) (K.mul (cN K (n + 1)) T) by lib_ring] at v
  have v2 := O.le_trans _ _ _ v (O.add_le_add _ _ _ _ m2 t2)
  have w0 := HeatUpperLR.mul_le_l K O (cN K (n + 1)) _ _ c1n u1
  rw [show K.mul (cN K (n + 1)) (K.mul (K.add K.one (K.mul (cN K 3) (pwR K Q 6))) U)
    = K.mul (K.add K.one (K.mul (cN K 3) (pwR K Q 6))) (K.mul (cN K (n + 1)) U) by lib_ring] at w0
  have w := O.le_trans _ _ _ w0 (HeatUpperLR.mul_le_l K O _ _ _ f6n v2)
  -- numerics
  have nm := numG K O h1 h10 (cN K n) Q (pwR K Q 2) (pwR K Q 6) (K.add K.one (K.mul (cN K 3) (pwR K Q 10)))
    (nn n) hQ0 q6n f10le h2Q s2 y16 y64
  have QX := O.mul_nonneg _ _ (AreaLower.pw_nn K O Q hQ0 h1 (2 * n + 3)) Xn
  have fin := O.mul_le_mul_right _ _ (K.mul (pwR K Q (2 * n + 3)) X) nm QX
  have H1e : hH K Q 1 = K.mul (cN K 2) (pwR K Q 6) := rfl
  have c1e : cN K 1 = K.one := by unfold cN; lib_ring
  rw [H1e, show 2 * n + 4 = 2 * n + 3 + 1 from rfl, GKS.pwR_add K Q (2 * n + 3) 1,
    show pwR K Q 1 = Q by show K.mul K.one Q = Q; lib_ring, cN_add K n 3, cN_add K n 1, c1e] at w
  rw [cN_add K n 2, cN_add K n 1, c1e]
  exact O.le_trans _ _ _ w (O.le_trans _ _ _ (le_eq K O _ _ (by lib_ring)) fin)

end HeatUpperLR2

#print axioms HeatUpperLR2.ratio_ex
#print axioms HeatUpperLR2.nat_ineq
#print axioms HeatUpperLR2.idx2
#print axioms HeatUpperLR2.le_eq
#print axioms HeatUpperLR2.le_add_r
#print axioms HeatUpperLR2.le_add_l
#print axioms HeatUpperLR2.pt2
#print axioms HeatUpperLR2.main2
#print axioms HeatUpperLR2.numG
#print axioms HeatUpperLR2.upper_lr2

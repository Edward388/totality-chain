/-
  ym/SecondRingA1 — T45, G45a1 (ratio bound for n ≥ 2, small Q): for the heat list and every truncation L ≥ 2,
    3 C₀ C_{m+3} ≤ C₁ C_{m+2},
  provided 0 ≤ Q ≤ 1, 128 Q⁶ ≤ 9 and 108 Q¹⁰ + 384 Q⁴ ≤ 64 (Q ≤ 0.63).
  Steps: C₁ ≥ Σ_{j ≤ L−2} H_j H_{j+1}; 6ρC₀ ≤ C₁ from H_{j+1}² ≤ (9/64) H_j H_{j+1} and 6ρH₀ ≤ θH₁;
  heat ratio H_{k+2} ≤ 2Q¹⁰ H_{k+1}; SecondRingShift.shift_bound. Lean 4 core only, no axioms.
-/
import ym.SecondRingShift

namespace SecondRingA1

open YMChain LinkIntegral SU2Char QBinom SecondRingC1 SecondRingShift

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem c1_split (H : Nat → R) (L : Nat) : C K H L 1 = K.add
    (sumN K (fun j => K.mul (H j) (sumN K (fun k => K.mul (cN K (SU2Haar.dl k (j + 1))) (H k)) L)) L)
    (sumN K (fun j => K.mul (H j) (sumN K (fun k => K.mul (cN K (SU2Haar.dl (k + 1) j)) (H k)) L)) L) := by
  unfold C
  rw [← sumN_add]
  apply SecondRing.sumN_ext_lt K _ _ L
  intro j _
  rw [← sumN_mul, ← sumN_mul, ← sumN_add]
  apply SecondRing.sumN_ext_lt K _ _ L
  intro k _
  rw [CgSplit.cg_one, cN_add]; lib_ring

/-- **C₁ from below**: Σ_{j < L+1} H_j H_{j+1} ≤ C₁(L+2) -/
theorem c1_ge (h1 : O.le K.zero K.one) (H : Nat → R) (hH : ∀ j, O.le K.zero (H j)) (L : Nat) :
    O.le (sumN K (fun j => K.mul (H j) (H (j + 1))) (L + 1)) (C K H (L + 2) 1) := by
  rw [c1_split]
  have hg : ∀ j, O.le K.zero (K.mul (H j) (sumN K (fun k => K.mul (cN K (SU2Haar.dl k (j + 1))) (H k)) (L + 2))) :=
    fun j => O.mul_nonneg _ _ (hH j) (sumN_nn K O _ (fun k => O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (hH k)) _)
  have hg' : ∀ j, O.le K.zero (K.mul (H j) (sumN K (fun k => K.mul (cN K (SU2Haar.dl (k + 1) j)) (H k)) (L + 2))) :=
    fun j => O.mul_nonneg _ _ (hH j) (sumN_nn K O _ (fun k => O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (hH k)) _)
  have e : sumN K (fun j => K.mul (H j) (H (j + 1))) (L + 1)
      = sumN K (fun j => K.mul (H j) (sumN K (fun k => K.mul (cN K (SU2Haar.dl k (j + 1))) (H k)) (L + 2))) (L + 1) := by
    apply SecondRing.sumN_ext_lt K _ _ (L + 1)
    intro j hj
    rw [dsum_eq K H (j + 1) (L + 2) (Nat.succ_lt_succ hj)]
  rw [e]
  have a := sumN_succ_ge K O _ hg (L + 1)
  have b := O.add_le_add _ _ _ _ a (sumN_nn K O _ hg' (L + 2))
  rw [show ∀ x : R, K.add x K.zero = x from fun x => by lib_ring] at b
  exact b

/-- **6ρ C₀ ≤ C₁** (abstract form) -/
theorem a1_close (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (H : Nat → R) (hH : ∀ j, O.le K.zero (H j))
    (hr : ∀ j, O.le (K.mul (cN K 64) (H (j + 1))) (K.mul (cN K 9) (H j)))
    (ρ θ : R) (hρ : O.le K.zero ρ) (hθ : O.le K.zero θ)
    (h2 : O.le (K.mul (cN K 6) (K.mul ρ (H 0))) (K.mul θ (H 1)))
    (h3 : O.le (K.add (K.mul (cN K 54) ρ) (K.mul (cN K 64) θ)) (cN K 64)) (L : Nat) :
    O.le (K.mul (cN K 6) (K.mul ρ (C K H (L + 2) 0))) (C K H (L + 2) 1) := by
  rw [c0_eq, sumN_shift]
  generalize hS : sumN K (fun j => K.mul (H j) (H (j + 1))) (L + 1) = S'
  have hS1 := c1_ge K O h1 H hH L
  rw [hS] at hS1
  -- tail: 64 Σ H_{j+1}² ≤ 9 Σ H_j H_{j+1}
  have tl : O.le (K.mul (cN K 64) (sumN K (fun j => K.mul (H (j + 1)) (H (j + 1))) (L + 1))) (K.mul (cN K 9) S') := by
    rw [← hS, ← sumN_mul, ← sumN_mul]
    apply sumN_mono K O; intro j
    have := O.mul_le_mul_right _ _ (H (j + 1)) (hr j) (hH (j + 1))
    rw [show K.mul (K.mul (cN K 64) (H (j + 1))) (H (j + 1)) = K.mul (cN K 64) (K.mul (H (j + 1)) (H (j + 1))) by lib_ring,
      show K.mul (K.mul (cN K 9) (H j)) (H (j + 1)) = K.mul (cN K 9) (K.mul (H j) (H (j + 1))) by lib_ring] at this
    exact this
  -- head: H₀ H₁ ≤ S'
  have hd : O.le (K.mul (H 0) (H 1)) S' := by
    rw [← hS, sumN_shift]
    have := O.add_le_add _ _ _ _ (O.le_refl (K.mul (H 0) (H 1)))
      (sumN_nn K O (fun j => K.mul (H (j + 1)) (H (j + 1 + 1))) (fun j => O.mul_nonneg _ _ (hH _) (hH _)) L)
    rw [show K.add (K.mul (H 0) (H 1)) K.zero = K.mul (H 0) (H 1) by lib_ring] at this
    exact this
  have hS0 : O.le K.zero S' := O.le_trans _ _ _ (O.mul_nonneg _ _ (hH 0) (hH 1)) hd
  -- 64·6ρ H₀² ≤ 64 θ H₀H₁ ≤ 64 θ S'
  have hh := O.mul_le_mul_right _ _ (K.mul (cN K 64) (H 0)) h2 (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 64) (hH 0))
  have hh2 := O.mul_le_mul_right _ _ (K.mul (cN K 64) θ) hd (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 64) hθ)
  -- 64·6ρ Σ H_{j+1}² ≤ 54 ρ S'
  have tt := O.mul_le_mul_right _ _ (K.mul (cN K 6) ρ) tl (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 6) hρ)
  have hsum := O.add_le_add _ _ _ _ (O.le_trans _ _ _ hh (by
    rw [show K.mul (K.mul θ (H 1)) (K.mul (cN K 64) (H 0)) = K.mul (K.mul (H 0) (H 1)) (K.mul (cN K 64) θ) by lib_ring]
    exact hh2)) tt
  have hfin := O.mul_le_mul_right _ _ S' h3 hS0
  have tot := O.le_trans _ _ _ hsum (by
    rw [show K.add (K.mul S' (K.mul (cN K 64) θ)) (K.mul (K.mul (cN K 9) S') (K.mul (cN K 6) ρ))
        = K.mul (K.add (K.mul (cN K 54) ρ) (K.mul (cN K 64) θ)) S' by unfold cN; lib_ring]
    exact hfin)
  have e64 : K.add (K.mul (K.mul (cN K 6) (K.mul ρ (H 0))) (K.mul (cN K 64) (H 0)))
      (K.mul (K.mul (cN K 64) (sumN K (fun j => K.mul (H (j + 1)) (H (j + 1))) (L + 1))) (K.mul (cN K 6) ρ))
      = K.mul (K.mul (cN K 6) (K.mul ρ (K.add (K.mul (H 0) (H 0)) (sumN K (fun j => K.mul (H (j + 1)) (H (j + 1))) (L + 1)))))
        (cN K 64) := by lib_ring
  rw [e64] at tot
  have c64 : O.le (K.mul (cN K 6) (K.mul ρ (K.add (K.mul (H 0) (H 0)) (sumN K (fun j => K.mul (H (j + 1)) (H (j + 1))) (L + 1))))) S' :=
    O.pos_cancel _ _ _ (SU2CharExp.cN_nn K O h1 64) (GridQ.cN_pos K O h1 h10 63) (by rw [K.mul_comm S']; exact tot)
  exact O.le_trans _ _ _ c64 hS1

/-- heat ratio: H_{k+2} ≤ 2Q¹⁰ H_{k+1} -/
theorem hH_ratio10 (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (k : Nat) :
    O.le (hH K Q (k + 2)) (K.mul (K.mul (cN K 2) (pwR K Q 10)) (hH K Q (k + 1))) := by
  unfold hH
  have eE : (k + 2) * (k + 2 + 2) + (k + 2) * (k + 2 + 2) = ((k + 1) * (k + 1 + 2) + (k + 1) * (k + 1 + 2)) + (10 + 4 * k) := by lib_nat
  rw [eE, GKS.pwR_add]
  generalize hP : pwR K Q ((k + 1) * (k + 1 + 2) + (k + 1) * (k + 1 + 2)) = P
  have hP0 : O.le K.zero P := hP ▸ AreaLower.pw_nn K O Q hQ0 h1 _
  have hr := SmallQ.pw_anti K O h1 Q hQ0 hQ1 10 (4 * k)
  have m := SU2CharExp.cN_mono K O h1 (k + 2 + 1) (2 * (k + 1 + 1)) (by
    show k + 3 ≤ 2 * (k + 2)
    rw [show 2 * (k + 2) = (k + 3) + (k + 1) by lib_nat]; exact Nat.le_add_right _ _)
  rw [SU2CharExp.cN_mul] at m
  have s1 := O.mul_le_mul_right _ _ (K.mul (cN K (k + 2 + 1)) P) hr
    (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) hP0)
  have s2 := O.mul_le_mul_right _ _ (K.mul P (pwR K Q 10)) m
    (O.mul_nonneg _ _ hP0 (AreaLower.pw_nn K O Q hQ0 h1 10))
  rw [show K.mul (pwR K Q 10) (K.mul (cN K (k + 2 + 1)) P) = K.mul (cN K (k + 2 + 1)) (K.mul P (pwR K Q 10)) by lib_ring] at s1
  rw [show K.mul (cN K (k + 2 + 1)) (K.mul P (pwR K Q (10 + 4 * k))) = K.mul (pwR K Q (10 + 4 * k)) (K.mul (cN K (k + 2 + 1)) P) by lib_ring]
  rw [show K.mul (K.mul (cN K 2) (cN K (k + 1 + 1))) (K.mul P (pwR K Q 10))
      = K.mul (K.mul (cN K 2) (pwR K Q 10)) (K.mul (cN K (k + 1 + 1)) P) by lib_ring] at s2
  exact O.le_trans _ _ _ s1 s2

theorem C_nn (h1 : O.le K.zero K.one) (H : Nat → R) (hH : ∀ j, O.le K.zero (H j)) (L n : Nat) : O.le K.zero (C K H L n) :=
  sumN_nn K O _ (fun j => sumN_nn K O _ (fun k => T_nn K O h1 H hH n j k) L) L

/-- **G45a1 for the heat list**: 3 C₀ C_{m+3} ≤ C₁ C_{m+2} for every truncation L + 2 -/
theorem heat_a1 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h128 : O.le (K.mul (cN K 128) (pwR K Q 6)) (cN K 9))
    (hq : O.le (K.add (K.mul (cN K 108) (pwR K Q 10)) (K.mul (cN K 384) (pwR K Q 4))) (cN K 64)) (L m : Nat) :
    O.le (K.mul (cN K 3) (K.mul (C K (hH K Q) (L + 2) 0) (C K (hH K Q) (L + 2) (m + 3))))
      (K.mul (C K (hH K Q) (L + 2) 1) (C K (hH K Q) (L + 2) (m + 2))) := by
  have hHn := hH_nn K O h1 Q hQ0
  have p4 := AreaLower.pw_nn K O Q hQ0 h1 4
  have p10 := AreaLower.pw_nn K O Q hQ0 h1 10
  have hρ : O.le K.zero (K.mul (cN K 2) (pwR K Q 10)) := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 2) p10
  have hθ : O.le K.zero (K.mul (cN K 6) (pwR K Q 4)) := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 6) p4
  have h2 : O.le (K.mul (cN K 6) (K.mul (K.mul (cN K 2) (pwR K Q 10)) (hH K Q 0)))
      (K.mul (K.mul (cN K 6) (pwR K Q 4)) (hH K Q 1)) := by
    have e : K.mul (cN K 6) (K.mul (K.mul (cN K 2) (pwR K Q 10)) (hH K Q 0))
        = K.mul (K.mul (cN K 6) (pwR K Q 4)) (hH K Q 1) := by
      unfold hH
      rw [show (0 * (0 + 2) + 0 * (0 + 2) : Nat) = 0 from rfl, show (1 * (1 + 2) + 1 * (1 + 2) : Nat) = 6 from rfl,
        show (10 : Nat) = 4 + 6 from rfl, GKS.pwR_add, show pwR K Q 0 = K.one from rfl]
      unfold cN; lib_ring
    rw [e]; exact O.le_refl _
  have h3 : O.le (K.add (K.mul (cN K 54) (K.mul (cN K 2) (pwR K Q 10))) (K.mul (cN K 64) (K.mul (cN K 6) (pwR K Q 4)))) (cN K 64) := by
    rw [show K.add (K.mul (cN K 54) (K.mul (cN K 2) (pwR K Q 10))) (K.mul (cN K 64) (K.mul (cN K 6) (pwR K Q 4)))
      = K.add (K.mul (cN K 108) (pwR K Q 10)) (K.mul (cN K 384) (pwR K Q 4)) by unfold cN; lib_ring]
    exact hq
  have hc := a1_close K O h1 h10 (hH K Q) hHn (hH_ratio K O h1 h10 Q hQ0 hQ1 h128) _ _ hρ hθ h2 h3 L
  have hs := shift_bound K O h1 (hH K Q) hHn _ hρ (hH_ratio10 K O h1 Q hQ0 hQ1) m (L + 2)
  have c0n := C_nn K O h1 (hH K Q) hHn (L + 2) 0
  have cmn := C_nn K O h1 (hH K Q) hHn (L + 2) (m + 2)
  -- 3 C₀ C_{m+3} ≤ 3 C₀ (2ρ) C_{m+2}
  have s1 := O.mul_le_mul_right _ _ (K.mul (cN K 3) (C K (hH K Q) (L + 2) 0)) hs
    (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 3) c0n)
  have s2 := O.mul_le_mul_right _ _ (C K (hH K Q) (L + 2) (m + 2)) hc cmn
  rw [show K.mul (C K (hH K Q) (L + 2) (m + 3)) (K.mul (cN K 3) (C K (hH K Q) (L + 2) 0))
      = K.mul (cN K 3) (K.mul (C K (hH K Q) (L + 2) 0) (C K (hH K Q) (L + 2) (m + 3))) by lib_ring,
    show K.mul (K.mul (K.add (K.mul (cN K 2) (pwR K Q 10)) (K.mul (cN K 2) (pwR K Q 10))) (C K (hH K Q) (L + 2) (m + 2)))
        (K.mul (cN K 3) (C K (hH K Q) (L + 2) 0))
      = K.mul (K.mul (cN K 6) (K.mul (K.mul (cN K 2) (pwR K Q 10)) (C K (hH K Q) (L + 2) 0))) (C K (hH K Q) (L + 2) (m + 2)) by
        unfold cN; lib_ring] at s1
  exact O.le_trans _ _ _ s1 s2

end SecondRingA1

#print axioms SecondRingA1.c1_split
#print axioms SecondRingA1.c1_ge
#print axioms SecondRingA1.a1_close
#print axioms SecondRingA1.hH_ratio10
#print axioms SecondRingA1.C_nn
#print axioms SecondRingA1.heat_a1

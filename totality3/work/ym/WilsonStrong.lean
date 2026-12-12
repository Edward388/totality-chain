/-
  ym/WilsonStrong — T45, G76c: the strong VV inequality for the truncated Wilson series at large index,
      (m+1)(m+3)·Q₀₂ + (m+3)²·y·Q₂₂ ≤ (m+2)²·Q₁₁       (Q_ab = ev(pL_{m+a}·pL_{m+b})(y)),
  for every truncation Kk ≥ 1, whenever 0 ≤ y ≤ Y, 2Y ≤ m + 4 and 4Y ≤ m + 2.
  Proof: (m+2)²[Q₁₁]_T ≥ (m+1)(m+3)[Q₀₂]_T for every T (coefficientwise Turán, every truncation), the T = 0
  terms differ by exactly δ = (m+2)/((m+2)!)² (WilsonTailV.head0); and ev(pL_{m+2})(y) ≤ 2/(m+3)! because the
  majorant terms Y^j/(j!(m+3+j)!) halve, so (m+3)²·y·Q₂₂ ≤ 4Y/((m+2)!)² ≤ δ. Lean 4 core only, no axioms.
-/
import ym.WilsonTailN
import ym.DecVV
import ym.OneFactor

namespace WilsonStrong

open YMChain LinkIntegral SU2Char QBinom HeatPair SU2CharExp

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- halving sequences: Σ_{j<n} w_j + 2w_n ≤ 2w_0 -/
theorem geo_half (w : Nat → R) (h : ∀ j, O.le (K.add (w (j + 1)) (w (j + 1))) (w j)) :
    ∀ n, O.le (K.add (sumN K w n) (K.add (w n) (w n))) (K.add (w 0) (w 0))
  | 0 => by
    show O.le (K.add K.zero _) _
    rw [K.zero_add]; exact O.le_refl _
  | n + 1 => by
    have ih := geo_half w h n
    have a := O.add_le_add _ _ _ _ (O.le_refl (K.add (sumN K w n) (w n))) (h n)
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ a (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) ih))
    · rfl
    · lib_ring

/-- the majorant term Y^j/(j!(m+3+j)!) -/
def w (Y m j : Nat) : R := K.mul (cN K (Y ^ j)) (F.inv (cN K (fact j * fact (m + 2 + j + 1))))

theorem w_half (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Y m j : Nat) (hY : 2 * Y ≤ m + 4) :
    O.le (K.add (w K O F Y m (j + 1)) (w K O F Y m (j + 1))) (w K O F Y m j) := by
  unfold w
  have e : K.add (K.mul (cN K (Y ^ (j + 1))) (F.inv (cN K (fact (j + 1) * fact (m + 2 + (j + 1) + 1)))))
      (K.mul (cN K (Y ^ (j + 1))) (F.inv (cN K (fact (j + 1) * fact (m + 2 + (j + 1) + 1)))))
      = K.mul (cN K (2 * Y ^ (j + 1))) (F.inv (cN K (fact (j + 1) * fact (m + 2 + (j + 1) + 1)))) := by
    rw [cN_mul K 2, show cN K 2 = K.add K.one K.one by unfold cN; lib_ring]; lib_ring
  rw [e]
  refine WilsonTailV.frac_le K O F h1 h10 _ _ _ _ (Nat.mul_le_mul (fact_pos _) (fact_pos _))
    (Nat.mul_le_mul (fact_pos _) (fact_pos _)) ?_
  rw [show m + 2 + (j + 1) + 1 = (m + 2 + j + 1) + 1 by lib_nat]
  show 2 * (Y ^ j * Y) * (fact j * fact (m + 2 + j + 1))
    ≤ Y ^ j * (fact j * (j + 1) * (fact (m + 2 + j + 1) * (m + 2 + j + 1 + 1)))
  generalize Y ^ j = Z
  generalize fact j = A
  generalize fact (m + 2 + j + 1) = B
  have hm : 2 * Y ≤ (j + 1) * (m + 2 + j + 1 + 1) :=
    Nat.le_trans hY (by lib_nat_le)
  have w1 := Nat.mul_le_mul_left (Z * A * B) hm
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans w1 (Nat.le_of_eq ?_))
  · lib_nat
  · lib_nat

/-- ev(pL_{m+2})(y) ≤ 2/(m+3)! for 0 ≤ y ≤ Y, 2Y ≤ m + 4 -/
theorem ev_le (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Y m Kk : Nat) (y : R) (hy : O.le K.zero y)
    (hyY : O.le y (cN K Y)) (hY : 2 * Y ≤ m + 4) :
    O.le (ev K (WilsonTuranF.pL K O F (m + 2) Kk) y)
      (K.add (w K O F Y m 0) (w K O F Y m 0)) := by
  rw [WilsonTuranF.ev_pL]
  have term : ∀ j, O.le (K.mul (WilsonTuranF.α K O F (m + 2) j) (pwR K y j)) (w K O F Y m j) := fun j => by
    unfold WilsonTuranF.α w
    have p := WilsonTuranF.fpos K O h1 h10 j (m + 2 + j + 1)
    have pm := SU2Strong4D.pw_mono K O h1 y (cN K Y) hy hyY j
    rw [← CertSound.cN_pow K Y] at pm
    have l := WilsonTailV.lmul K O _ _ _ (F.inv_pos _ p.1 p.2) pm
    refine O.le_trans _ _ _ l (TripleE.le_of_eq' K O _ _ ?_)
    lib_ring
  have wn : ∀ j, O.le K.zero (w K O F Y m j) := fun j => by
    unfold w
    have p := WilsonTuranF.fpos K O h1 h10 j (m + 2 + j + 1)
    exact O.mul_nonneg _ _ (cN_nn K O h1 _) (F.inv_pos _ p.1 p.2)
  have s1 := Lagrange.sum_le_lt K O _ _ Kk (fun j _ => term j)
  have s2 := geo_half K O (w K O F Y m) (fun j => w_half K O F h1 h10 Y m j hY) Kk
  refine O.le_trans _ _ _ s1 (O.le_trans _ _ _ ?_ s2)
  have := O.add_le_add _ _ _ _ (O.le_refl (sumN K (w K O F Y m) Kk)) (TopLC.add_nn K O _ _ (wn Kk) (wn Kk))
  rw [show K.add (sumN K (w K O F Y m) Kk) K.zero = sumN K (w K O F Y m) Kk by lib_ring] at this
  exact this

/-- **strong VV at large index**, every truncation Kk ≥ 1 -/
theorem strong_vv (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Y m Kk : Nat) (hK : 1 ≤ Kk) (y : R)
    (hy : O.le K.zero y) (hyY : O.le y (cN K Y)) (hY2 : 2 * Y ≤ m + 4) (hY4 : 4 * Y ≤ m + 2) :
    O.le (K.add (K.mul (cN K ((m + 1) * (m + 3)))
          (ev K (mulL K (WilsonTuranF.pL K O F m Kk) (WilsonTuranF.pL K O F (m + 2) Kk)) y))
        (K.mul (cN K ((m + 3) * (m + 3)))
          (K.mul y (ev K (mulL K (WilsonTuranF.pL K O F (m + 2) Kk) (WilsonTuranF.pL K O F (m + 2) Kk)) y))))
      (K.mul (cN K ((m + 2) * (m + 2)))
          (ev K (mulL K (WilsonTuranF.pL K O F (m + 1) Kk) (WilsonTuranF.pL K O F (m + 1) Kk)) y)) := by
  -- δ
  have pD := WilsonTuranF.fpos K O h1 h10 (m + 2) (m + 2)
  -- (a) Turán part: (m+1)(m+3)Q₀₂ + δ ≤ (m+2)²Q₁₁
  have partA : O.le (K.add (K.mul (cN K ((m + 1) * (m + 3)))
          (ev K (mulL K (WilsonTuranF.pL K O F m Kk) (WilsonTuranF.pL K O F (m + 2) Kk)) y))
        (K.mul (cN K (m + 2)) (F.inv (cN K (fact (m + 2) * fact (m + 2))))))
      (K.mul (cN K ((m + 2) * (m + 2)))
          (ev K (mulL K (WilsonTuranF.pL K O F (m + 1) Kk) (WilsonTuranF.pL K O F (m + 1) Kk)) y)) := by
    rw [WilsonTuranF.ev_co K y _ (2 * Kk) (WilsonTuranF.co_hi K O F _ _ _),
      WilsonTuranF.ev_co K y _ (2 * Kk) (WilsonTuranF.co_hi K O F _ _ _), ← sumN_mul K, ← sumN_mul K]
    have ⟨k, hk⟩ := Nat.le.dest (Nat.le_trans hK (show Kk ≤ 2 * Kk by lib_nat_le))
    rw [show 2 * Kk = k + 1 by rw [← hk]; lib_nat]
    refine WilsonTailS.head K O _ _ _ (k + 1) ?_ (fun s _ _ => ?_) k (Nat.le_refl _)
    · show O.le (K.add (K.mul (cN K ((m + 1) * (m + 3))) (K.mul (co K (mulL K (WilsonTuranF.pL K O F m Kk)
          (WilsonTuranF.pL K O F (m + 2) Kk)) 0) K.one)) _)
        (K.mul (cN K ((m + 2) * (m + 2))) (K.mul (co K (mulL K (WilsonTuranF.pL K O F (m + 1) Kk)
          (WilsonTuranF.pL K O F (m + 1) Kk)) 0) K.one))
      rw [WilsonTailV.co_zero K O F _ _ _ hK, WilsonTailV.co_zero K O F _ _ _ hK]
      refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ (WilsonTailV.head0 K O F h1 h10 m)
        (TripleE.le_of_eq' K O _ _ ?_))
      · lib_ring
      · lib_ring
    · have c := WilsonTuranF.co_cmp K O F h1 h10 m Kk s
      have cc := cN_mono K O h1 ((m + 1) * (m + 3)) ((m + 2) * (m + 2)) (by lib_nat_le)
      have py := AreaLower.pw_nn K O y hy h1 s
      have q0 := WilsonTailV.co_nn K O F h1 h10 m (m + 2) Kk s
      have a1 := O.mul_le_mul_right _ _ _ cc (O.mul_nonneg _ _ q0 py)
      have a2 := WilsonTailV.lmul K O _ _ _ (cN_nn K O h1 ((m + 2) * (m + 2))) (O.mul_le_mul_right _ _ _ c py)
      exact O.le_trans _ _ _ a1 a2
  -- (b) (m+3)²·y·Q₂₂ ≤ δ
  have partB : O.le (K.mul (cN K ((m + 3) * (m + 3)))
        (K.mul y (ev K (mulL K (WilsonTuranF.pL K O F (m + 2) Kk) (WilsonTuranF.pL K O F (m + 2) Kk)) y)))
      (K.mul (cN K (m + 2)) (F.inv (cN K (fact (m + 2) * fact (m + 2))))) := by
    rw [SU2Wilson2D.ev_mulL]
    have e := ev_le K O F h1 h10 Y m Kk y hy hyY hY2
    have en : O.le K.zero (ev K (WilsonTuranF.pL K O F (m + 2) Kk) y) := by
      rw [WilsonTuranF.ev_pL]
      refine OneFactor.sum_nn K O _ (fun j => ?_) Kk
      unfold WilsonTuranF.α
      have p := WilsonTuranF.fpos K O h1 h10 j (m + 2 + j + 1)
      exact O.mul_nonneg _ _ (F.inv_pos _ p.1 p.2) (AreaLower.pw_nn K O y hy h1 j)
    have sq := DecVV.sq_mono K O _ _ en e
    have yy := O.mul_le_mul_right _ _ _ hyY (O.mul_nonneg _ _ en en)
    have s1 := WilsonTailV.lmul K O _ _ _ (cN_nn K O h1 ((m + 3) * (m + 3)))
      (O.le_trans _ _ _ yy (WilsonTailV.lmul K O _ _ _ (cN_nn K O h1 Y) sq))
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s1 ?_)
    · lib_ring
    · unfold w
      have p0 := WilsonTuranF.fpos K O h1 h10 0 (m + 2 + 0 + 1)
      have f := WilsonTailV.frac_le K O F h1 h10 ((m + 3) * (m + 3) * (Y * (4 * (Y ^ 0 * Y ^ 0))))
        (fact 0 * fact (m + 2 + 0 + 1) * (fact 0 * fact (m + 2 + 0 + 1))) (m + 2) (fact (m + 2) * fact (m + 2))
        (Nat.mul_le_mul (Nat.mul_le_mul (fact_pos _) (fact_pos _)) (Nat.mul_le_mul (fact_pos _) (fact_pos _)))
        (Nat.mul_le_mul (fact_pos _) (fact_pos _)) (by
          rw [show fact (m + 2 + 0 + 1) = fact (m + 2) * (m + 3) from rfl, show fact 0 = 1 from rfl,
            show Y ^ 0 = 1 from rfl]
          generalize fact (m + 2) = G
          have := Nat.mul_le_mul_left ((m + 3) * (m + 3) * (G * G)) hY4
          refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans this (Nat.le_of_eq ?_))
          · lib_nat
          · lib_nat)
      refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) f
      have i2 := Projective.inv_mul K O F _ _ p0.2 p0.2
      rw [cN_mul K ((m + 3) * (m + 3)), cN_mul K Y, cN_mul K 4, cN_mul K (Y ^ 0), cN_mul K (fact 0 * fact (m + 2 + 0 + 1)), i2,
        show cN K 4 = K.add (K.add K.one K.one) (K.add K.one K.one) by unfold cN; lib_ring]
      lib_ring
  have := O.add_le_add _ _ _ _ (O.le_refl (K.mul (cN K ((m + 1) * (m + 3)))
    (ev K (mulL K (WilsonTuranF.pL K O F m Kk) (WilsonTuranF.pL K O F (m + 2) Kk)) y))) partB
  exact O.le_trans _ _ _ this partA

end WilsonStrong

#print axioms WilsonStrong.geo_half
#print axioms WilsonStrong.w_half
#print axioms WilsonStrong.ev_le
#print axioms WilsonStrong.strong_vv

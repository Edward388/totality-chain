/-
  ym/GeoTail — T45, G78g: the tail of a v-good list is controlled by one ratio. A v-good list is log-concave
  (VGoodLC.good_lc), its entries are nonzero below its length and zero after, so X_N ≤ σ·X_{N−1} implies
  X_{n+1} ≤ σ·X_n for every n ≥ N − 1. Against a reference with a geometric tail of ratio σ this is the LR
  comparison on all large characters at once (no middle range). Lean 4 core only, no axioms.
-/
import ym.VGoodLC
import ym.HeatLadder

namespace GeoTail

open YMChain LinkIntegral SU2Char HeatPair QBinom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- **one ratio propagates along a log-concave nonnegative sequence, nonzero below Lx and zero from Lx on** -/
theorem lc_tail (Y : Nat → R) (σ : R) (Lx : Nat) (hY : ∀ k, O.le K.zero (Y k)) (hne : ∀ k, k < Lx → Y k ≠ K.zero)
    (hz : ∀ k, Lx ≤ k → Y k = K.zero)
    (hlc : ∀ k, O.le (K.mul (Y k) (Y (k + 2))) (K.mul (Y (k + 1)) (Y (k + 1)))) (N : Nat)
    (h0 : O.le (Y (N + 1)) (K.mul σ (Y N))) : ∀ j, O.le (Y (N + j + 1)) (K.mul σ (Y (N + j)))
  | 0 => h0
  | j + 1 => by
    have ih := lc_tail Y σ Lx hY hne hz hlc N h0 j
    show O.le (Y (N + j + 2)) (K.mul σ (Y (N + j + 1)))
    cases Nat.lt_or_ge (N + j) Lx with
    | inr hge =>
      rw [hz (N + j + 2) (Nat.le_trans hge (Nat.le_add_right _ 2)), hz (N + j + 1) (Nat.le_trans hge (Nat.le_succ _))]
      exact TripleE.le_of_eq' K O _ _ (by lib_ring)
    | inl hlt =>
      refine O.pos_cancel _ _ (Y (N + j)) (hY _) (hne _ hlt) ?_
      have l := hlc (N + j)
      have a := O.mul_le_mul_right _ _ (Y (N + j + 1)) ih (hY _)
      refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ l (O.le_trans _ _ _
        (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ a (TripleE.le_of_eq' K O _ _ ?_))))
      · lib_ring
      · lib_ring
      · lib_ring

/-- **for v-good lists** -/
theorem good_tail (X : List R) (hg : L1Full.Good K O X) (σ : R) (N : Nat)
    (h0 : O.le (co K X (N + 1)) (K.mul σ (co K X N))) : ∀ j, O.le (co K X (N + j + 1)) (K.mul σ (co K X (N + j))) :=
  lc_tail K O (co K X) σ X.length hg.1 hg.2.1 (fun k h => HeatLR.co_out K X k h) (VGoodLC.good_lc K O X hg) N h0

/-- **tail LR against a geometric tail**: Y_{n+1} ≤ σY_n and B_{n+1} = σB_n (B_n ≥ 0) give the cross inequality
  Y_{n+1}B_n ≤ Y_nB_{n+1} -/
theorem cross_geo (y0 y1 b0 σ : R) (hb : O.le K.zero b0) (hy : O.le y1 (K.mul σ y0)) :
    O.le (K.mul y1 b0) (K.mul y0 (K.mul σ b0)) := by
  have a := O.mul_le_mul_right _ _ b0 hy hb
  exact O.le_trans _ _ _ a (TripleE.le_of_eq' K O _ _ (by lib_ring))

/-- **all large characters at once**: a v-good Y with one ratio Y_{N+1} ≤ σY_N against a reference B whose tail is
  geometric of ratio σ from N on -/
theorem good_tail_cross (Y B : List R) (hg : L1Full.Good K O Y) (σ : R) (N : Nat)
    (hB : ∀ j, O.le K.zero (co K B (N + j))) (hBg : ∀ j, co K B (N + j + 1) = K.mul σ (co K B (N + j)))
    (h0 : O.le (co K Y (N + 1)) (K.mul σ (co K Y N))) (j : Nat) :
    O.le (K.mul (co K Y (N + j + 1)) (co K B (N + j))) (K.mul (co K Y (N + j)) (co K B (N + j + 1))) := by
  rw [hBg j]
  exact cross_geo K O _ _ _ σ (hB j) (good_tail K O Y hg σ N h0 j)

/-- the geometric-tail reference as a function: h n for n ≤ N0, then ratio σ -/
def geoF (h : Nat → R) (N0 : Nat) (σ : R) : Nat → R
  | 0 => h 0
  | n + 1 => if n + 1 ≤ N0 then h (n + 1) else K.mul σ (geoF h N0 σ n)

theorem geoF_step (h : Nat → R) (N0 : Nat) (σ : R) (n : Nat) (hn : N0 ≤ n) :
    geoF K h N0 σ (n + 1) = K.mul σ (geoF K h N0 σ n) := by
  show (if n + 1 ≤ N0 then h (n + 1) else K.mul σ (geoF K h N0 σ n)) = _
  have hn' : ¬ n + 1 ≤ N0 := fun e => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_of_succ_le e) hn)
  rw [if_neg hn']

/-- **the geometric tail is v-good with equality** (VV at every m ≥ N0) -/
theorem geoF_vv (h : Nat → R) (N0 : Nat) (σ : R) (m : Nat) (hm : N0 ≤ m) :
    HalfRatio.VV K O (geoF K h N0 σ) m := by
  have e1 := geoF_step K h N0 σ m hm
  have e2 := geoF_step K h N0 σ (m + 1) (Nat.le_trans hm (Nat.le_succ m))
  have e3 := geoF_step K h N0 σ (m + 1 + 1) (Nat.le_trans hm (Nat.le_add_right m 2))
  show O.le (K.mul (K.add (geoF K h N0 σ m) (geoF K h N0 σ (m + 1 + 1))) (geoF K h N0 σ (m + 1 + 1)))
    (K.mul (K.add (geoF K h N0 σ (m + 1)) (geoF K h N0 σ (m + 1 + 1 + 1))) (geoF K h N0 σ (m + 1)))
  rw [e3, e2, e1]
  exact TripleE.le_of_eq' K O _ _ (by lib_ring)

/-- **a_n nonincreasing on the geometric tail** when σ ≤ 1 and the value is ≥ 0 -/
theorem geoF_anon (h1 : O.le K.zero K.one) (h : Nat → R) (N0 : Nat) (σ : R) (hσ : O.le σ K.one) (k : Nat) (hk : N0 ≤ k)
    (hv : O.le K.zero (geoF K h N0 σ k)) :
    O.le (K.mul (geoF K h N0 σ (k + 1)) (cN K (k + 1))) (K.mul (geoF K h N0 σ k) (cN K (k + 2))) := by
  rw [geoF_step K h N0 σ k hk]
  have c1 := SU2CharExp.cN_nn K O h1 (k + 1)
  have a := O.mul_le_mul_right _ _ (K.mul (geoF K h N0 σ k) (cN K (k + 1))) hσ (O.mul_nonneg _ _ hv c1)
  have b := O.mul_le_mul_right _ _ (geoF K h N0 σ k) (SU2CharExp.cN_mono K O h1 (k + 1) (k + 2) (Nat.le_succ _)) hv
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ a (O.le_trans _ _ _
    (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ b (TripleE.le_of_eq' K O _ _ ?_))))
  · lib_ring
  · lib_ring
  · lib_ring

/-- **geometric sum, exact**: (1 − σ)·Σ_{j<T} σ^{j+1} + σ^{T+1} = σ -/
theorem geo_sum (σ : R) : ∀ T, K.add (K.mul (K.add K.one (K.neg σ)) (sumN K (fun j => pwR K σ (j + 1)) T))
    (pwR K σ (T + 1)) = σ
  | 0 => by show K.add (K.mul (K.add K.one (K.neg σ)) K.zero) (K.mul K.one σ) = σ; lib_ring
  | T + 1 => by
    have ih := geo_sum σ T
    show K.add (K.mul (K.add K.one (K.neg σ)) (K.add (sumN K (fun j => pwR K σ (j + 1)) T) (pwR K σ (T + 1))))
      (K.mul (pwR K σ (T + 1)) σ) = σ
    have e : K.add (K.mul (K.add K.one (K.neg σ)) (K.add (sumN K (fun j => pwR K σ (j + 1)) T) (pwR K σ (T + 1))))
        (K.mul (pwR K σ (T + 1)) σ)
        = K.add (K.mul (K.add K.one (K.neg σ)) (sumN K (fun j => pwR K σ (j + 1)) T)) (pwR K σ (T + 1)) := by lib_ring
    rw [e]; exact ih

/-- **tail mass bound, uniform in T**: 0 ≤ σ ≤ 1 ⇒ (1 − σ)·Σ_{j<T} σ^{j+1} ≤ σ -/
theorem geo_sum_le (h1 : O.le K.zero K.one) (σ : R) (hσ : O.le K.zero σ) (T : Nat) :
    O.le (K.mul (K.add K.one (K.neg σ)) (sumN K (fun j => pwR K σ (j + 1)) T)) σ := by
  have p := AreaLower.pw_nn K O σ hσ h1 (T + 1)
  have a := O.add_le_add _ _ _ _ (O.le_refl (K.mul (K.add K.one (K.neg σ)) (sumN K (fun j => pwR K σ (j + 1)) T))) p
  rw [geo_sum K σ T] at a
  exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) a

/-- the cast list's coefficients are the casts of the natural-number coefficients -/
theorem co_mapN : ∀ (H : List Nat) (n : Nat), co K (H.map (cN K)) n = cN K (HeatLadder.coN H n)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, n + 1 => co_mapN l n

/-- natural-number VV check on m < Mx -/
def vvOK (H : List Nat) : Nat → Bool
  | 0 => true
  | m + 1 => vvOK H m && Nat.ble ((HeatLadder.coN H m + HeatLadder.coN H (m + 2)) * HeatLadder.coN H (m + 2))
      ((HeatLadder.coN H (m + 1) + HeatLadder.coN H (m + 3)) * HeatLadder.coN H (m + 1))

/-- **soundness**: vvOK H Mx = true gives VV of the cast list at every m < Mx -/
theorem vvOK_sound (h1 : O.le K.zero K.one) (H : List Nat) : ∀ Mx, vvOK H Mx = true → ∀ m, m < Mx →
    HalfRatio.VV K O (co K (H.map (cN K))) m
  | 0, _, m, hm => absurd hm (Nat.not_lt_zero m)
  | Mx + 1, h, m, hm => by
    have h' : vvOK H Mx = true ∧ Nat.ble ((HeatLadder.coN H Mx + HeatLadder.coN H (Mx + 2)) * HeatLadder.coN H (Mx + 2))
        ((HeatLadder.coN H (Mx + 1) + HeatLadder.coN H (Mx + 3)) * HeatLadder.coN H (Mx + 1)) = true := by
      change (vvOK H Mx && _) = true at h
      cases hr : vvOK H Mx with
      | false => rw [hr] at h; exact absurd h (by intro e; cases e)
      | true => rw [hr] at h; exact ⟨rfl, h⟩
    cases Nat.lt_or_ge m Mx with
    | inl hl => exact vvOK_sound h1 H Mx h'.1 m hl
    | inr hg =>
      have e : m = Mx := Nat.le_antisymm (Nat.le_of_lt_succ hm) hg
      rw [e]
      unfold HalfRatio.VV
      rw [co_mapN K H Mx, co_mapN K H (Mx + 1), co_mapN K H (Mx + 2), co_mapN K H (Mx + 3),
        ← SU2Char.cN_add K, ← SU2Char.cN_add K, ← SU2CharExp.cN_mul K, ← SU2CharExp.cN_mul K]
      exact SU2CharExp.cN_mono K O h1 _ _ (Nat.le_of_ble_eq_true h'.2)

/-- **the last ratio of a v-good list**: with the end condition (a + s)s ≤ b² (the VV at the last index, the next
  entry being 0), b ≤ σa and σ(1 − r²) = r, the last ratio is at most r: s ≤ r·b -/
theorem end_ratio (a b s σ r : R) (hb0 : O.le K.zero b) (hs : O.le K.zero s) (hr : O.le K.zero r)
    (hσ0 : O.le K.zero σ) (hc0 : O.le K.zero (K.mul σ (K.add (K.add s (K.mul r b)) a)))
    (hc : K.mul σ (K.add (K.add s (K.mul r b)) a) ≠ K.zero)
    (hvv : O.le (K.mul (K.add a s) s) (K.mul b b)) (hba : O.le b (K.mul σ a))
    (eσ : K.mul σ (K.add K.one (K.neg (K.mul r r))) = r) : O.le s (K.mul r b) := by
  refine O.pos_cancel _ _ _ hc0 hc ?_
  have v := O.mul_le_mul_right _ _ σ hvv hσ0
  have w := O.mul_le_mul_right _ _ (K.mul r b) hba (O.mul_nonneg _ _ hr hb0)
  -- s·c = σ(a+s)s + σrbs ≤ σb² + σrbs = σr²b² + r·b·b + σrbs ≤ σr²b² + σa·rb + σrbs = rb·c
  have e1 : K.add (K.mul (K.mul b b) σ) (K.mul σ (K.mul (K.mul r b) s))
      = K.add (K.mul σ (K.mul (K.mul r r) (K.mul b b))) (K.add (K.mul b (K.mul (K.mul σ (K.add K.one (K.neg (K.mul r r)))) b))
          (K.mul σ (K.mul (K.mul r b) s))) := by lib_ring
  rw [eσ] at e1
  have s1 := O.add_le_add _ _ _ _ v (O.le_refl (K.mul σ (K.mul (K.mul r b) s)))
  have s2 := O.add_le_add _ _ _ _ (O.le_refl (K.mul σ (K.mul (K.mul r r) (K.mul b b))))
    (O.add_le_add _ _ _ _ w (O.le_refl (K.mul σ (K.mul (K.mul r b) s))))
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s1 (O.le_trans _ _ _
    (TripleE.le_of_eq' K O _ _ e1) (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s2
      (TripleE.le_of_eq' K O _ _ ?_)))))
  · lib_ring
  · lib_ring
  · lib_ring

end GeoTail

#print axioms GeoTail.lc_tail
#print axioms GeoTail.good_tail
#print axioms GeoTail.cross_geo
#print axioms GeoTail.good_tail_cross
#print axioms GeoTail.geoF_step
#print axioms GeoTail.geoF_vv
#print axioms GeoTail.geoF_anon
#print axioms GeoTail.geo_sum
#print axioms GeoTail.geo_sum_le
#print axioms GeoTail.co_mapN
#print axioms GeoTail.vvOK_sound
#print axioms GeoTail.end_ratio

/-
  ym/DecVV — T45, G44 (decimation keeps v-monotonicity): squaring step. With x ≤ y, P ≤ x, r ≤ P (P = 1/y, r = 1/z
  in the t-variables t_n = a_n/a_{n+1}), and coefficients with α′ − α − β + β′ = 0,
    α′y − αx − βP + β′r ≥ 0   ⇒   α′y² − αx² − βP² + β′r² ≥ 0,
  because Goal = (P + x)·H1 + α′(y − P)(y − x) + β′(P − r)(x − r) (a Descartes-type quadratic multiplier).
  Lean 4 core only, no axioms.
-/
import ym.L1Full

namespace DecVV

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem sq_step (x y P r a b a' b' : R) (hxy : O.le x y) (hPx : O.le P x) (hrP : O.le r P) (hP0 : O.le K.zero P)
    (hr0 : O.le K.zero r) (ha' : O.le K.zero a') (hb' : O.le K.zero b')
    (h0 : K.add (K.add a' (K.neg a)) (K.add (K.neg b) b') = K.zero)
    (h1 : O.le K.zero (K.add (K.add (K.mul a' y) (K.neg (K.mul a x))) (K.add (K.neg (K.mul b P)) (K.mul b' r)))) :
    O.le K.zero (K.add (K.add (K.mul a' (K.mul y y)) (K.neg (K.mul a (K.mul x x)))) (K.add (K.neg (K.mul b (K.mul P P))) (K.mul b' (K.mul r r)))) := by
  have hyP : O.le K.zero (K.add y (K.neg P)) := HeatV.sub_nn K O _ _ (O.le_trans _ _ _ hPx hxy)
  have hyx : O.le K.zero (K.add y (K.neg x)) := HeatV.sub_nn K O _ _ hxy
  have hPr : O.le K.zero (K.add P (K.neg r)) := HeatV.sub_nn K O _ _ hrP
  have hxr : O.le K.zero (K.add x (K.neg r)) := HeatV.sub_nn K O _ _ (O.le_trans _ _ _ hrP hPx)
  have hx0 : O.le K.zero x := O.le_trans _ _ _ hP0 hPx
  have t1 := O.mul_nonneg _ _ (O.add_le_add _ _ _ _ hP0 hx0 |> fun h => by rw [show K.add K.zero K.zero = K.zero by lib_ring] at h; exact h) h1
  have t2 := O.mul_nonneg _ _ ha' (O.mul_nonneg _ _ hyP hyx)
  have t3 := O.mul_nonneg _ _ hb' (O.mul_nonneg _ _ hPr hxr)
  have s := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ t1 t2) t3
  rw [show K.add (K.add K.zero K.zero) K.zero = K.zero by lib_ring] at s
  refine O.le_trans _ _ _ s (TripleE.le_of_eq' K O _ _ ?_)
  -- use h0 : a' = a + b − b'
  have ea : a' = K.add (K.add a b) (K.neg b') := by
    have e2 : a' = K.add (K.add (K.add a' (K.neg a)) (K.add (K.neg b) b')) (K.add (K.add a b) (K.neg b')) := by lib_ring
    rw [h0] at e2; rw [e2]; lib_ring
  rw [ea]; lib_ring

/-- **cleared squaring step** for Y_n = (n+1) a_n: with A_i = a_{m+i}, M = m + 1 (as a ring element),
  VV_m of (n+1)a_n, a nonincreasing (A2 ≤ A1) and log-concave (A0A2 ≤ A1², A1A3 ≤ A2², A1A3 ≤ A0A2) ⇒ VV_m of (n+1)a_n² -/
theorem vv_sq (M A0 A1 A2 A3 : R) (hM : O.le K.zero M) (h1 : O.le K.zero K.one)
    (h0 : O.le K.zero A0) (h2 : O.le K.zero A2) (hA21 : O.le A2 A1) (h21 : O.le K.zero A2)
    (lc1 : O.le (K.mul A0 A2) (K.mul A1 A1)) (lc2 : O.le (K.mul A1 A3) (K.mul A2 A2)) (lc3 : O.le (K.mul A1 A3) (K.mul A0 A2))
    (vv : O.le (K.mul (K.add (K.mul M A0) (K.mul (K.add M (K.add K.one K.one)) A2)) (K.mul (K.add M (K.add K.one K.one)) A2))
      (K.mul (K.add (K.mul (K.add M K.one) A1) (K.mul (K.add M (K.add K.one (K.add K.one K.one))) A3)) (K.mul (K.add M K.one) A1))) :
    O.le (K.mul (K.add (K.mul M (K.mul A0 A0)) (K.mul (K.add M (K.add K.one K.one)) (K.mul A2 A2))) (K.mul (K.add M (K.add K.one K.one)) (K.mul A2 A2)))
      (K.mul (K.add (K.mul (K.add M K.one) (K.mul A1 A1)) (K.mul (K.add M (K.add K.one (K.add K.one K.one))) (K.mul A3 A3))) (K.mul (K.add M K.one) (K.mul A1 A1))) := by
  have H := HeatV.sub_nn K O _ _ vv
  have m1 : O.le K.zero (K.add M K.one) := by have := O.add_le_add _ _ _ _ hM h1; rw [show K.add K.zero K.zero = K.zero by lib_ring] at this; exact this
  have m3 : O.le K.zero (K.add M (K.add K.one (K.add K.one K.one))) := by
    have := O.add_le_add _ _ _ _ hM (O.add_le_add _ _ _ _ h1 (O.add_le_add _ _ _ _ h1 h1))
    rw [show K.add K.zero (K.add K.zero (K.add K.zero K.zero)) = K.zero by lib_ring] at this; exact this
  have hA1 : O.le K.zero A1 := O.le_trans _ _ _ h2 hA21
  have sA : O.le K.zero (K.add (K.mul A1 A1) (K.neg (K.mul A2 A2))) :=
    HeatV.sub_nn K O _ _ (O.le_trans _ _ _ (O.mul_le_mul_right _ _ _ hA21 h2) (by rw [K.mul_comm A1 A2]; exact O.mul_le_mul_right _ _ _ hA21 hA1))
  have t1 := O.mul_nonneg _ _ (O.add_le_add _ _ _ _ (O.mul_nonneg _ _ h2 h2) (O.mul_nonneg _ _ h0 h2) |> fun h => by rw [show K.add K.zero K.zero = K.zero by lib_ring] at h; exact h) H
  have t2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ m1 m1) (O.mul_nonneg _ _ sA (HeatV.sub_nn K O _ _ lc1))
  have t3 := O.mul_nonneg _ _ (O.mul_nonneg _ _ m1 m3) (O.mul_nonneg _ _ (HeatV.sub_nn K O _ _ lc2) (HeatV.sub_nn K O _ _ lc3))
  have s := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ t1 t2) t3
  rw [show K.add (K.add K.zero K.zero) K.zero = K.zero by lib_ring] at s
  have key : O.le K.zero (K.add (K.mul (K.add (K.mul (K.add M K.one) (K.mul A1 A1)) (K.mul (K.add M (K.add K.one (K.add K.one K.one))) (K.mul A3 A3))) (K.mul (K.add M K.one) (K.mul A1 A1)))
      (K.neg (K.mul (K.add (K.mul M (K.mul A0 A0)) (K.mul (K.add M (K.add K.one K.one)) (K.mul A2 A2))) (K.mul (K.add M (K.add K.one K.one)) (K.mul A2 A2))))) := by
    refine O.le_trans _ _ _ s (TripleE.le_of_eq' K O _ _ ?_); lib_ring
  have := O.add_le_add _ _ _ _ key (O.le_refl (K.mul (K.add (K.mul M (K.mul A0 A0)) (K.mul (K.add M (K.add K.one K.one)) (K.mul A2 A2))) (K.mul (K.add M (K.add K.one K.one)) (K.mul A2 A2))))
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ this (TripleE.le_of_eq' K O _ _ ?_)) <;> lib_ring

theorem sq_mono (u v : R) (hu : O.le K.zero u) (huv : O.le u v) : O.le (K.mul u u) (K.mul v v) := by
  have hv : O.le K.zero v := O.le_trans _ _ _ hu huv
  have s1 := O.mul_le_mul_right _ _ _ huv hu
  have s2 := O.mul_le_mul_right _ _ _ huv hv
  rw [K.mul_comm v u] at s1
  exact O.le_trans _ _ _ s1 s2

/-- **base condition under squaring**: 4a₁² ≤ (a₀ + 3a₂)a₀ ⇒ 4a₁⁴ ≤ (a₀² + 3a₂²)a₀² -/
theorem base_sq (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (a0 a1 a2 : R) (h0 : O.le K.zero a0) (ha1 : O.le K.zero a1)
    (h2 : O.le K.zero a2)
    (hb : O.le (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul a1 a1))
      (K.mul (K.add a0 (K.mul (K.add K.one (K.add K.one K.one)) a2)) a0)) :
    O.le (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.mul a1 a1) (K.mul a1 a1)))
      (K.mul (K.add (K.mul a0 a0) (K.mul (K.add K.one (K.add K.one K.one)) (K.mul a2 a2))) (K.mul a0 a0)) := by
  have four : O.le K.zero (K.add (K.add K.one K.one) (K.add K.one K.one)) := by
    have := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ h1 h1) (O.add_le_add _ _ _ _ h1 h1)
    rw [show K.add (K.add K.zero K.zero) (K.add K.zero K.zero) = K.zero by lib_ring] at this; exact this
  have four_ne : K.add (K.add K.one K.one) (K.add K.one K.one) ≠ K.zero := by
    intro e
    have : O.le K.one (K.add (K.add K.one K.one) (K.add K.one K.one)) := by
      have := O.add_le_add _ _ _ _ (O.le_refl K.one) (O.add_le_add _ _ _ _ h1 (O.add_le_add _ _ _ _ h1 h1))
      refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ this (TripleE.le_of_eq' K O _ _ ?_)) <;> lib_ring
    rw [e] at this; exact h10 (O.le_antisymm _ _ this h1)
  have hl : O.le K.zero (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul a1 a1)) :=
    O.mul_nonneg _ _ four (O.mul_nonneg _ _ ha1 ha1)
  have sq := sq_mono K O _ _ hl hb
  have three : O.le K.zero (K.add (K.add K.one K.one) K.one) := by
    have := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ h1 h1) h1
    rw [show K.add (K.add K.zero K.zero) K.zero = K.zero by lib_ring] at this; exact this
  have dd : O.le K.zero (K.mul (K.add a0 (K.neg a2)) (K.add a0 (K.neg a2))) := by
    cases O.le_total a2 a0 with
    | inl h => have hn := HeatV.sub_nn K O _ _ h; exact O.mul_nonneg _ _ hn hn
    | inr h =>
      have hn := HeatV.sub_nn K O _ _ h
      have := O.mul_nonneg _ _ hn hn
      rw [show K.mul (K.add a2 (K.neg a0)) (K.add a2 (K.neg a0)) = K.mul (K.add a0 (K.neg a2)) (K.add a0 (K.neg a2)) by lib_ring] at this; exact this
  have d2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ three dd) (O.mul_nonneg _ _ h0 h0)
  have t := O.add_le_add _ _ _ _ sq d2
  apply O.pos_cancel _ _ _ four four_ne
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ t (TripleE.le_of_eq' K O _ _ ?_))
  · lib_ring
  · lib_ring

/-- vv_sq with the third log-concavity condition derived: A1A3 ≤ A2² ≤ A0A2 when A2 ≤ A0 -/
theorem vv_sq' (M A0 A1 A2 A3 : R) (hM : O.le K.zero M) (h1 : O.le K.zero K.one)
    (h0 : O.le K.zero A0) (h2 : O.le K.zero A2) (hA21 : O.le A2 A1) (hA20 : O.le A2 A0)
    (lc1 : O.le (K.mul A0 A2) (K.mul A1 A1)) (lc2 : O.le (K.mul A1 A3) (K.mul A2 A2))
    (vv : O.le (K.mul (K.add (K.mul M A0) (K.mul (K.add M (K.add K.one K.one)) A2)) (K.mul (K.add M (K.add K.one K.one)) A2))
      (K.mul (K.add (K.mul (K.add M K.one) A1) (K.mul (K.add M (K.add K.one (K.add K.one K.one))) A3)) (K.mul (K.add M K.one) A1))) :
    O.le (K.mul (K.add (K.mul M (K.mul A0 A0)) (K.mul (K.add M (K.add K.one K.one)) (K.mul A2 A2))) (K.mul (K.add M (K.add K.one K.one)) (K.mul A2 A2)))
      (K.mul (K.add (K.mul (K.add M K.one) (K.mul A1 A1)) (K.mul (K.add M (K.add K.one (K.add K.one K.one))) (K.mul A3 A3))) (K.mul (K.add M K.one) (K.mul A1 A1))) := by
  have lc3 : O.le (K.mul A1 A3) (K.mul A0 A2) :=
    O.le_trans _ _ _ lc2 (by rw [K.mul_comm A0 A2]; exact (by
      have := O.mul_le_mul_right _ _ _ hA20 h2; rw [K.mul_comm A0 A2] at this; rw [K.mul_comm A2 A0]
      exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (K.mul_comm _ _)) (O.le_trans _ _ _ this (TripleE.le_of_eq' K O _ _ (K.mul_comm _ _)))))
  exact vv_sq K O M A0 A1 A2 A3 hM h1 h0 h2 hA21 h2 lc1 lc2 lc3 vv

/-- Y_n = (n+1) a_n -/
def Yd (a : Nat → R) (n : Nat) : R := K.mul (cN K (n + 1)) (a n)

theorem cN_shift (m k : Nat) : cN K (m + 1 + k) = K.add (cN K (m + 1)) (cN K k) := cN_add K (m + 1) k

/-- **squaring keeps v-monotonicity** at every m (sequence form) -/
theorem sq_VV (h1 : O.le K.zero K.one) (a : Nat → R) (ha : ∀ n, O.le K.zero (a n))
    (hdec : ∀ n, O.le (a (n + 1)) (a n)) (hlc : ∀ n, O.le (K.mul (a n) (a (n + 2))) (K.mul (a (n + 1)) (a (n + 1))))
    (hv : ∀ m, HalfRatio.VV K O (Yd K a) m) (m : Nat) : HalfRatio.VV K O (Yd K (fun n => K.mul (a n) (a n))) m := by
  have v := hv m
  unfold HalfRatio.VV Yd at *
  have n2 : cN K 2 = K.add K.one K.one := by rw [show (2 : Nat) = 1 + 1 from rfl, cN_add K 1 1, SU2CharExp.cN_one]
  have n3 : cN K 3 = K.add K.one (K.add K.one K.one) := by rw [show (3 : Nat) = 2 + 1 from rfl, cN_add K 2 1, n2, SU2CharExp.cN_one]; lib_ring
  have c2 : cN K (m + 2 + 1) = K.add (cN K (m + 1)) (K.add K.one K.one) := by
    rw [show m + 2 + 1 = m + 1 + 2 by lib_nat, cN_shift K m 2, n2]
  have c1 : cN K (m + 1 + 1) = K.add (cN K (m + 1)) K.one := by rw [cN_add K (m + 1) 1, SU2CharExp.cN_one]
  have c3 : cN K (m + 3 + 1) = K.add (cN K (m + 1)) (K.add K.one (K.add K.one K.one)) := by
    rw [show m + 3 + 1 = m + 1 + 3 by lib_nat, cN_shift K m 3, n3]
  rw [c1, c2, c3] at v ⊢
  have hA20 : O.le (a (m + 2)) (a m) := O.le_trans _ _ _ (hdec (m + 1)) (hdec m)
  have l1 := hlc m
  have l2 := hlc (m + 1)
  rw [show m + 1 + 2 = m + 3 from rfl, show m + 1 + 1 = m + 2 from rfl] at l2
  exact vv_sq' K O (cN K (m + 1)) (a m) (a (m + 1)) (a (m + 2)) (a (m + 3)) (SU2CharExp.cN_nn K O h1 _) h1
    (ha m) (ha (m + 2)) (hdec (m + 1)) hA20 l1 l2 v

/-- the base condition Y₁² ≤ (Y₀ + Y₂)Y₀ for Y = (n+1)a survives squaring -/
theorem sq_base (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (a : Nat → R) (ha : ∀ n, O.le K.zero (a n))
    (hb : O.le (K.mul (Yd K a 1) (Yd K a 1)) (K.mul (K.add (Yd K a 0) (Yd K a 2)) (Yd K a 0))) :
    O.le (K.mul (Yd K (fun n => K.mul (a n) (a n)) 1) (Yd K (fun n => K.mul (a n) (a n)) 1))
      (K.mul (K.add (Yd K (fun n => K.mul (a n) (a n)) 0) (Yd K (fun n => K.mul (a n) (a n)) 2)) (Yd K (fun n => K.mul (a n) (a n)) 0)) := by
  have n1 : cN K 1 = K.one := SU2CharExp.cN_one K
  have n2 : cN K 2 = K.add K.one K.one := by rw [show (2 : Nat) = 1 + 1 from rfl, cN_add K 1 1, n1]
  have n3 : cN K 3 = K.add K.one (K.add K.one K.one) := by rw [show (3 : Nat) = 2 + 1 from rfl, cN_add K 2 1, n2, n1]; lib_ring
  unfold Yd at *
  rw [show (0 : Nat) + 1 = 1 from rfl, show (1 : Nat) + 1 = 2 from rfl, show (2 : Nat) + 1 = 3 from rfl, n1, n2, n3] at hb ⊢
  have hb' : O.le (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul (a 1) (a 1)))
      (K.mul (K.add (a 0) (K.mul (K.add K.one (K.add K.one K.one)) (a 2))) (a 0)) := by
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ hb (TripleE.le_of_eq' K O _ _ ?_)) <;> lib_ring
  have t := base_sq K O h1 h10 (a 0) (a 1) (a 2) (ha 0) (ha 1) (ha 2) hb'
  show O.le (K.mul (K.mul (K.add K.one K.one) (K.mul (a 1) (a 1))) (K.mul (K.add K.one K.one) (K.mul (a 1) (a 1))))
    (K.mul (K.add (K.mul K.one (K.mul (a 0) (a 0))) (K.mul (K.add K.one (K.add K.one K.one)) (K.mul (a 2) (a 2)))) (K.mul K.one (K.mul (a 0) (a 0))))
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ t (TripleE.le_of_eq' K O _ _ ?_)) <;> lib_ring

/-- **decimation keeps the flow class**: (n+1)a v-monotone + base, a ≥ 0 nonincreasing log-concave ⇒ the same for
  (n+1)a⁴ (= Y⁴/(n+1)³, the decimated weight) -/
theorem dec_good (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (a : Nat → R) (ha : ∀ n, O.le K.zero (a n))
    (hdec : ∀ n, O.le (a (n + 1)) (a n)) (hlc : ∀ n, O.le (K.mul (a n) (a (n + 2))) (K.mul (a (n + 1)) (a (n + 1))))
    (hv : ∀ m, HalfRatio.VV K O (Yd K a) m)
    (hb : O.le (K.mul (Yd K a 1) (Yd K a 1)) (K.mul (K.add (Yd K a 0) (Yd K a 2)) (Yd K a 0))) :
    let a4 := fun n => K.mul (K.mul (a n) (a n)) (K.mul (a n) (a n))
    (∀ m, HalfRatio.VV K O (Yd K a4) m) ∧
      O.le (K.mul (Yd K a4 1) (Yd K a4 1)) (K.mul (K.add (Yd K a4 0) (Yd K a4 2)) (Yd K a4 0)) := by
  let a2 := fun n => K.mul (a n) (a n)
  have ha2 : ∀ n, O.le K.zero (a2 n) := fun n => O.mul_nonneg _ _ (ha n) (ha n)
  have hdec2 : ∀ n, O.le (a2 (n + 1)) (a2 n) := fun n => sq_mono K O _ _ (ha _) (hdec n)
  have hlc2 : ∀ n, O.le (K.mul (a2 n) (a2 (n + 2))) (K.mul (a2 (n + 1)) (a2 (n + 1))) := fun n => by
    have := sq_mono K O _ _ (O.mul_nonneg _ _ (ha n) (ha (n + 2))) (hlc n)
    show O.le (K.mul (K.mul (a n) (a n)) (K.mul (a (n + 2)) (a (n + 2)))) (K.mul (K.mul (a (n + 1)) (a (n + 1))) (K.mul (a (n + 1)) (a (n + 1))))
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ this (TripleE.le_of_eq' K O _ _ ?_)) <;> lib_ring
  have hv2 : ∀ m, HalfRatio.VV K O (Yd K a2) m := sq_VV K O h1 a ha hdec hlc hv
  have hb2 := sq_base K O h1 h10 a ha hb
  exact ⟨sq_VV K O h1 a2 ha2 hdec2 hlc2 hv2, sq_base K O h1 h10 a2 ha2 hb2⟩

end DecVV

#print axioms DecVV.sq_step
#print axioms DecVV.vv_sq
#print axioms DecVV.base_sq
#print axioms DecVV.vv_sq'
#print axioms DecVV.sq_VV
#print axioms DecVV.sq_base
#print axioms DecVV.dec_good
#print axioms DecVV.sq_mono
#print axioms DecVV.cN_shift

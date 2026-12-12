/-
  ym/TailShoot — T45, G78g: comparison of ratio sequences by forward shooting. For ratios a = y_m, b = y_{m+1},
  c = y_{m+2} of a v-good list the VV condition reads b(1 + ab) ≤ a(1 + bc); a reference built by VV equality has
  b′(1 + a′b′) = a′(1 + b′c′). If the differences do not decrease at (m, m+1) — b − b′ ≥ a − a′ and b − b′ ≥ 0 — and
  the ratios decrease (b ≤ a, b′ ≤ a′), then c − c′ ≥ b − b′. Iterated from the first index where y exceeds the
  reference, this forces y > reference at the end, where both vanish. Lean 4 core only, no axioms.
-/
import ym.GeoTail
import lib.NatLe

namespace TailShoot

open YMChain LinkIntegral SU2Char HeatPair

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- **one shooting step** -/
theorem shoot_step (a a' b b' c c' : R) (ha : O.le K.zero a) (ha' : O.le K.zero a') (hb : O.le K.zero b)
    (hb' : O.le K.zero b') (hpos : K.mul (K.mul a b) (K.mul a' b') ≠ K.zero)
    (hY : O.le (K.mul b (K.add K.one (K.mul a b))) (K.mul a (K.add K.one (K.mul b c))))
    (hZ : K.mul b' (K.add K.one (K.mul a' b')) = K.mul a' (K.add K.one (K.mul b' c')))
    (hba : O.le b a) (hba' : O.le b' a')
    (hd : O.le (K.add a (K.neg a')) (K.add b (K.neg b'))) (hd0 : O.le K.zero (K.add b (K.neg b'))) :
    O.le (K.add b (K.neg b')) (K.add c (K.neg c')) := by
  have P0 : O.le K.zero (K.mul (K.mul a b) (K.mul a' b')) :=
    O.mul_nonneg _ _ (O.mul_nonneg _ _ ha hb) (O.mul_nonneg _ _ ha' hb')
  refine O.pos_cancel _ _ _ P0 hpos ?_
  -- key: a a′ (b − b′) ≥ b b′ (a − a′)
  have aa0 : O.le K.zero (K.mul a a') := O.mul_nonneg _ _ ha ha'
  have bb0 : O.le K.zero (K.mul b b') := O.mul_nonneg _ _ hb hb'
  have bbaa : O.le (K.mul b b') (K.mul a a') := by
    have x := O.mul_le_mul_right _ _ b' hba hb'
    have y := O.mul_le_mul_right _ _ a hba' ha
    exact O.le_trans _ _ _ x (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ y
      (TripleE.le_of_eq' K O _ _ (by lib_ring))))
  have key : O.le (K.mul (K.mul b b') (K.add a (K.neg a'))) (K.mul (K.mul a a') (K.add b (K.neg b'))) := by
    cases O.le_total (K.add a (K.neg a')) K.zero with
    | inl hneg =>
      have l : O.le (K.mul (K.mul b b') (K.add a (K.neg a'))) K.zero := by
        have := O.mul_le_mul_right _ _ (K.mul b b') hneg bb0
        exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ this (TripleE.le_of_eq' K O _ _ (by lib_ring)))
      exact O.le_trans _ _ _ l (O.mul_nonneg _ _ aa0 hd0)
    | inr hpos0 =>
      have x := O.mul_le_mul_right _ _ (K.add a (K.neg a')) bbaa hpos0
      have y := O.mul_le_mul_right _ _ (K.mul a a') hd aa0
      exact O.le_trans _ _ _ x (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ y
        (TripleE.le_of_eq' K O _ _ (by lib_ring))))
  -- (A) VV for y times a′b′, plus the key; then subtract the reference identity (B) times ab
  have yA := O.mul_le_mul_right _ _ (K.mul a' b') hY (O.mul_nonneg _ _ ha' hb')
  have s := O.add_le_add _ _ _ _ yA key
  have B : K.mul (K.mul b' (K.add K.one (K.mul a' b'))) (K.mul a b)
      = K.mul (K.mul a' (K.add K.one (K.mul b' c'))) (K.mul a b) := by rw [hZ]
  have s2 := O.add_le_add _ _ _ _ s (O.le_refl (K.neg (K.mul (K.mul b' (K.add K.one (K.mul a' b'))) (K.mul a b))))
  have e2 : K.add (K.add (K.mul (K.mul a (K.add K.one (K.mul b c))) (K.mul a' b')) (K.mul (K.mul a a') (K.add b (K.neg b'))))
      (K.neg (K.mul (K.mul b' (K.add K.one (K.mul a' b'))) (K.mul a b)))
      = K.add (K.add (K.mul (K.mul a (K.add K.one (K.mul b c))) (K.mul a' b')) (K.mul (K.mul a a') (K.add b (K.neg b'))))
      (K.neg (K.mul (K.mul a' (K.add K.one (K.mul b' c'))) (K.mul a b))) := by rw [B]
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s2 (O.le_trans _ _ _
    (TripleE.le_of_eq' K O _ _ e2) (TripleE.le_of_eq' K O _ _ ?_)))
  · lib_ring
  · lib_ring

/-- once the difference starts to grow it keeps growing up to E -/
theorem run (d : Nat → R) (E : Nat)
    (hstep : ∀ m, m + 2 ≤ E → O.le (d m) (d (m + 1)) → O.le K.zero (d (m + 1)) → O.le (d (m + 1)) (d (m + 2)))
    (m : Nat) (h0 : O.le (d m) (d (m + 1))) (h1 : O.le K.zero (d (m + 1))) :
    ∀ j, m + 1 + j ≤ E → O.le (d (m + 1)) (d (m + 1 + j)) ∧ O.le (d (m + j)) (d (m + 1 + j))
  | 0, _ => ⟨O.le_refl _, h0⟩
  | j + 1, hj => by
    have ih := run d E hstep m h0 h1 j (Nat.le_trans (Nat.le_succ _) hj)
    have nn : O.le K.zero (d (m + 1 + j)) := O.le_trans _ _ _ h1 ih.1
    have st := hstep (m + j) (by
      have : m + j + 2 = m + 1 + (j + 1) := by lib_nat
      rw [this]; exact hj) (by
      have e : m + j + 1 = m + 1 + j := by lib_nat
      rw [e]; exact ih.2) (by
      have e : m + j + 1 = m + 1 + j := by lib_nat
      rw [e]; exact nn)
    have e1 : m + j + 1 = m + 1 + j := by lib_nat
    have e2 : m + j + 2 = m + 1 + (j + 1) := by lib_nat
    rw [e1, e2] at st
    exact ⟨O.le_trans _ _ _ ih.1 st, by rw [show m + (j + 1) = m + 1 + j by lib_nat]; exact st⟩

/-- **the comparison**: d_N ≤ 0, d_E ≤ 0 and the shooting step give d_n ≤ 0 for every N ≤ n ≤ E -/
theorem tail_le (d : Nat → R) (N E : Nat)
    (hstep : ∀ m, m + 2 ≤ E → O.le (d m) (d (m + 1)) → O.le K.zero (d (m + 1)) → O.le (d (m + 1)) (d (m + 2)))
    (hN : O.le (d N) K.zero) (hE : O.le (d E) K.zero) : ∀ i, N + i ≤ E → O.le (d (N + i)) K.zero
  | 0, _ => hN
  | i + 1, hi => by
    have ih := tail_le d N E hstep hN hE i (Nat.le_trans (Nat.le_succ _) hi)
    cases O.le_total (d (N + i + 1)) K.zero with
    | inl h => exact h
    | inr h =>
      have h0 : O.le (d (N + i)) (d (N + i + 1)) := O.le_trans _ _ _ ih h
      obtain ⟨j, hj⟩ := Nat.le.dest hi
      have r := run K O d E hstep (N + i) h0 h (j) (by rw [← hj]; exact Nat.le_refl _)
      have eE : N + i + 1 + j = E := hj
      rw [eE] at r
      exact O.le_trans _ _ _ r.1 hE

/-- **the VV-equality reference has decreasing ratios backward**: if b(1 + ab) = a(1 + bc), a, b ≥ 0 and c ≤ b,
  then b ≤ a -/
theorem ref_dec (a b c : R) (ha : O.le K.zero a) (hb : O.le K.zero b) (hcb : O.le c b)
    (hZ : K.mul b (K.add K.one (K.mul a b)) = K.mul a (K.add K.one (K.mul b c))) : O.le b a := by
  -- b = a + ab(c − b) ≤ a since ab ≥ 0 and c − b ≤ 0
  have e : b = K.add a (K.mul (K.mul a b) (K.add c (K.neg b))) := by
    have : K.add b (K.mul (K.mul a b) b) = K.add a (K.mul (K.mul a b) c) := by
      refine Eq.trans ?_ (Eq.trans hZ ?_) <;> lib_ring
    calc b = K.add (K.add b (K.mul (K.mul a b) b)) (K.neg (K.mul (K.mul a b) b)) := by lib_ring
      _ = K.add (K.add a (K.mul (K.mul a b) c)) (K.neg (K.mul (K.mul a b) b)) := by rw [this]
      _ = K.add a (K.mul (K.mul a b) (K.add c (K.neg b))) := by lib_ring
  have ab0 : O.le K.zero (K.mul a b) := O.mul_nonneg _ _ ha hb
  have neg : O.le (K.add c (K.neg b)) K.zero := by
    have := O.add_le_add _ _ _ _ hcb (O.le_refl (K.neg b))
    exact O.le_trans _ _ _ this (TripleE.le_of_eq' K O _ _ (by lib_ring))
  have t := O.mul_le_mul_right _ _ (K.mul a b) neg ab0
  have u := O.add_le_add _ _ _ _ (O.le_refl a) t
  rw [e]
  exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ u (TripleE.le_of_eq' K O _ _ (by lib_ring)))

/-- **list VV ⇒ ratio VV**: with a = y₁/y₀, b = y₂/y₁, c = y₃/y₂ (y₀, y₁, y₂ > 0), (y₀ + y₂)y₂ ≤ (y₁ + y₃)y₁ gives
  b(1 + ab) ≤ a(1 + bc) -/
theorem ratio_vv (F : OField.OF K O) (y0 y1 y2 y3 : R) (p0 : O.le K.zero y0) (n0 : y0 ≠ K.zero)
    (p1 : O.le K.zero y1) (n1 : y1 ≠ K.zero) (n2 : y2 ≠ K.zero)
    (hvv : O.le (K.mul (K.add y0 y2) y2) (K.mul (K.add y1 y3) y1)) :
    O.le (K.mul (K.mul y2 (F.inv y1)) (K.add K.one (K.mul (K.mul y1 (F.inv y0)) (K.mul y2 (F.inv y1)))))
      (K.mul (K.mul y1 (F.inv y0)) (K.add K.one (K.mul (K.mul y2 (F.inv y1)) (K.mul y3 (F.inv y2))))) := by
  have P : O.le K.zero (K.mul y0 y1) := O.mul_nonneg _ _ p0 p1
  have Pn : K.mul y0 y1 ≠ K.zero := fun e => n1 (O.pos_mul_eq_zero _ _ p0 n0 e)
  refine O.pos_cancel _ _ _ P Pn ?_
  have e1 : K.mul (K.mul (K.mul y2 (F.inv y1)) (K.add K.one (K.mul (K.mul y1 (F.inv y0)) (K.mul y2 (F.inv y1))))) (K.mul y0 y1)
      = K.add (K.mul (K.mul y2 y0) (K.mul y1 (F.inv y1)))
          (K.mul (K.mul y2 y2) (K.mul (K.mul (K.mul y1 (F.inv y1)) (K.mul y1 (F.inv y1))) (K.mul y0 (F.inv y0)))) := by lib_ring
  have e2 : K.mul (K.mul (K.mul y1 (F.inv y0)) (K.add K.one (K.mul (K.mul y2 (F.inv y1)) (K.mul y3 (F.inv y2))))) (K.mul y0 y1)
      = K.add (K.mul (K.mul y1 y1) (K.mul y0 (F.inv y0)))
          (K.mul (K.mul y1 y3) (K.mul (K.mul (K.mul y0 (F.inv y0)) (K.mul y1 (F.inv y1))) (K.mul y2 (F.inv y2)))) := by lib_ring
  rw [e1, e2, F.mul_inv y0 n0, F.mul_inv y1 n1, F.mul_inv y2 n2]
  exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ hvv (TripleE.le_of_eq' K O _ _ (by lib_ring)))

/-- **ratio comparison ⇒ cross inequality**: Y₁/Y₀ ≤ M₁/M₀ (Y₀, M₀ > 0) gives Y₁M₀ ≤ Y₀M₁ -/
theorem cross_of_ratio (F : OField.OF K O) (Y0 Y1 M0 M1 : R) (pY : O.le K.zero Y0) (nY : Y0 ≠ K.zero)
    (pM : O.le K.zero M0) (nM : M0 ≠ K.zero)
    (h : O.le (K.mul Y1 (F.inv Y0)) (K.mul M1 (F.inv M0))) : O.le (K.mul Y1 M0) (K.mul Y0 M1) := by
  have P : O.le K.zero (K.mul Y0 M0) := O.mul_nonneg _ _ pY pM
  have w := O.mul_le_mul_right _ _ (K.mul Y0 M0) h P
  have e1 : K.mul (K.mul Y1 (F.inv Y0)) (K.mul Y0 M0) = K.mul (K.mul Y1 M0) (K.mul Y0 (F.inv Y0)) := by lib_ring
  have e2 : K.mul (K.mul M1 (F.inv M0)) (K.mul Y0 M0) = K.mul (K.mul Y0 M1) (K.mul M0 (F.inv M0)) := by lib_ring
  rw [e1, e2, F.mul_inv Y0 nY, F.mul_inv M0 nM] at w
  exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ w (TripleE.le_of_eq' K O _ _ (by lib_ring)))

/-- **one backward step of the potential bound** for the VV-equality reference: with b(1 + ab) = a(1 + bc),
  0 ≤ c ≤ b ≤ ρ, Φ = b + κ(b − c) ≤ R ≤ ρ, ρ²(1 + κ) = κ, ρ² ≤ κ and 1 − b(b − c) > 0, the previous ratio satisfies
  a ≤ ρ and a + κ(a − b) ≤ R -/
theorem pot_step (h1 : O.le K.zero K.one) (a b c ρ κ R : R) (hb : O.le K.zero b) (hcb : O.le c b)
    (hbρ : O.le b ρ) (hρ : O.le K.zero ρ) (hκ : O.le K.zero κ) (eκ : K.mul (K.mul ρ ρ) (K.add K.one κ) = κ)
    (hρκ : O.le (K.mul ρ ρ) κ) (hΦ : O.le (K.add b (K.mul κ (K.add b (K.neg c)))) R) (hR : O.le R ρ)
    (hpos : O.le K.zero (K.add K.one (K.neg (K.mul b (K.add b (K.neg c))))))
    (hne : K.add K.one (K.neg (K.mul b (K.add b (K.neg c)))) ≠ K.zero)
    (hZ : K.mul b (K.add K.one (K.mul a b)) = K.mul a (K.add K.one (K.mul b c))) :
    O.le a ρ ∧ O.le (K.add a (K.mul κ (K.add a (K.neg b)))) R := by
  have eA : K.mul a (K.add K.one (K.neg (K.mul b (K.add b (K.neg c))))) = b := by
    have h : K.add b (K.mul (K.mul a b) b) = K.add a (K.mul (K.mul a b) c) := by
      refine Eq.trans ?_ (Eq.trans hZ ?_) <;> lib_ring
    calc K.mul a (K.add K.one (K.neg (K.mul b (K.add b (K.neg c)))))
        = K.add (K.add a (K.mul (K.mul a b) c)) (K.neg (K.mul (K.mul a b) b)) := by lib_ring
      _ = K.add (K.add b (K.mul (K.mul a b) b)) (K.neg (K.mul (K.mul a b) b)) := by rw [h]
      _ = b := by lib_ring
  have bc0 : O.le K.zero (K.add b (K.neg c)) := by
    have := O.add_le_add _ _ _ _ hcb (O.le_refl (K.neg c))
    exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) this
  have ρb : O.le (K.mul ρ b) κ := by
    have := O.mul_le_mul_right _ _ ρ hbρ hρ
    exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ this hρκ)
  have t1 : O.le (K.add b (K.mul (K.mul ρ b) (K.add b (K.neg c)))) ρ := by
    have := O.add_le_add _ _ _ _ (O.le_refl b) (O.mul_le_mul_right _ _ _ ρb bc0)
    exact O.le_trans _ _ _ this (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ hΦ hR))
  have aρ : O.le a ρ := by
    refine O.pos_cancel _ _ _ hpos hne ?_
    rw [eA]
    have := O.add_le_add _ _ _ _ t1 (O.le_refl (K.neg (K.mul (K.mul ρ b) (K.add b (K.neg c)))))
    exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ this (TripleE.le_of_eq' K O _ _ (by lib_ring)))
  refine ⟨aρ, ?_⟩
  have eab : K.add a (K.neg b) = K.mul (K.mul a b) (K.add b (K.neg c)) := by
    calc K.add a (K.neg b) = K.add a (K.neg (K.mul a (K.add K.one (K.neg (K.mul b (K.add b (K.neg c))))))) := by rw [eA]
      _ = K.mul (K.mul a b) (K.add b (K.neg c)) := by lib_ring
  have abρ : O.le (K.mul a b) (K.mul ρ ρ) := by
    have x := O.mul_le_mul_right _ _ b aρ hb
    have y := O.mul_le_mul_right _ _ ρ hbρ hρ
    exact O.le_trans _ _ _ x (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ y
      (TripleE.le_of_eq' K O _ _ (by lib_ring))))
  have k1 : O.le K.zero (K.add K.one κ) := by
    have := O.add_le_add _ _ _ _ h1 hκ
    exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) this
  have u := O.mul_le_mul_right _ _ (K.add b (K.neg c)) abρ bc0
  have v := O.mul_le_mul_right _ _ (K.add K.one κ) u k1
  have w := O.add_le_add _ _ _ _ (O.le_refl b) v
  have e1 : K.add a (K.mul κ (K.add a (K.neg b)))
      = K.add b (K.mul (K.mul (K.mul a b) (K.add b (K.neg c))) (K.add K.one κ)) := by
    calc K.add a (K.mul κ (K.add a (K.neg b))) = K.add b (K.mul (K.add a (K.neg b)) (K.add K.one κ)) := by lib_ring
      _ = _ := by rw [eab]
  have e2 : K.add b (K.mul (K.mul (K.mul ρ ρ) (K.add b (K.neg c))) (K.add K.one κ))
      = K.add b (K.mul κ (K.add b (K.neg c))) := by
    calc K.add b (K.mul (K.mul (K.mul ρ ρ) (K.add b (K.neg c))) (K.add K.one κ))
        = K.add b (K.mul (K.mul (K.mul ρ ρ) (K.add K.one κ)) (K.add b (K.neg c))) := by lib_ring
      _ = _ := by rw [eκ]
  rw [e1]
  exact O.le_trans _ _ _ w (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ e2) hΦ)

/-- **every ratio of the VV-equality reference is ≤ ρ** (backward induction from the end E: z_E = 0, z_{E−1} = r):
  for m + i + 1 = E, z_m ≤ ρ, z_{m+1} ≤ z_m and z_m + κ(z_m − z_{m+1}) ≤ r(1 + κ) -/
theorem pot_run (h1 : O.le K.zero K.one) (z : Nat → R) (E : Nat) (r ρ κ : R) (hz0 : ∀ m, O.le K.zero (z m))
    (hE : z E = K.zero) (hE1 : ∀ m, m + 1 = E → z m = r) (hr : O.le K.zero r)
    (hZ : ∀ m, m + 2 ≤ E → K.mul (z (m + 1)) (K.add K.one (K.mul (z m) (z (m + 1))))
      = K.mul (z m) (K.add K.one (K.mul (z (m + 1)) (z (m + 2)))))
    (hρ : O.le K.zero ρ) (hκ : O.le K.zero κ) (eκ : K.mul (K.mul ρ ρ) (K.add K.one κ) = κ) (hρκ : O.le (K.mul ρ ρ) κ)
    (hR : O.le (K.mul r (K.add K.one κ)) ρ)
    (h1ρ : O.le K.zero (K.add K.one (K.neg (K.mul ρ ρ)))) (h1ρn : K.add K.one (K.neg (K.mul ρ ρ)) ≠ K.zero) :
    ∀ i m, m + i + 1 = E → O.le (z m) ρ ∧ O.le (z (m + 1)) (z m) ∧
      O.le (K.add (z m) (K.mul κ (K.add (z m) (K.neg (z (m + 1)))))) (K.mul r (K.add K.one κ))
  | 0, m, hm => by
    have hm0 : m + 1 = E := hm
    have e1 : z m = r := hE1 m hm0
    have e2 : z (m + 1) = K.zero := by rw [hm0]; exact hE
    rw [e1, e2]
    have k1 : O.le K.one (K.add K.one κ) := by
      have := O.add_le_add _ _ _ _ (O.le_refl K.one) hκ
      exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) this
    have rR : O.le r (K.mul r (K.add K.one κ)) := by
      have := O.mul_le_mul_right _ _ r k1 hr
      exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ this (TripleE.le_of_eq' K O _ _ (by lib_ring)))
    exact ⟨O.le_trans _ _ _ rR hR, hr, TripleE.le_of_eq' K O _ _ (by lib_ring)⟩
  | i + 1, m, hm => by
    have hm' : m + 1 + i + 1 = E := by rw [← hm]; lib_nat
    have ih := pot_run h1 z E r ρ κ hz0 hE hE1 hr hZ hρ hκ eκ hρκ hR h1ρ h1ρn i (m + 1) hm'
    have hm2 : m + 2 ≤ E := by rw [← hm]; lib_nat_le
    have Z := hZ m hm2
    have b0 := hz0 (m + 1)
    have c0 := hz0 (m + 2)
    -- b(b − c) ≤ ρ²
    have x : O.le (K.add (z (m + 1)) (K.neg (z (m + 2)))) (z (m + 1)) := by
      have := O.add_le_add _ _ _ _ (O.le_refl (K.add (z (m + 1)) (K.neg (z (m + 2))))) c0
      exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ this (TripleE.le_of_eq' K O _ _ (by lib_ring)))
    have bb : O.le (K.mul (z (m + 1)) (K.add (z (m + 1)) (K.neg (z (m + 2))))) (K.mul ρ ρ) := by
      have y := O.mul_le_mul_right _ _ (z (m + 1)) x b0
      have w := O.mul_le_mul_right _ _ (z (m + 1)) ih.1 b0
      have v := O.mul_le_mul_right _ _ ρ ih.1 hρ
      exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ y (O.le_trans _ _ _ w
        (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ v (TripleE.le_of_eq' K O _ _ (by lib_ring))))))
    have pge : O.le (K.add K.one (K.neg (K.mul ρ ρ)))
        (K.add K.one (K.neg (K.mul (z (m + 1)) (K.add (z (m + 1)) (K.neg (z (m + 2))))))) := by
      have := O.add_le_add _ _ _ _ bb (O.le_refl (K.add (K.add K.one (K.neg (K.mul ρ ρ)))
        (K.neg (K.mul (z (m + 1)) (K.add (z (m + 1)) (K.neg (z (m + 2))))))))
      exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ this (TripleE.le_of_eq' K O _ _ (by lib_ring)))
    have hpos := O.le_trans _ _ _ h1ρ pge
    have hne : K.add K.one (K.neg (K.mul (z (m + 1)) (K.add (z (m + 1)) (K.neg (z (m + 2)))))) ≠ K.zero := fun e => by
      rw [e] at pge
      exact h1ρn (O.le_antisymm _ _ pge h1ρ)
    have ps := pot_step K O h1 (z m) (z (m + 1)) (z (m + 2)) ρ κ (K.mul r (K.add K.one κ)) b0 ih.2.1 ih.1 hρ hκ eκ hρκ
      ih.2.2 hR hpos hne Z
    exact ⟨ps.1, ref_dec K O (z m) (z (m + 1)) (z (m + 2)) (hz0 m) b0 ih.2.1 Z, ps.2⟩

/-- **tail comparison of ratio sequences**: y (VV inequality) and z (VV equality), both nonnegative and
  nonincreasing, positive products before the end; y_N ≤ z_N and y_E ≤ z_E give y_n ≤ z_n on N ≤ n ≤ E -/
theorem tail_cmp (y z : Nat → R) (N E : Nat) (hy0 : ∀ m, O.le K.zero (y m)) (hz0 : ∀ m, O.le K.zero (z m))
    (hyd : ∀ m, O.le (y (m + 1)) (y m)) (hzd : ∀ m, m + 1 ≤ E → O.le (z (m + 1)) (z m))
    (hP : ∀ m, m + 2 ≤ E → K.mul (K.mul (y m) (y (m + 1))) (K.mul (z m) (z (m + 1))) ≠ K.zero)
    (hY : ∀ m, m + 2 ≤ E → O.le (K.mul (y (m + 1)) (K.add K.one (K.mul (y m) (y (m + 1)))))
      (K.mul (y m) (K.add K.one (K.mul (y (m + 1)) (y (m + 2))))))
    (hZ : ∀ m, m + 2 ≤ E → K.mul (z (m + 1)) (K.add K.one (K.mul (z m) (z (m + 1))))
      = K.mul (z m) (K.add K.one (K.mul (z (m + 1)) (z (m + 2)))))
    (hN : O.le (y N) (z N)) (hE : O.le (y E) (z E)) :
    ∀ i, N + i ≤ E → O.le (y (N + i)) (z (N + i)) := by
  have dle : ∀ a b, O.le a b → O.le (K.add a (K.neg b)) K.zero := fun a b h => by
    have := O.add_le_add _ _ _ _ h (O.le_refl (K.neg b))
    exact O.le_trans _ _ _ this (TripleE.le_of_eq' K O _ _ (by lib_ring))
  have back : ∀ a b, O.le (K.add a (K.neg b)) K.zero → O.le a b := fun a b h => by
    have := O.add_le_add _ _ _ _ h (O.le_refl b)
    exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ this (TripleE.le_of_eq' K O _ _ (by lib_ring)))
  have st : ∀ m, m + 2 ≤ E → O.le (K.add (y m) (K.neg (z m))) (K.add (y (m + 1)) (K.neg (z (m + 1)))) →
      O.le K.zero (K.add (y (m + 1)) (K.neg (z (m + 1)))) →
      O.le (K.add (y (m + 1)) (K.neg (z (m + 1)))) (K.add (y (m + 2)) (K.neg (z (m + 2)))) := fun m hm h0 h1 =>
    shoot_step K O (y m) (z m) (y (m + 1)) (z (m + 1)) (y (m + 2)) (z (m + 2)) (hy0 _) (hz0 _) (hy0 _) (hz0 _)
      (hP m hm) (hY m hm) (hZ m hm) (hyd m) (hzd m (Nat.le_trans (Nat.le_succ _) hm)) h0 h1
  intro i hi
  exact back _ _ (tail_le K O (fun m => K.add (y m) (K.neg (z m))) N E st (dle _ _ hN) (dle _ _ hE) i hi)

end TailShoot

#print axioms TailShoot.shoot_step
#print axioms TailShoot.run
#print axioms TailShoot.tail_le
#print axioms TailShoot.ref_dec
#print axioms TailShoot.ratio_vv
#print axioms TailShoot.cross_of_ratio
#print axioms TailShoot.pot_step
#print axioms TailShoot.pot_run
#print axioms TailShoot.tail_cmp

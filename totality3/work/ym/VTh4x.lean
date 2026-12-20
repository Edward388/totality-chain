/-
  ym/VTh4x — T45, G78m 6f-A′-2c: the alternating sums T = ϑ₄(Q), T' = Σ(−1)^c c² Q^(c²) on a box, by five duplications with
  the squares of the lower bound 3 ≤ ϑ₃(y)²(1 − y²).  x = 1 − Q², A_i, t_i = ϑ₃, ϑ₄ at Q^(2^i), box errors ≤ δ, 1000 δ ≤ x⁴, 10x ≤ 1:
    step     c·t'² ≤ u, A·t = t'² + E, |E| ≤ δ, 3 ≤ A²z  ⇒  |c·A·t| ≤ u + cδ,  3c²·t² ≤ (u + cδ)²z
    chain    27·|A₁t₁| ≤ 5x³,   729·|A₀t₀| ≤ x⁴
    deriv    4·|A₀·T'| ≤ 3x²
  Lean 4 core only, no axioms.
-/
import ym.VTh3Lo
import ym.ThetaDBound3
import ym.N0Inst

namespace VTh4x

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- |a| ≤ b -/
def B (b a : R) : Prop := O.le (K.neg b) a ∧ O.le a b

theorem b_nn (h1 : O.le K.zero K.one) (b a : R) (h : B K O b a) : O.le K.zero b := by
  have s := O.add_le_add _ _ _ _ h.1 h.2
  have t : O.le K.zero (K.add b b) := by
    apply VThetaLo.le_of_sub_nn K O
    refine O.le_trans _ _ _ (VHPart.le_sub K O _ _ s) (R2aAbs.leq K O _ _ ?_)
    lib_ring
  cases O.le_total K.zero b with
  | inl h => exact h
  | inr h =>
    refine O.le_trans _ _ _ t ?_
    have u := O.add_le_add _ _ _ _ (O.le_refl b) h
    rw [DetChain.add_zero'] at u
    exact u

theorem b_mono (b b' a : R) (h : B K O b a) (hb : O.le b b') : B K O b' a := by
  refine ⟨O.le_trans _ _ _ ?_ h.1, O.le_trans _ _ _ h.2 hb⟩
  apply VThetaLo.le_of_sub_nn K O
  exact O.le_trans _ _ _ (VHPart.le_sub K O _ _ hb) (R2aAbs.leq K O _ _ (by lib_ring))

theorem b_smul (c b a : R) (hc : O.le K.zero c) (h : B K O b a) : B K O (K.mul c b) (K.mul c a) := by
  constructor
  · apply VThetaLo.le_of_sub_nn K O
    exact O.le_trans _ _ _ (O.mul_nonneg _ _ hc (VHPart.le_sub K O _ _ h.1)) (R2aAbs.leq K O _ _ (by lib_ring))
  · apply VThetaLo.le_of_sub_nn K O
    exact O.le_trans _ _ _ (O.mul_nonneg _ _ hc (VHPart.le_sub K O _ _ h.2)) (R2aAbs.leq K O _ _ (by lib_ring))

theorem b_cancel (c b a : R) (hc : YMChain.Pos K O c) (h : B K O (K.mul c b) (K.mul c a)) : B K O b a := by
  constructor
  · apply VThetaLo.le_of_sub_nn K O
    apply B2Box.nn_cancel K O _ _ hc
    exact O.le_trans _ _ _ (VHPart.le_sub K O _ _ h.1) (R2aAbs.leq K O _ _ (by lib_ring))
  · apply VThetaLo.le_of_sub_nn K O
    apply B2Box.nn_cancel K O _ _ hc
    exact O.le_trans _ _ _ (VHPart.le_sub K O _ _ h.2) (R2aAbs.leq K O _ _ (by lib_ring))

theorem step (h1 : O.le K.zero K.one) (c u δ A z t t' E : R) (hc : O.le K.zero c) (hz : O.le K.zero z) (hu : O.le (K.mul c (K.mul t' t')) u)
    (e : K.mul A t = K.add (K.mul t' t') E) (hE : B K O δ E) (h3 : O.le (cN K 3) (K.mul (K.mul A A) z)) :
    B K O (K.add u (K.mul c δ)) (K.mul c (K.mul A t))
    ∧ O.le (K.mul (cN K 3) (K.mul (K.mul c c) (K.mul t t))) (K.mul (K.mul (K.add u (K.mul c δ)) (K.add u (K.mul c δ))) z) := by
  have p := O.mul_nonneg _ _ hc (QuatUnit.sq_nn K O t')
  have b : B K O (K.add u (K.mul c δ)) (K.mul c (K.mul A t)) := by
    rw [e]
    constructor
    · apply VThetaLo.le_of_sub_nn K O
      refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ p (O.le_trans _ _ _ p hu)) (O.mul_nonneg _ _ hc (VHPart.le_sub K O _ _ hE.1))) (R2aAbs.leq K O _ _ ?_)
      generalize K.mul t' t' = s
      lib_ring
    · apply VThetaLo.le_of_sub_nn K O
      refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (VHPart.le_sub K O _ _ hu) (O.mul_nonneg _ _ hc (VHPart.le_sub K O _ _ hE.2))) (R2aAbs.leq K O _ _ ?_)
      generalize K.mul t' t' = s
      lib_ring
  refine ⟨b, ?_⟩
  have s := ThetaBound.sq_le K O _ _ b
  have a1 := O.mul_nonneg _ _ (VHPart.le_sub K O _ _ s) hz
  have a2 := O.mul_nonneg _ _ (VHPart.le_sub K O _ _ h3) (O.mul_nonneg _ _ (QuatUnit.sq_nn K O c) (QuatUnit.sq_nn K O t))
  apply VThetaLo.le_of_sub_nn K O
  refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ a1 a2) (R2aAbs.leq K O _ _ ?_)
  generalize K.add u (K.mul c δ) = v
  generalize cN K 3 = c3
  lib_ring

/-- the five levels: the numbers, abstractly -/
structure Lv (x δ : R) (A t z E : Nat → R) : Prop where
  x0 : O.le K.zero x
  x1 : O.le (K.mul (cN K 10) x) K.one
  d0 : O.le K.zero δ
  d1 : O.le (K.mul (cN K 1000) δ) (K.mul (K.mul x x) (K.mul x x))
  z0 : ∀ i, O.le K.zero (z i)
  z1 : O.le (z 1) (K.mul (cN K 2) x)
  z2 : O.le (z 2) (K.mul (cN K 4) x)
  z3 : O.le (z 3) (K.mul (cN K 8) x)
  z4 : O.le (z 4) K.one
  A3 : ∀ i, 1 ≤ i → i ≤ 4 → O.le (cN K 3) (K.mul (K.mul (A i) (A i)) (z i))
  t5 : O.le (K.mul (t 5) (t 5)) K.one
  e : ∀ i, K.mul (A i) (t i) = K.add (K.mul (t (i + 1)) (t (i + 1))) (E i)
  hE : ∀ i, i ≤ 4 → B K O δ (E i)

theorem le_mul2 (a b c d : R) (ha : O.le K.zero a) (hd : O.le K.zero d) (h : O.le a b) (h' : O.le c d) (_ : O.le K.zero c) : O.le (K.mul a c) (K.mul b d) := by
  have p := O.mul_le_mul_right _ _ _ h hd
  have q := O.mul_le_mul_right _ _ _ h' ha
  rw [K.mul_comm c a, K.mul_comm d a] at q
  exact O.le_trans _ _ _ q p

/-- x³, x⁴ against numbers -/
theorem small_x (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le (K.mul (cN K 10) x) K.one) :
    O.le (K.mul (cN K 1000) (K.mul x (K.mul x x))) K.one ∧ O.le (K.mul (cN K 1000) (K.mul (K.mul x x) (K.mul x x))) x := by
  have a0 := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 10) hx0
  have a2 := le_mul2 K O _ _ _ _ a0 h1 hx1 hx1 a0
  have a3 := le_mul2 K O _ _ _ _ a0 (by rw [K.one_mul]; exact h1) hx1 a2 (O.mul_nonneg _ _ a0 a0)
  have e : cN K 1000 = K.mul (cN K 10) (K.mul (cN K 10) (cN K 10)) := by rw [← SU2CharExp.cN_mul, ← SU2CharExp.cN_mul]
  have r : O.le (K.mul (cN K 1000) (K.mul x (K.mul x x))) K.one := by
    refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) (O.le_trans _ _ _ a3 (R2aAbs.leq K O _ _ (by rw [K.one_mul, K.one_mul])))
    rw [e]
    generalize cN K 10 = t
    lib_ring
  refine ⟨r, ?_⟩
  have s := O.mul_le_mul_right _ _ _ r hx0
  rw [K.one_mul] at s
  exact O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by generalize cN K 1000 = t; lib_ring)) s

theorem chain (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x δ : R) (A t z E : Nat → R) (H : Lv K O x δ A t z E) :
    B K O (K.mul (cN K 5) (K.mul x (K.mul x x))) (K.mul (cN K 27) (K.mul (A 1) (t 1)))
    ∧ B K O (K.mul (K.mul x x) (K.mul x x)) (K.mul (cN K 729) (K.mul (A 0) (t 0))) := by
  have n := fun k => B2Box.cN_nn K O h1 k
  have sx := small_x K O h1 h10 x H.x0 H.x1
  have x0 := H.x0
  have x2 := O.mul_nonneg _ _ x0 x0
  have x4 := O.mul_nonneg _ _ x2 x2
  -- δ against x and 1
  have dx : O.le (K.mul (cN K 1000000) δ) x := by
    have a := O.mul_le_mul_right _ _ _ H.d1 (n 1000)
    refine O.le_trans _ _ _ (O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) a) (O.le_trans _ _ _ (R2aAbs.leq K O _ _ (K.mul_comm _ _)) sx.2)
    rw [show cN K 1000000 = K.mul (cN K 1000) (cN K 1000) from SU2CharExp.cN_mul K 1000 1000]
    generalize cN K 1000 = t
    lib_ring
  have x1' : O.le x K.one := by
    apply VThetaLo.le_of_sub_nn K O
    refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (VHPart.le_sub K O _ _ H.x1) (O.mul_nonneg _ _ (n 9) x0)) (R2aAbs.leq K O _ _ ?_)
    show K.add (K.add K.one (K.neg (K.mul (K.add K.one (cN K 9)) x))) (K.mul (cN K 9) x) = _
    generalize cN K 9 = t
    lib_ring
  have d1' : O.le (K.mul (cN K 1000000) δ) K.one := O.le_trans _ _ _ dx x1'
  have dle : ∀ a : Nat, a ≤ 1000000 → O.le (K.mul (cN K a) δ) K.one := fun a ha =>
    O.le_trans _ _ _ (O.mul_le_mul_right _ _ _ (GaussMom.cN_mono K O h1 _ _ ha) H.d0) d1'
  have dlx : ∀ a : Nat, a ≤ 1000000 → O.le (K.mul (cN K a) δ) x := fun a ha =>
    O.le_trans _ _ _ (O.mul_le_mul_right _ _ _ (GaussMom.cN_mono K O h1 _ _ ha) H.d0) dx
  -- level 4
  have l4 := (step K O h1 K.one K.one δ (A 4) (z 4) (t 4) (t 5) (E 4) h1 (H.z0 4) (by rw [K.one_mul]; exact H.t5) (H.e 4) (H.hE 4 (Nat.le_refl 4)) (H.A3 4 (by decide) (by decide))).2
  -- 3·t₄² ≤ 1 + 3δ … as 100·3·t₄² ≤ 101
  have m4 : O.le (K.mul (cN K 300) (K.mul (t 4) (t 4))) (cN K 101) := by
    have a := O.mul_nonneg _ _ (O.mul_nonneg _ _ (QuatUnit.sq_nn K O (K.add K.one (K.mul K.one δ))) (VHPart.le_sub K O _ _ H.z4)) (n 100)
    have b := O.mul_nonneg _ _ (VHPart.le_sub K O _ _ l4) (n 100)
    have d := VHPart.le_sub K O _ _ (dle 300 (by decide))
    have d' := O.mul_nonneg _ _ (VHPart.le_sub K O _ _ (dle 1 (by decide))) (O.mul_nonneg _ _ (n 100) H.d0)
    apply VThetaLo.le_of_sub_nn K O
    refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ a b) (HeatGoodL.add_nn K O _ _ d d')) (R2aAbs.leq K O _ _ ?_)
    have e3 : cN K 300 = K.mul (cN K 3) (cN K 100) := SU2CharExp.cN_mul K 3 100
    have e1 : cN K 101 = K.add K.one (cN K 100) := rfl
    have c1 : cN K 1 = K.one := by show K.add K.one K.zero = _; lib_ring
    have c3 : cN K 3 = K.add K.one (K.add K.one (K.add K.one K.zero)) := rfl
    rw [e3, e1, c1, c3]
    generalize K.mul (t 4) (t 4) = s
    generalize z 4 = y
    generalize cN K 100 = h
    ring_z
  -- level 3: 300·|A₃t₃| ≤ 102
  have l3 := (step K O h1 (cN K 300) (cN K 101) δ (A 3) (z 3) (t 3) (t 4) (E 3) (n 300) (H.z0 3) m4 (H.e 3) (H.hE 3 (by decide)) (H.A3 3 (by decide) (by decide))).2
  have m3 : O.le (K.mul (cN K 270000) (K.mul (t 3) (t 3))) (K.mul (cN K (102 * 102 * 8)) x) := by
    have q0 : O.le K.zero (K.add (cN K 101) (K.mul (cN K 300) δ)) := HeatGoodL.add_nn K O _ _ (n 101) (O.mul_nonneg _ _ (n 300) H.d0)
    have q1 : O.le (K.add (cN K 101) (K.mul (cN K 300) δ)) (cN K 102) := by
      refine O.le_trans _ _ _ (O.add_le_add _ _ _ _ (O.le_refl _) (dle 300 (by decide))) (R2aAbs.leq K O _ _ ?_)
      show _ = K.add K.one (cN K 101)
      exact K.add_comm _ _
    have q2 := VTh3Lo.sq_mono K O _ _ q0 q1
    have q3 := le_mul2 K O _ _ _ _ (O.mul_nonneg _ _ q0 q0) (O.mul_nonneg _ _ (n 8) x0) q2 H.z3 (H.z0 3)
    refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) (O.le_trans _ _ _ l3 (O.le_trans _ _ _ q3 (R2aAbs.leq K O _ _ ?_)))
    · rw [show cN K 270000 = K.mul (cN K 3) (K.mul (cN K 300) (cN K 300)) by rw [← SU2CharExp.cN_mul, ← SU2CharExp.cN_mul]]
      generalize cN K 3 = a
      generalize cN K 300 = b
      generalize K.mul (t 3) (t 3) = s
      lib_ring
    · rw [SU2CharExp.cN_mul, SU2CharExp.cN_mul]
      generalize cN K 102 = a
      generalize cN K 8 = b
      lib_ring
  -- level 2: 3·|A₂t₂| ≤ x after scaling by 270000
  have l2 := step K O h1 (cN K 270000) (K.mul (cN K (102 * 102 * 8)) x) δ (A 2) (z 2) (t 2) (t 3) (E 2) (n _) (H.z0 2) m3 (H.e 2) (H.hE 2 (by decide)) (H.A3 2 (by decide) (by decide))
  have m2 : O.le (K.mul (cN K 27) (K.mul (t 2) (t 2))) (K.mul (cN K 4) (K.mul x (K.mul x x))) := by
    have q0 : O.le K.zero (K.add (K.mul (cN K (102 * 102 * 8)) x) (K.mul (cN K 270000) δ)) := HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (n _) x0) (O.mul_nonneg _ _ (n _) H.d0)
    have q1 : O.le (K.add (K.mul (cN K (102 * 102 * 8)) x) (K.mul (cN K 270000) δ)) (K.mul (cN K 90000) x) := by
      have a := O.mul_le_mul_right _ _ _ (GaussMom.cN_mono K O h1 (1 + 102 * 102 * 8) 90000 (by decide)) x0
      refine O.le_trans _ _ _ (O.add_le_add _ _ _ _ (O.le_refl _) (dlx 270000 (by decide))) (O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) a)
      rw [SU2Char.cN_add]
      show _ = K.mul (K.add (K.add K.one K.zero) _) x
      generalize cN K (102 * 102 * 8) = y
      lib_ring
    have q2 := VTh3Lo.sq_mono K O _ _ q0 q1
    have q3 := le_mul2 K O _ _ _ _ (O.mul_nonneg _ _ q0 q0) (O.mul_nonneg _ _ (n 4) x0) q2 H.z2 (H.z0 2)
    have q4 := O.le_trans _ _ _ l2.2 q3
    apply VThetaLo.le_of_sub_nn K O
    apply B2Box.nn_cancel K O _ _ (B2Box.pos_mul K O _ _ (B2Box.pos_succ K O h1 h10 89999) (B2Box.pos_succ K O h1 h10 89999))
    refine O.le_trans _ _ _ (VHPart.le_sub K O _ _ q4) (R2aAbs.leq K O _ _ ?_)
    show K.add _ _ = K.mul (K.mul (cN K 90000) (cN K 90000)) _
    rw [show cN K 27 = K.mul (cN K 3) (K.mul (cN K 3) (cN K 3)) by rw [← SU2CharExp.cN_mul, ← SU2CharExp.cN_mul],
      show cN K 270000 = K.mul (cN K 3) (cN K 90000) from SU2CharExp.cN_mul K 3 90000]
    generalize cN K 3 = a
    generalize cN K 90000 = b
    generalize cN K 4 = c
    generalize K.mul (t 2) (t 2) = s
    lib_ring
  -- level 1
  have l1 := step K O h1 (cN K 27) (K.mul (cN K 4) (K.mul x (K.mul x x))) δ (A 1) (z 1) (t 1) (t 2) (E 1) (n _) (H.z0 1) m2 (H.e 1) (H.hE 1 (by decide)) (H.A3 1 (by decide) (by decide))
  have x3 := O.mul_nonneg _ _ x0 x2
  have dx3 : O.le (K.mul (cN K 1000) δ) (K.mul x (K.mul x x)) := by
    refine O.le_trans _ _ _ H.d1 ?_
    have a := O.mul_nonneg _ _ (VHPart.le_sub K O _ _ x1') x3
    apply VThetaLo.le_of_sub_nn K O
    exact O.le_trans _ _ _ a (R2aAbs.leq K O _ _ (by lib_ring))
  have q1 : O.le (K.add (K.mul (cN K 4) (K.mul x (K.mul x x))) (K.mul (cN K 27) δ)) (K.mul (cN K 5) (K.mul x (K.mul x x))) := by
    refine O.le_trans _ _ _ (O.add_le_add _ _ _ _ (O.le_refl _) (O.le_trans _ _ _ (O.mul_le_mul_right _ _ _ (GaussMom.cN_mono K O h1 27 1000 (by decide)) H.d0) dx3)) (R2aAbs.leq K O _ _ ?_)
    show _ = K.mul (K.add K.one (cN K 4)) _
    generalize cN K 4 = c
    lib_ring
  have b1 := b_mono K O _ _ _ l1.1 q1
  refine ⟨b1, ?_⟩
  -- 2187 t₁² ≤ 50 x⁷
  have q0 : O.le K.zero (K.add (K.mul (cN K 4) (K.mul x (K.mul x x))) (K.mul (cN K 27) δ)) := HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (n _) x3) (O.mul_nonneg _ _ (n _) H.d0)
  have q2 := VTh3Lo.sq_mono K O _ _ q0 q1
  have q3 := le_mul2 K O _ _ _ _ (O.mul_nonneg _ _ q0 q0) (O.mul_nonneg _ _ (n 2) x0) q2 H.z1 (H.z0 1)
  have q4 := O.le_trans _ _ _ l1.2 q3
  have e2187 : cN K 2187 = K.mul (cN K 3) (K.mul (cN K 27) (cN K 27)) := by rw [← SU2CharExp.cN_mul, ← SU2CharExp.cN_mul]
  have m1 : O.le (K.mul (cN K 2187) (K.mul (t 1) (t 1))) (K.mul (cN K 50) (K.mul (K.mul x (K.mul x x)) (K.mul (K.mul x x) (K.mul x x)))) := by
    refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) (O.le_trans _ _ _ q4 (R2aAbs.leq K O _ _ ?_))
    · rw [e2187]
      generalize cN K 3 = a
      generalize cN K 27 = b
      generalize K.mul (t 1) (t 1) = s
      lib_ring
    · rw [show cN K 50 = K.mul (K.mul (cN K 5) (cN K 5)) (cN K 2) by rw [← SU2CharExp.cN_mul, ← SU2CharExp.cN_mul]]
      generalize cN K 5 = a
      generalize cN K 2 = b
      lib_ring
  have l0 := b_smul K O (cN K 1) _ _ (n 1) (H.hE 0 (by decide))
  have b0 : B K O (K.mul (cN K 3) (K.mul (K.mul x x) (K.mul x x))) (K.mul (cN K 2187) (K.mul (A 0) (t 0))) := by
    have p := O.mul_nonneg _ _ (n 2187) (QuatUnit.sq_nn K O (t 1))
    have hE := H.hE 0 (by decide)
    have u1 : O.le (K.mul (cN K 50) (K.mul (K.mul x (K.mul x x)) (K.mul (K.mul x x) (K.mul x x)))) (K.mul (K.mul x x) (K.mul x x)) := by
      have a := O.mul_le_mul_right _ _ _ (O.le_trans _ _ _ (O.mul_le_mul_right _ _ _ (GaussMom.cN_mono K O h1 50 1000 (by decide)) x3) sx.1) x4
      rw [K.one_mul] at a
      exact O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by generalize cN K 50 = c; lib_ring)) a
    have u2 : O.le (K.mul (cN K 2000) δ) (K.mul (cN K 2) (K.mul (K.mul x x) (K.mul x x))) := by
      have a := O.mul_le_mul_right _ _ _ H.d1 (n 2)
      refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) (O.le_trans _ _ _ a (R2aAbs.leq K O _ _ (K.mul_comm _ _)))
      rw [show cN K 2000 = K.mul (cN K 2) (cN K 1000) from SU2CharExp.cN_mul K 2 1000]
      generalize cN K 2 = c
      generalize cN K 1000 = d
      lib_ring
    have u3 : O.le (K.mul (cN K 187) δ) (K.mul (K.mul x x) (K.mul x x)) := O.le_trans _ _ _ (O.mul_le_mul_right _ _ _ (GaussMom.cN_mono K O h1 187 1000 (by decide)) H.d0) H.d1
    have hs : O.le (K.mul (cN K 2187) δ) (K.mul (cN K 3) (K.mul (K.mul x x) (K.mul x x))) := by
      refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) (O.le_trans _ _ _ (O.add_le_add _ _ _ _ u2 u3) (R2aAbs.leq K O _ _ ?_))
      · rw [show cN K 2187 = K.add (cN K 2000) (cN K 187) from SU2Char.cN_add K 2000 187]
        generalize cN K 2000 = c
        generalize cN K 187 = d
        lib_ring
      · show _ = K.mul (K.add K.one (cN K 2)) _
        generalize cN K 2 = c
        lib_ring
    have e0 := H.e 0
    rw [e0]
    -- sharper for the sum: 50x⁷ + 2187δ ≤ 3x⁴ with 2187·1000δ ≤ 2187x⁴
    have hs' : O.le (K.add (K.mul (cN K 50) (K.mul (K.mul x (K.mul x x)) (K.mul (K.mul x x) (K.mul x x)))) (K.mul (cN K 2187) δ)) (K.mul (cN K 3) (K.mul (K.mul x x) (K.mul x x))) := by
      have a := O.mul_le_mul_right _ _ _ (O.le_trans _ _ _ (O.mul_le_mul_right _ _ _ (GaussMom.cN_mono K O h1 (20 * 50) 1000 (by decide)) x3) sx.1) x4
      rw [K.one_mul] at a
      have v := O.mul_le_mul_right _ _ _ H.d1 (n 2187)
      apply VThetaLo.le_of_sub_nn K O
      apply B2Box.nn_cancel K O _ _ (B2Box.pos_succ K O h1 h10 999)
      have r := HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (VHPart.le_sub K O _ _ v) (O.mul_nonneg _ _ (n 50) (VHPart.le_sub K O _ _ a))) (O.mul_nonneg _ _ (n 763) x4)
      refine O.le_trans _ _ _ r (R2aAbs.leq K O _ _ ?_)
      show _ = K.mul (cN K 1000) _
      have e : K.add (cN K 50) (K.add (cN K 2187) (cN K 763)) = K.mul (cN K 1000) (cN K 3) := by
        rw [← SU2Char.cN_add, ← SU2Char.cN_add, ← SU2CharExp.cN_mul]
      have e' : cN K 763 = K.add (K.mul (cN K 1000) (cN K 3)) (K.neg (K.add (cN K 50) (cN K 2187))) := by
        rw [← e]
        generalize cN K 763 = a
        generalize cN K 50 = b
        generalize cN K 2187 = c
        lib_ring
      rw [e', show cN K (20 * 50) = cN K 1000 by rfl]
      generalize cN K 1000 = a
      generalize cN K 50 = b
      generalize cN K 2187 = c
      generalize cN K 3 = d
      lib_ring
    constructor
    · apply VThetaLo.le_of_sub_nn K O
      refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ p (VHPart.le_sub K O _ _ hs)) (O.mul_nonneg _ _ (n 2187) (VHPart.le_sub K O _ _ hE.1))) (R2aAbs.leq K O _ _ ?_)
      generalize cN K 2187 = c
      generalize cN K 3 = d
      generalize t 1 = s
      lib_ring
    · apply VThetaLo.le_of_sub_nn K O
      refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (VHPart.le_sub K O _ _ m1) (VHPart.le_sub K O _ _ hs')) (O.mul_nonneg _ _ (n 2187) (VHPart.le_sub K O _ _ hE.2))) (R2aAbs.leq K O _ _ ?_)
      generalize cN K 2187 = c
      generalize cN K 3 = d
      generalize cN K 50 = f
      generalize t 1 = s
      lib_ring
  apply b_cancel K O (cN K 3) _ _ (B2Box.pos_succ K O h1 h10 2)
  have e : K.mul (cN K 3) (K.mul (cN K 729) (K.mul (A 0) (t 0))) = K.mul (cN K 2187) (K.mul (A 0) (t 0)) := by
    rw [show cN K 2187 = K.mul (cN K 3) (cN K 729) from SU2CharExp.cN_mul K 3 729]
    generalize cN K 3 = a
    generalize cN K 729 = b
    generalize K.mul (A 0) (t 0) = c
    lib_ring
  rw [e]
  exact b0

/-- the derivative: A₀T' + V₀t₀ = 2t₁·D + E', |D| ≤ 2V₁, xV₀ ≤ A₀, z₁V₁ ≤ A₁, x ≤ z₁ ≤ 2x -/
theorem deriv (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x δ z1 A0 A1 t0 t1 T' V0 V1 D E' : R) (hx : YMChain.Pos K O x)
    (hx1 : O.le (K.mul (cN K 10) x) K.one) (hd : O.le K.zero δ) (hd1 : O.le (K.mul (cN K 1000) δ) (K.mul (K.mul x x) (K.mul x x)))
    (hz : O.le x z1) (hz2 : O.le z1 (K.mul (cN K 2) x)) (hV0 : O.le K.zero V0) (hV1 : O.le K.zero V1)
    (v0 : O.le (K.mul x V0) A0) (v1 : O.le (K.mul z1 V1) A1) (hD : B K O (K.mul (cN K 2) V1) D) (hE : B K O δ E')
    (e : K.add (K.mul A0 T') (K.mul V0 t0) = K.add (K.mul (cN K 2) (K.mul t1 D)) E')
    (b1 : B K O (K.mul (cN K 5) (K.mul x (K.mul x x))) (K.mul (cN K 27) (K.mul A1 t1)))
    (b0 : B K O (K.mul (K.mul x x) (K.mul x x)) (K.mul (cN K 729) (K.mul A0 t0))) (F : OField.OF K O) :
    B K O (K.mul (cN K 3) (K.mul x x)) (K.mul (cN K 4) (K.mul A0 T')) := by
  have n := fun k => B2Box.cN_nn K O h1 k
  have sx := small_x K O h1 h10 x hx.1 hx1
  have x0 := hx.1
  have x2 := O.mul_nonneg _ _ x0 x0
  have x3 := O.mul_nonneg _ _ x0 x2
  have x4 := O.mul_nonneg _ _ x2 x2
  have z0 := O.le_trans _ _ _ x0 hz
  -- an absolute value of t₁ and t₀: s₁ = ±t₁ ≥ 0
  have ab : ∀ t : R, ∃ s, O.le K.zero s ∧ B K O s t ∧ ∀ c b : R, O.le K.zero c → B K O b (K.mul c t) → O.le (K.mul c s) b := by
    intro t
    cases O.le_total K.zero t with
    | inl h =>
      refine ⟨t, h, ⟨O.le_trans _ _ _ ?_ h, O.le_refl _⟩, fun c b _ hb => hb.2⟩
      exact VOneCut.np_of_nn K O _ _ h rfl
    | inr h =>
      refine ⟨K.neg t, VOneCut.nn_of_np K O _ h, ⟨R2aAbs.leq K O _ _ (by lib_ring), O.le_trans _ _ _ h (VOneCut.nn_of_np K O _ h)⟩, fun c b _ hb => ?_⟩
      apply VThetaLo.le_of_sub_nn K O
      exact O.le_trans _ _ _ (VHPart.le_sub K O _ _ hb.1) (R2aAbs.leq K O _ _ (by lib_ring))
  have ⟨s1, s10, bs1, u1⟩ := ab t1
  have ⟨s0, s00, bs0, u0⟩ := ab t0
  have A00 := O.le_trans _ _ _ (O.mul_nonneg _ _ x0 hV0) v0
  have A10 := O.le_trans _ _ _ (O.mul_nonneg _ _ z0 hV1) v1
  have w1 := u1 (K.mul (cN K 27) A1) _ (O.mul_nonneg _ _ (n 27) A10) (by rw [show K.mul (K.mul (cN K 27) A1) t1 = K.mul (cN K 27) (K.mul A1 t1) by generalize cN K 27 = c; lib_ring]; exact b1)
  have w0 := u0 (K.mul (cN K 729) A0) _ (O.mul_nonneg _ _ (n 729) A00) (by rw [show K.mul (K.mul (cN K 729) A0) t0 = K.mul (cN K 729) (K.mul A0 t0) by generalize cN K 729 = c; lib_ring]; exact b0)
  -- |A₀T'| ≤ 4 s₁V₁ + δ + V₀s₀ =: M
  have p1 := ThetaDBound.pb K O t1 D s1 (K.mul (cN K 2) V1) s10 bs1 hD
  have p0 := ThetaDBound.pb K O V0 t0 V0 s0 hV0 ⟨O.le_trans _ _ _ (VOneCut.np_of_nn K O _ _ hV0 rfl) hV0, O.le_refl _⟩ bs0
  have eT : K.mul A0 T' = K.add (K.add (K.mul (cN K 2) (K.mul t1 D)) E') (K.neg (K.mul V0 t0)) := by
    rw [← e]
    lib_ring
  have M : B K O (K.add (K.add (K.mul (cN K 2) (K.mul s1 (K.mul (cN K 2) V1))) δ) (K.mul V0 s0)) (K.mul A0 T') := by
    rw [eT]
    exact ThetaDBound.add_bnd K O _ _ _ _ (ThetaDBound.add_bnd K O _ _ _ _ (b_smul K O _ _ _ (n 2) p1) hE) (ThetaDErr2.neg_bnd K O _ _ p0)
  refine b_mono K O _ _ _ (b_smul K O _ _ _ (n 4) M) ?_
  -- multiply by x·z₁ … use x ≤ z₁
  have k1 : O.le (K.mul (cN K 27) (K.mul x (K.mul V1 s1))) (K.mul (cN K 5) (K.mul x (K.mul x x))) := by
    have a := O.mul_nonneg _ _ (O.mul_nonneg _ _ (n 27) (VHPart.le_sub K O _ _ (O.le_trans _ _ _ (O.mul_le_mul_right _ _ _ hz hV1) v1))) s10
    apply VThetaLo.le_of_sub_nn K O
    refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ a (VHPart.le_sub K O _ _ w1)) (R2aAbs.leq K O _ _ ?_)
    generalize cN K 27 = c
    generalize cN K 5 = d
    lib_ring
  have k0 : O.le (K.mul (cN K 729) (K.mul x (K.mul V0 s0))) (K.mul (K.mul x x) (K.mul x x)) := by
    have a := O.mul_nonneg _ _ (O.mul_nonneg _ _ (n 729) (VHPart.le_sub K O _ _ v0)) s00
    apply VThetaLo.le_of_sub_nn K O
    refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ a (VHPart.le_sub K O _ _ w0)) (R2aAbs.leq K O _ _ ?_)
    generalize cN K 729 = c
    lib_ring
  have c1 : O.le (K.mul (cN K 27) (K.mul V1 s1)) (K.mul (cN K 5) (K.mul x x)) := by
    apply VThetaLo.le_of_sub_nn K O
    apply B2Box.nn_cancel K O _ _ hx
    exact O.le_trans _ _ _ (VHPart.le_sub K O _ _ k1) (R2aAbs.leq K O _ _ (by generalize cN K 27 = c; generalize cN K 5 = d; lib_ring))
  have x1' : O.le x K.one := by
    apply VThetaLo.le_of_sub_nn K O
    refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (VHPart.le_sub K O _ _ hx1) (O.mul_nonneg _ _ (n 9) x0)) (R2aAbs.leq K O _ _ ?_)
    show K.add (K.add K.one (K.neg (K.mul (K.add K.one (cN K 9)) x))) (K.mul (cN K 9) x) = _
    generalize cN K 9 = t
    lib_ring
  have c0 : O.le (K.mul (cN K 729) (K.mul V0 s0)) (K.mul x x) := by
    apply VThetaLo.le_of_sub_nn K O
    apply B2Box.nn_cancel K O _ _ hx
    refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (VHPart.le_sub K O _ _ k0) (O.mul_nonneg _ _ x3 (VHPart.le_sub K O _ _ x1'))) (R2aAbs.leq K O _ _ ?_)
    generalize cN K 729 = c
    lib_ring
  have cd : O.le (K.mul (cN K 1000) δ) (K.mul x x) := by
    refine O.le_trans _ _ _ hd1 ?_
    apply VThetaLo.le_of_sub_nn K O
    have a := HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ x2 (VHPart.le_sub K O _ _ x1')) (O.mul_nonneg _ _ x3 (VHPart.le_sub K O _ _ x1'))
    exact O.le_trans _ _ _ a (R2aAbs.leq K O _ _ (by lib_ring))
  -- 16·V₁s₁ ≤ 80/27 x² , 4δ ≤ x²/250, 4V₀s₀ ≤ 4/729 x²
  apply VThetaLo.le_of_sub_nn K O
  apply B2Box.nn_cancel K O _ _ (B2Box.pos_succ K O h1 h10 728999)
  have q := HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (n 432000) (VHPart.le_sub K O _ _ c1)) (O.mul_nonneg _ _ (n 4000) (VHPart.le_sub K O _ _ c0)))
    (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (n 2916) (VHPart.le_sub K O _ _ cd)) (O.mul_nonneg _ _ (n 20084) x2))
  refine O.le_trans _ _ _ q (R2aAbs.leq K O _ _ ?_)
  show _ = K.mul (cN K 729000) _
  have e1 : K.mul (cN K 432000) (cN K 27) = K.mul (cN K 729000) (cN K 16) := by rw [← SU2CharExp.cN_mul, ← SU2CharExp.cN_mul]
  have e2 : K.mul (cN K 4000) (cN K 729) = K.mul (cN K 729000) (cN K 4) := by rw [← SU2CharExp.cN_mul, ← SU2CharExp.cN_mul]
  have e3 : K.mul (cN K 2916) (cN K 1000) = K.mul (cN K 729000) (cN K 4) := by rw [← SU2CharExp.cN_mul, ← SU2CharExp.cN_mul]
  have e4 : K.add (K.add (K.mul (cN K 432000) (cN K 5)) (cN K 4000)) (K.add (cN K 2916) (cN K 20084)) = K.mul (cN K 729000) (cN K 3) := by
    rw [← SU2CharExp.cN_mul, ← SU2CharExp.cN_mul, ← SU2Char.cN_add, ← SU2Char.cN_add, ← SU2Char.cN_add]
  have e16 : cN K 16 = K.mul (cN K 4) (K.mul (cN K 2) (cN K 2)) := by rw [← SU2CharExp.cN_mul, ← SU2CharExp.cN_mul]
  have r : ∀ a b c d m y v w δ f1 f2 f3 f5 : R, K.add (K.add (K.mul a (K.add (K.mul f5 y) (K.neg (K.mul f1 v)))) (K.mul b (K.add y (K.neg (K.mul f2 w))))) (K.add (K.mul c (K.add y (K.neg (K.mul f3 δ)))) (K.mul d y))
      = K.add (K.mul (K.add (K.add (K.mul a f5) b) (K.add c d)) y) (K.neg (K.add (K.add (K.mul (K.mul a f1) v) (K.mul (K.mul b f2) w)) (K.mul (K.mul c f3) δ))) := by
    intro a b c d m y v w δ f1 f2 f3 f5
    lib_ring
  rw [r _ _ _ _ (cN K 1), e1, e2, e3, e4, e16]
  generalize cN K 729000 = g
  generalize cN K 4 = c4
  generalize cN K 2 = c2
  generalize cN K 3 = c3
  lib_ring

end VTh4x

#print axioms VTh4x.step
#print axioms VTh4x.chain
#print axioms VTh4x.deriv

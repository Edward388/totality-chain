/-
  ym/QuadLow — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 5): the plaquette near a flat background is the square of
  the covariant curl up to fourth order, from both sides.
  The links of a plaquette are (1+α) V1, (1+β) V2 on one side and (1+γ) V3, (1+δ) V4 on the other, with unit quaternions V and
  V1 V2 = V3 V4 (the background is flat there); g·x = g x g* is the rotation of a deviation.
    df_sub   for unit x, y:  |x y* − 1|² = |x − y|²
    split    (1+α)(1+β') − (1+γ)(1+δ') = X + Y,  X = α + β' − γ − δ' (the curl),  Y = α β' − γ δ'
    quad     **|X|² ≤ 2 |P − 1|² + 4 (|α|²|β|² + |γ|²|δ|²)  and  |P − 1|² ≤ 2 |X|² + 4 (|α|²|β|² + |γ|²|δ|²)**, β' = V1·β, δ' = V3·δ
    quad_r   when |α|², |γ|² ≤ r:  |X|² ≤ 2 |P − 1|² + 4 r (|β|² + |δ|²)
  For one plaquette and every configuration; no measure.  Over every ordered commutative ring, no division.
  Lean 4 core only, no axioms.
-/
import ym.RectStokes

namespace QuadLow

open YMChain QBinom UVRec TwistGap SheetSum RectStokes

variable {R : Type} (K : DetChain.CRing R)

/-- 1 + x -/
def op (x : H4 R) : H4 R := qa K (qo K) x
def qsub (x y : H4 R) : H4 R := qa K x (qg K y)

theorem sub_mul (x y w : H4 R) : qsub K (qm K x w) (qm K y w) = qm K (qsub K x y) w := by
  apply h4_ext <;>
  · cases x with | mk x0 xv =>
    cases xv
    cases y with | mk y0 yv =>
    cases yv
    cases w with | mk w0 wv =>
    cases wv
    dsimp only [qsub, qa, qg, qm, dot, cr, ad, ng, sc]
    lib_ring

/-- **the defect of x y*** -/
theorem df_sub (x y : H4 R) (hy : qn K y = K.one) : df K (qm K x (qc K y)) = qn K (qsub K x y) := by
  have e : dl K (qm K x (qc K y)) = qm K (qsub K x y) (qc K y) := by
    rw [← sub_mul, inv_r K y hy]
    rfl
  unfold df
  rw [e, qn_mul, qn_qc, hy, K.mul_comm, K.one_mul]

/-- **the curl and the quadratic part** -/
theorem split (α β γ δ : H4 R) : qsub K (qm K (op K α) (op K β)) (qm K (op K γ) (op K δ)) =
    qa K (qsub K (qa K α β) (qa K γ δ)) (qsub K (qm K α β) (qm K γ δ)) := by
  apply h4_ext <;>
  · cases α with | mk x0 xv =>
    cases xv
    cases β with | mk y0 yv =>
    cases yv
    cases γ with | mk z0 zv =>
    cases zv
    cases δ with | mk w0 wv =>
    cases wv
    dsimp only [op, qo, qsub, qa, qg, qm, dot, cr, ad, ng, sc]
    lib_ring

theorem cj_op (g x : H4 R) (hg : qn K g = K.one) : qm K g (op K x) = qm K (op K (cj K g x)) g := by
  have e : cj K g (op K x) = op K (cj K g x) := by
    have d : ∀ h : H4 R, qm K (qm K g (op K x)) h = qa K (qm K g h) (qm K (qm K g x) h) := fun h => by
      apply h4_ext <;>
      · cases g with | mk x0 xv =>
        cases xv
        cases x with | mk y0 yv =>
        cases yv
        cases h with | mk z0 zv =>
        cases zv
        dsimp only [op, qo, qa, qm, dot, cr, ad, sc]
        lib_ring
    unfold cj
    rw [d, inv_r K g hg]
    rfl
  rw [← e]
  unfold cj
  rw [qm_assoc, inv_l K g hg, qm_one]

theorem cj_qn (g x : H4 R) (hg : qn K g = K.one) : qn K (cj K g x) = qn K x := by
  unfold cj
  rw [qn_mul, qn_mul, qn_qc, hg, K.one_mul, K.mul_comm, K.one_mul]

/-- one side of the plaquette -/
theorem side (x y V W : H4 R) (hV : qn K V = K.one) : qm K (qm K (op K x) V) (qm K (op K y) W) = qm K (qm K (op K x) (op K (cj K V y))) (qm K V W) := by
  have a : qm K V (qm K (op K y) W) = qm K (op K (cj K V y)) (qm K V W) := by
    rw [← qm_assoc, cj_op K V y hV, qm_assoc]
  rw [qm_assoc, a, ← qm_assoc]

variable (O : ORing K)

theorem qg_qn (x : H4 R) : qn K (qg K x) = qn K x := by
  cases x with | mk a v =>
  cases v
  dsimp only [qn, qg, nr, dot, ng]
  lib_ring

/-- |x + y|² ≤ 2 |x|² + 2 |y|² -/
theorem two (x y : H4 R) : O.le (qn K (qa K x y)) (K.add (K.add (qn K x) (qn K x)) (K.add (qn K y) (qn K y))) := by
  refine of_cert K O _ _ _ (qn0 K O (qsub K x y)) ?_
  cases x with | mk x0 xv =>
  cases xv
  cases y with | mk y0 yv =>
  cases yv
  dsimp only [qsub, qa, qg, qn, nr, dot, ad, ng]
  lib_ring

theorem two_sub (x y : H4 R) : O.le (qn K (qsub K x y)) (K.add (K.add (qn K x) (qn K x)) (K.add (qn K y) (qn K y))) := by
  have t := two K O x (qg K y)
  rw [qg_qn] at t
  exact t

theorem back (x y : H4 R) : qsub K (qa K x y) y = x := by
  apply h4_ext <;>
  · cases x with | mk x0 xv =>
    cases xv
    cases y with | mk y0 yv =>
    cases yv
    dsimp only [qsub, qa, qg, ad, ng]
    lib_ring

theorem cmb (x p q n u v : R) (h : O.le x (K.add (K.add p p) (K.add n n))) (hn : O.le n (K.add (K.add u u) (K.add v v))) (hq : p = q) :
    O.le x (K.add (K.add q q) (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add u v))) := by
  rw [← hq]
  have a := to_sub K O _ _ hn
  exact of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ h) (nn_add K O _ _ a a)) (by lib_ring)

/-- **the plaquette against the square of the curl** -/
theorem quad (α β γ δ V1 V2 V3 V4 : H4 R) (h1 : qn K V1 = K.one) (h2 : qn K V2 = K.one) (h3 : qn K V3 = K.one) (flat : qm K V1 V2 = qm K V3 V4)
    (uc : qn K (qm K (op K γ) V3) = K.one) (ud : qn K (qm K (op K δ) V4) = K.one) :
    O.le (qn K (qsub K (qa K α (cj K V1 β)) (qa K γ (cj K V3 δ))))
      (K.add (K.add (df K (qm K (qm K (qm K (op K α) V1) (qm K (op K β) V2)) (qc K (qm K (qm K (op K γ) V3) (qm K (op K δ) V4)))))
          (df K (qm K (qm K (qm K (op K α) V1) (qm K (op K β) V2)) (qc K (qm K (qm K (op K γ) V3) (qm K (op K δ) V4))))))
        (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (K.mul (qn K α) (qn K β)) (K.mul (qn K γ) (qn K δ))))) ∧
    O.le (df K (qm K (qm K (qm K (op K α) V1) (qm K (op K β) V2)) (qc K (qm K (qm K (op K γ) V3) (qm K (op K δ) V4)))))
      (K.add (K.add (qn K (qsub K (qa K α (cj K V1 β)) (qa K γ (cj K V3 δ)))) (qn K (qsub K (qa K α (cj K V1 β)) (qa K γ (cj K V3 δ)))))
        (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (K.mul (qn K α) (qn K β)) (K.mul (qn K γ) (qn K δ))))) := by
  have e : df K (qm K (qm K (qm K (op K α) V1) (qm K (op K β) V2)) (qc K (qm K (qm K (op K γ) V3) (qm K (op K δ) V4)))) =
      qn K (qa K (qsub K (qa K α (cj K V1 β)) (qa K γ (cj K V3 δ))) (qsub K (qm K α (cj K V1 β)) (qm K γ (cj K V3 δ)))) := by
    rw [df_sub K _ _ (un_mul K _ _ uc ud), side K α β V1 V2 h1, side K γ δ V3 V4 h3, ← flat, sub_mul, qn_mul, un_mul K _ _ h1 h2, split, K.mul_comm, K.one_mul]
  have n := two_sub K O (qm K α (cj K V1 β)) (qm K γ (cj K V3 δ))
  rw [qn_mul, qn_mul, cj_qn K V1 β h1, cj_qn K V3 δ h3] at n
  have a := two_sub K O (qa K (qsub K (qa K α (cj K V1 β)) (qa K γ (cj K V3 δ))) (qsub K (qm K α (cj K V1 β)) (qm K γ (cj K V3 δ)))) (qsub K (qm K α (cj K V1 β)) (qm K γ (cj K V3 δ)))
  rw [back] at a
  have b := two K O (qsub K (qa K α (cj K V1 β)) (qa K γ (cj K V3 δ))) (qsub K (qm K α (cj K V1 β)) (qm K γ (cj K V3 δ)))
  rw [e]
  exact ⟨cmb K O _ _ _ _ _ _ a n rfl, cmb K O _ _ _ _ _ _ b n rfl⟩

/-- **with small deviations** -/
theorem quad_r (α β γ δ V1 V2 V3 V4 : H4 R) (h1 : qn K V1 = K.one) (h2 : qn K V2 = K.one) (h3 : qn K V3 = K.one) (flat : qm K V1 V2 = qm K V3 V4)
    (uc : qn K (qm K (op K γ) V3) = K.one) (ud : qn K (qm K (op K δ) V4) = K.one) (r : R) (ha : O.le (qn K α) r) (hc : O.le (qn K γ) r) (four : O.le K.zero K.one) :
    O.le (qn K (qsub K (qa K α (cj K V1 β)) (qa K γ (cj K V3 δ))))
      (K.add (K.add (df K (qm K (qm K (qm K (op K α) V1) (qm K (op K β) V2)) (qc K (qm K (qm K (op K γ) V3) (qm K (op K δ) V4)))))
          (df K (qm K (qm K (qm K (op K α) V1) (qm K (op K β) V2)) (qc K (qm K (qm K (op K γ) V3) (qm K (op K δ) V4))))))
        (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul r (K.add (qn K β) (qn K δ))))) := by
  have q := (quad K O α β γ δ V1 V2 V3 V4 h1 h2 h3 flat uc ud).1
  have f := nn_add K O _ _ (nn_add K O _ _ four four) (nn_add K O _ _ four four)
  have m := O.mul_nonneg _ _ f (nn_add K O _ _ (O.mul_nonneg _ _ (to_sub K O _ _ ha) (qn0 K O β)) (O.mul_nonneg _ _ (to_sub K O _ _ hc) (qn0 K O δ)))
  exact O.le_trans _ _ _ q (of_cert K O _ _ _ m (by lib_ring))

end QuadLow

#print axioms QuadLow.df_sub
#print axioms QuadLow.split
#print axioms QuadLow.quad
#print axioms QuadLow.quad_r

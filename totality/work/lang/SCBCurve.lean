/-
  lang/SCBCurve — SC_MAP step S11-B3: the standard conjecture B for a smooth projective curve, on correspondences
  acting on cohomology (lang/SCBDef). H^*(X) of a curve of genus g has the basis e_0 (H^0), e_1, …, e_2g (H^1) and
  e_(2g+1) (H^2, the class of a point); L (cup with the class of a hyperplane section H of degree deg H) maps e_0 to
  deg H · e_(2g+1) and kills H^1 and H^2 (lCurve). With
      DiagAx (SCBDef, S4 parts),  ε' = [X × pt]_* algebraic (e_(2g+1) ↦ e_0),
      algebraic operators closed under scalars (ℚ-coefficients),  c · deg H = 1
  as hypotheses, B(X) holds (d = 1):                                                                (b_curve)
      i = 0:  c ε' inverts L on H^0;      i = 1:  L^0 = id is inverted by the diagonal.
  (L itself need not be assumed algebraic here.)
    lCurve, epsC, degC, curveC, ScalClosed, act_scal, algOp_scal, beq_succ, beq_refl', b_curve
  Lean 4 core plus lang/SCBDef; proofs by hand, no axioms.
-/
import lang.SCBDef

namespace SCBCurve

open LibSemi LibSum SCKun SCBDef

section
variable {R : Type} (K : CSemi R)

/-- L on a curve: e_0 ↦ deg H · e_(2g+1), H^1 and H^2 ↦ 0. -/
def lCurve (g : Nat) (dH : R) (v : Nat → R) (k : Nat) : R :=
  cond (Nat.beq k (2 * g + 1)) (K.mul dH (v 0)) K.zero

/-- ε' = [X × pt]_*: e_(2g+1) ↦ e_0. -/
def epsC (g : Nat) (v : Nat → R) (k : Nat) : R :=
  cond (Nat.beq k 0) (v (2 * g + 1)) K.zero

/-- the degrees: H^0 = ⟨e_0⟩, H^1 = ⟨e_1, …, e_2g⟩, H^2 = ⟨e_(2g+1)⟩. -/
def degC (g : Nat) : Nat → (Nat → R) → Prop
  | 0 => fun v => ∀ k, Nat.beq k 0 = false → v k = K.zero
  | 1 => fun v => v 0 = K.zero ∧ v (2 * g + 1) = K.zero
  | _ => fun v => ∀ k, Nat.beq k (2 * g + 1) = false → v k = K.zero

/-- the correspondence data of a curve. -/
def curveC (g : Nat) (dH : R) (P : Nat → Nat → R) (Alg : (Nat → Nat → R) → Prop) : CorrData R where
  n := 2 * g + 2
  P := P
  Alg := Alg
  L := lCurve K g dH
  Deg := degC K g
  d := 1

/-- algebraic Künneth matrices are closed under scalars. -/
def ScalClosed (C : CorrData R) : Prop := ∀ (c : R) κ, C.Alg κ → C.Alg (fun a b => K.mul c (κ a b))

theorem act_scal (n : Nat) (P κ : Nat → Nat → R) (c : R) (v : Nat → R) (k : Nat) :
    act K n P (fun a b => K.mul c (κ a b)) v k = K.mul c (act K n P κ v k) := by
  show sum K (fun l => K.mul (vm K n v P l) (K.mul c (κ l k))) (rng n) = K.mul c (sum K (fun l => K.mul (vm K n v P l) (κ l k)) (rng n))
  rw [mul_sum]
  exact sum_ext K _ _ (fun l => by
    show K.mul (vm K n v P l) (K.mul c (κ l k)) = K.mul c (K.mul (vm K n v P l) (κ l k))
    rw [← K.mul_assoc, ← K.mul_assoc, K.mul_comm (vm K n v P l) c]) (rng n)

theorem algOp_scal (C : CorrData R) (hS : ScalClosed K C) (c : R) (f : (Nat → R) → Nat → R) (hf : AlgOp K C f) :
    AlgOp K C (fun v k => K.mul c (f v k)) := by
  obtain ⟨κ, hκ, e⟩ := hf
  exact ⟨fun a b => K.mul c (κ a b), hS c κ hκ, fun v k hk => by rw [act_scal, e v k hk]⟩

end

theorem beq_succ (k : Nat) : Nat.beq (k + 1) 0 = false := rfl

theorem beq_refl' : ∀ a : Nat, Nat.beq a a = true
  | 0 => rfl
  | a + 1 => beq_refl' a

section
variable {R : Type} (K : CSemi R) (g : Nat) (dH : R) (P : Nat → Nat → R) (Alg : (Nat → Nat → R) → Prop)

/-- **B for a curve**, with the S4 parts, [X × pt] and the scalars as hypotheses. -/
theorem b_curve (hD : DiagAx K (curveC K g dH P Alg)) (hS : ScalClosed K (curveC K g dH P Alg))
    (hE : AlgOp K (curveC K g dH P Alg) (epsC K g)) (c : R) (hc : K.mul c dH = K.one) : LefB K (curveC K g dH P Alg) := by
  intro i hi
  cases i with
  | zero =>
    obtain ⟨κ, hκ, eκ⟩ := algOp_scal K _ hS c _ hE
    refine ⟨κ, hκ, fun v hv k hk => ?_⟩
    rw [eκ _ k hk]
    show K.mul c (epsC K g (lCurve K g dH v) k) = v k
    cases k with
    | zero =>
      show K.mul c (lCurve K g dH v (2 * g + 1)) = v 0
      show K.mul c (cond (Nat.beq (2 * g + 1) (2 * g + 1)) (K.mul dH (v 0)) K.zero) = v 0
      rw [beq_refl' (2 * g + 1)]
      show K.mul c (K.mul dH (v 0)) = v 0
      rw [← K.mul_assoc, hc, K.one_mul]
    | succ k =>
      show K.mul c K.zero = v (k + 1)
      rw [hv (k + 1) (beq_succ k), K.mul_comm]
      exact K.zero_mul c
  | succ i =>
    cases i with
    | zero =>
      obtain ⟨κ, hκ, eκ⟩ := hD
      exact ⟨κ, hκ, fun v _ k hk => eκ _ k hk⟩
    | succ i => exact absurd hi (Nat.not_succ_le_zero i ∘ Nat.le_of_succ_le_succ)

end

end SCBCurve

#print axioms SCBCurve.lCurve
#print axioms SCBCurve.epsC
#print axioms SCBCurve.degC
#print axioms SCBCurve.curveC
#print axioms SCBCurve.ScalClosed
#print axioms SCBCurve.act_scal
#print axioms SCBCurve.algOp_scal
#print axioms SCBCurve.beq_succ
#print axioms SCBCurve.beq_refl'
#print axioms SCBCurve.b_curve

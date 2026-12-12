/-
  stmt/clay/QuadCoef — T45C-b3: t^n coefficients (n ≥ 1) of f(A(t)) for a polynomial f whose monomials have
  degree 0 or 2 (the SU(2) equations): coefT (n + 1) (subst s f) = sum over the terms c x_v x_w of
  c * cv (coefficients of s v) (coefficients of s w) (n + 1) 0  (quad_coef).  Also the convolution with the unit
  series (cv_unit) and congruence of cv (cv_congr_g, cv_congr).  Lean 4 core only, no axioms.
-/
import stmt.clay.CoefT

namespace Open.YangMillsC.QuadCoef

open LibRat Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.CoefT LibRing

/-- coefficient sequence of a polynomial in t -/
def cs (q : MP) : Nat → Q := fun a => coefT a q

theorem cv_congr_g (f g g' : Nat → Q) (h : ∀ b, g b = g' b) : ∀ i j, cv f g i j = cv f g' i j
  | 0, j => by show ratR.mul (f 0) (g j) = ratR.mul (f 0) (g' j); rw [h j]
  | i + 1, j => by
    show ratR.add (ratR.mul (f (i + 1)) (g j)) (cv f g i (j + 1)) =
      ratR.add (ratR.mul (f (i + 1)) (g' j)) (cv f g' i (j + 1))
    rw [h j, cv_congr_g f g g' h i (j + 1)]

/-- the unit series 1 = mpC 1 -/
theorem cs_one (b : Nat) : cs (mpC oneQ) b = cond (Nat.beq 0 b) ratR.one ratR.zero := by
  show ratR.add (cond (Nat.beq 0 b) oneQ zeroQ) ratR.zero = _
  cases Nat.beq 0 b with
  | true => show ratR.add ratR.one ratR.zero = ratR.one; lib_ring
  | false => show ratR.add ratR.zero ratR.zero = ratR.zero; lib_ring

theorem cv_unit (f : Nat → Q) : ∀ i j, cv f (cs (mpC oneQ)) i j = cond (Nat.beq j 0) (f i) ratR.zero
  | 0, j => by
    show ratR.mul (f 0) (cs (mpC oneQ) j) = _
    rw [cs_one]
    cases j with
    | zero => show ratR.mul (f 0) ratR.one = f 0; lib_ring
    | succ j => show ratR.mul (f 0) ratR.zero = ratR.zero; lib_ring
  | i + 1, j => by
    show ratR.add (ratR.mul (f (i + 1)) (cs (mpC oneQ) j)) (cv f (cs (mpC oneQ)) i (j + 1)) = _
    rw [cs_one, cv_unit f i (j + 1)]
    cases j with
    | zero => show ratR.add (ratR.mul (f (i + 1)) ratR.one) ratR.zero = f (i + 1); lib_ring
    | succ j => show ratR.add (ratR.mul (f (i + 1)) ratR.zero) ratR.zero = ratR.zero; lib_ring

/-- q * 1 has the coefficients of q -/
theorem cs_mul_one (q : MP) (j : Nat) : cs (mpMul q (mpC oneQ)) j = cs q j := by
  show coefT j (mpMul q (mpC oneQ)) = _
  rw [coefT_mul]
  exact cv_unit (cs q) j 0

/-- degree 0 or 2 monomials, as a Boolean check -/
def quadB : MP → Bool
  | [] => true
  | (_, m) :: r => (Nat.beq m.length 0 || Nat.beq m.length 2) && quadB r

/-- the contribution of one term c x_m: c * cv (cs (s v)) (cs (s w)) n 0 for m = [v, w], else 0 -/
def contrib (s : Nat → MP) (n : Nat) (c : Q) : List Nat → Q
  | [] => ratR.zero
  | [_] => ratR.zero
  | [v, w] => ratR.mul c (cv (cs (s v)) (cs (s w)) n 0)
  | _ :: _ :: _ :: _ => ratR.zero

/-- the quadratic convolution sum of f -/
def qsum (s : Nat → MP) (n : Nat) : MP → Q
  | [] => ratR.zero
  | (c, m) :: r => ratR.add (contrib s n c m) (qsum s n r)

theorem coef_mono2 (s : Nat → MP) (v w n : Nat) :
    coefT n (substMono s [v, w]) = cv (cs (s v)) (cs (s w)) n 0 := by
  show coefT n (mpMul (s v) (mpMul (s w) (mpC oneQ))) = _
  rw [coefT_mul]
  exact cv_congr_g _ _ _ (cs_mul_one (s w)) n 0

theorem coef_mono0 (s : Nat → MP) (n : Nat) : coefT (n + 1) (substMono s []) = ratR.zero := by
  show cs (mpC oneQ) (n + 1) = _
  exact (cs_one (n + 1)).trans rfl

/-- **t^(n+1) coefficients of a degree 0 / 2 polynomial at A(t)** -/
theorem quad_coef (s : Nat → MP) (n : Nat) : ∀ f, quadB f = true → coefT (n + 1) (subst s f) = qsum s (n + 1) f
  | [], _ => rfl
  | (c, m) :: r, h => by
    have h' : ((Nat.beq m.length 0 || Nat.beq m.length 2) && quadB r) = true := h
    cases hm : (Nat.beq m.length 0 || Nat.beq m.length 2) with
    | false => rw [hm] at h'; exact Bool.noConfusion h'
    | true =>
      rw [hm] at h'
      have hr : quadB r = true := h'
      show coefT (n + 1) (mpAdd (mpScale c [] (substMono s m)) (subst s r)) =
        ratR.add (contrib s (n + 1) c m) (qsum s (n + 1) r)
      have e : coefT (n + 1) (mpScale c [] (substMono s m)) = mulQ c (coefT (n + 1) (substMono s m)) := by
        have e0 := coefT_scale c [] (n + 1) (substMono s m)
        rw [show ([] : List Nat).length + (n + 1) = n + 1 from Nat.zero_add (n + 1)] at e0
        exact e0
      rw [coefT_add, e, quad_coef s n r hr]
      cases m with
      | nil =>
        rw [coef_mono0]
        show ratR.add (ratR.mul c ratR.zero) (qsum s (n + 1) r) = ratR.add ratR.zero (qsum s (n + 1) r)
        lib_ring
      | cons v m =>
        cases m with
        | nil => exact Bool.noConfusion hm
        | cons w m =>
          cases m with
          | nil =>
            show ratR.add (ratR.mul c (coefT (n + 1) (substMono s [v, w]))) (qsum s (n + 1) r) =
              ratR.add (ratR.mul c (cv (cs (s v)) (cs (s w)) (n + 1) 0)) (qsum s (n + 1) r)
            rw [coef_mono2]
          | cons u m => exact Bool.noConfusion hm

end Open.YangMillsC.QuadCoef

#print axioms Open.YangMillsC.QuadCoef.cv_congr_g
#print axioms Open.YangMillsC.QuadCoef.cs_one
#print axioms Open.YangMillsC.QuadCoef.cv_unit
#print axioms Open.YangMillsC.QuadCoef.cs_mul_one
#print axioms Open.YangMillsC.QuadCoef.coef_mono2
#print axioms Open.YangMillsC.QuadCoef.coef_mono0
#print axioms Open.YangMillsC.QuadCoef.quad_coef

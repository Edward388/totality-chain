/-
  bsd/KRed.lean — BSD goal T39F-E1c-0 (second piece): reduction modulo g in ℚ[t]. Two lists with the same
  coefficients have the same normal form (pnorm), and pmodAux g f a is congruent to a modulo g for every fuel f:
  each step subtracts (top coefficient)·t^k·g. Congruence Cong g a b means a = b + h·g up to coefficients.
    canon_nil, canon_eq, cong_refl, cong_symm, cong_trans, pshift_mul, step_cong, pmodAux_cong, pmod_cong
  Lean 4 core plus bsd/KPoly.
-/
import bsd.KPoly

namespace KRed
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly

/-! ## Normal forms -/

theorem pnorm_nil : pnorm [] = [] := rfl

theorem isz_of_eq {x : Q} (h : x = zeroQ) : isZeroQ x = true := by rw [h]; rfl

/-- A list with all coefficients zero normalizes to []. -/
theorem canon_nil : ∀ b : QP, CEq [] b → pnorm b = []
  | [], _ => rfl
  | y :: b, h => by
    have hy : y = zeroQ := (h 0).symm
    rw [pnorm_cons, canon_nil b (fun k => h (k + 1)), pcons_nil_t y (isz_of_eq hy)]

/-- **Same coefficients, same normal form.** -/
theorem canon_eq : ∀ (a b : QP), CEq a b → pnorm a = pnorm b
  | [], b, h => (canon_nil b h).symm
  | x :: a, [], h => canon_nil (x :: a) (ceq_symm h)
  | x :: a, y :: b, h => by
    have hx : x = y := h 0
    rw [pnorm_cons, pnorm_cons, hx, canon_eq a b (fun k => h (k + 1))]

/-! ## Congruence modulo g -/

/-- a ≡ b modulo g: a = b + h·g coefficientwise. -/
def Cong (g a b : QP) : Prop := ∃ h : QP, CEq a (padd b (pmul h g))

theorem padd_nil (b : QP) : CEq (padd b []) b := fun k => by rw [coef_padd, coef_nil, add_zeroQ]

theorem cong_refl (g a : QP) : Cong g a a := ⟨[], ceq_symm (padd_nil a)⟩

theorem cong_of_ceq (g : QP) {a b : QP} (h : CEq a b) : Cong g a b := ⟨[], ceq_trans h (ceq_symm (padd_nil b))⟩

def mone : Q := negQ oneQ

theorem q1 (b x y : Q) (h : x = addQ b y) : b = addQ x (mulQ mone y) := by
  rw [h]
  show b = ratR.add (ratR.add b y) (ratR.mul (ratR.neg ratR.one) y)
  lib_ring

theorem cong_symm (g : QP) {a b : QP} (h : Cong g a b) : Cong g b a := by
  obtain ⟨u, hu⟩ := h
  refine ⟨pscale mone u, fun k => ?_⟩
  rw [coef_padd, (pmul_pscale mone g u) k, coef_pscale]
  have e := hu k
  rw [coef_padd] at e
  exact q1 _ _ _ e

theorem q2 (a b c x y : Q) (h1 : a = addQ b x) (h2 : b = addQ c y) : a = addQ c (addQ y x) := by
  rw [h1, h2]
  show ratR.add (ratR.add c y) x = ratR.add c (ratR.add y x)
  lib_ring

theorem cong_trans (g : QP) {a b c : QP} (h1 : Cong g a b) (h2 : Cong g b c) : Cong g a c := by
  obtain ⟨u, hu⟩ := h1
  obtain ⟨v, hv⟩ := h2
  refine ⟨padd v u, fun k => ?_⟩
  rw [coef_padd, pmul_padd g v u k, coef_padd]
  have e1 := hu k
  have e2 := hv k
  rw [coef_padd] at e1 e2
  exact q2 _ _ _ _ _ e1 e2

/-! ## One reduction step -/

theorem q0 (z : Q) : z = addQ (mulQ oneQ z) zeroQ := by
  show z = ratR.add (ratR.mul ratR.one z) ratR.zero
  lib_ring

/-- t^k · g. -/
theorem pshift_mul (g : QP) : ∀ k : Nat, CEq (pshift k g) (pmul (pshift k [oneQ]) g)
  | 0 => fun j => by
    show coef g j = coef (pmul [oneQ] g) j
    rw [pmul_cons, coef_padd, coef_pscale]
    cases j with
    | zero => exact q0 _
    | succ j => exact q0 _
  | k + 1 => fun j => by
    show coef (zeroQ :: pshift k g) j = coef (pmul (zeroQ :: pshift k [oneQ]) g) j
    rw [pmul_zcons (pshift k [oneQ]) g j]
    exact cons_congr zeroQ (pshift_mul g k) j

theorem q3 (a c s : Q) : a = addQ (addQ a (mulQ c s)) (mulQ (negQ c) s) := by
  show a = ratR.add (ratR.add a (ratR.mul c s)) (ratR.mul (ratR.neg c) s)
  lib_ring

/-- a ≡ a + c·t^k·g. -/
theorem step_cong (g a : QP) (c : Q) (k : Nat) : Cong g a (padd a (pscale c (pshift k g))) := by
  refine ⟨pscale (negQ c) (pshift k [oneQ]), fun j => ?_⟩
  rw [coef_padd, coef_padd, coef_pscale, pmul_pscale (negQ c) g (pshift k [oneQ]) j, coef_pscale,
    ← pshift_mul g k j]
  exact q3 _ _ _

/-! ## The remainder is congruent -/

theorem pmodAux_cong (g : QP) : ∀ (f : Nat) (a : QP), Cong g a (pmodAux g f a)
  | 0, a => cong_of_ceq g (ceq_symm (coef_pnorm a))
  | f + 1, a => by
    have h0 : Cong g a (pnorm a) := cong_of_ceq g (ceq_symm (coef_pnorm a))
    show Cong g a (if (pnorm a).length < g.length then pnorm a
      else pmodAux g f (padd (pnorm a) (pscale (negQ (lastD (pnorm a) zeroQ)) (pshift ((pnorm a).length - g.length) g))))
    cases Nat.lt_or_ge (pnorm a).length g.length with
    | inl hl =>
      rw [ite_eq_left hl]
      exact h0
    | inr hg =>
      rw [ite_eq_right (fun hl => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hl hg))]
      exact cong_trans g h0 (cong_trans g (step_cong g _ _ _) (pmodAux_cong g f _))

/-- **pmod g a ≡ a modulo g.** -/
theorem pmod_cong (g a : QP) : Cong g a (pmod g a) := pmodAux_cong g (a.length + 1) a

end KRed

#print axioms KRed.canon_nil
#print axioms KRed.canon_eq
#print axioms KRed.cong_refl
#print axioms KRed.cong_of_ceq
#print axioms KRed.cong_symm
#print axioms KRed.cong_trans
#print axioms KRed.pshift_mul
#print axioms KRed.step_cong
#print axioms KRed.pmodAux_cong
#print axioms KRed.pmod_cong

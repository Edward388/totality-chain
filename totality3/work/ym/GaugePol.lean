/-
  ym/GaugePol — T45, CL1-b3 (Band0, region of BandP, step 47m-10q): fixing the gauge with a polynomial weight.
  W is a kernel ≥ 0 which does not change when one of its arguments is transformed (the kernel with the time links summed, ym/GaugeProj), s ≥ 0 a weight of the
  configurations, S(x) = Σ_h u(h) s(τ_h x) its mean over the orbit.
    geo      p = Σ_(j < J) (1 - S)^j gives S p = 1 - (1 - S)^J: **a polynomial of S which inverts S up to a small error where S ≥ c > 0**
    orb      Σ_x w s G = Σ_x w S G for G invariant along the orbits
    up low   **the powers of W with the weights w s p lie between κ^n and 1 times the powers with the weights w**, when κ ≤ S p ≤ 1
    loss     **a bound of the loss with the fixed gauge bounds the loss itself: tr_f(n)² ≤ R tr_f(2 n + 1) gives (κ^(n+1) tr(n))² ≤ R tr(2 n + 1)**
  Why: a sum which is exact on polynomials only is invariant on polynomials only, so the usual weight s / S cannot be used; s p is a polynomial if s is one.
  With s large near one section of the orbits the good points can be described by small coordinates.
  The invariance of the sums is asked for the functions used.  No such s is chosen here.  Lean 4 core only, no axioms.
-/
import ym.LossOrd
import ym.GaugeProj
import ym.MomSize

namespace GaugePol

open YMChain UVRec GaussSum CellLoss PathShift GroupMv PairCube CubeMono OrbitCell
open MomSize (pw)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-! ## the inverse as a polynomial -/

/-- 1 + z + … + z^(J-1) -/
def gs (z : R) : Nat → R
  | 0 => K.zero
  | J + 1 => K.add K.one (K.mul z (gs z J))

/-- **the geometric sum** -/
theorem geo (S : R) : ∀ J, K.mul S (gs K (K.add K.one (K.neg S)) J) = K.add K.one (K.neg (pw K (K.add K.one (K.neg S)) J))
  | 0 => by
    show K.mul S K.zero = K.add K.one (K.neg K.one)
    lib_ring
  | J + 1 => by
    show K.mul S (K.add K.one (K.mul (K.add K.one (K.neg S)) (gs K (K.add K.one (K.neg S)) J))) = K.add K.one (K.neg (K.mul (K.add K.one (K.neg S)) (pw K (K.add K.one (K.neg S)) J)))
    refine Eq.trans (b := K.add S (K.mul (K.add K.one (K.neg S)) (K.mul S (gs K (K.add K.one (K.neg S)) J)))) ?_ ?_
    · generalize gs K (K.add K.one (K.neg S)) J = x
      lib_ring
    · rw [geo S J]
      generalize pw K (K.add K.one (K.neg S)) J = x
      lib_ring

theorem gs_nn (h1 : O.le K.zero K.one) (z : R) (z0 : O.le K.zero z) : ∀ J, O.le K.zero (gs K z J)
  | 0 => O.le_refl _
  | J + 1 => nn_add K O _ _ h1 (O.mul_nonneg _ _ z0 (gs_nn h1 z z0 J))

theorem pw_nn (z : R) (h1 : O.le K.zero K.one) (z0 : O.le K.zero z) : ∀ J, O.le K.zero (pw K z J)
  | 0 => h1
  | J + 1 => O.mul_nonneg _ _ z0 (pw_nn z h1 z0 J)

/-! ## the weight -/

section
variable {A H : Type} (w : A → R) (l : List A) (u : H → R) (m : List H) (τ : H → A → A) (s : A → R)

/-- the mean of s over the orbit -/
def Sm (x : A) : R := I K u m (fun h => s (τ h x))

/-- the sum of s G does not see a transformation in s -/
def Iv (G : A → R) : Prop := ∀ h, I K w l (fun x => K.mul (s (τ h x)) (G x)) = I K w l (fun x => K.mul (s x) (G x))

/-- **the weight replaced by its mean** -/
theorem orb (U : sm K u m = K.one) (G : A → R) (h : Iv K w l τ s G) : I K w l (fun x => K.mul (s x) (G x)) = I K w l (fun x => K.mul (Sm K u m τ s x) (G x)) := by
  have e : ∀ x, K.mul (Sm K u m τ s x) (G x) = I K u m (fun h => K.mul (s (τ h x)) (G x)) := fun x => by
    refine (K.mul_comm _ _).trans ?_
    refine (I_c K u m (G x) (fun h => s (τ h x))).symm.trans ?_
    exact I_cg K u m _ _ (fun h => K.mul_comm _ _)
  rw [I_cg K w l _ _ e, ← sw2 K w l u m (fun h x => K.mul (s (τ h x)) (G x)), I_cg K u m _ _ h]
  generalize I K w l (fun x => K.mul (s x) (G x)) = c
  refine Eq.symm ((sm_cg K _ (fun h => K.mul c (u h)) (fun h => K.mul_comm _ _) m).trans ?_)
  rw [sm_sc, U, K.mul_comm, K.one_mul]

variable (p : A → R)

/-- the weights with the gauge fixed -/
def wf (x : A) : R := K.mul (w x) (K.mul (s x) (p x))

theorem I_wf (f : A → R) : I K (wf K w s p) l f = I K w l (fun x => K.mul (s x) (K.mul (p x) (f x))) :=
  sm_cg K _ _ (fun x => by
    show K.mul (K.mul (w x) (K.mul (s x) (p x))) (f x) = K.mul (w x) (K.mul (s x) (K.mul (p x) (f x)))
    generalize f x = y
    generalize w x = y1
    generalize s x = y2
    generalize p x = y3
    lib_ring) l

variable (w0 : ∀ x, O.le K.zero (w x)) (s0 : ∀ x, O.le K.zero (s x)) (p0 : ∀ x, O.le K.zero (p x)) (U : sm K u m = K.one)
  (κ : R) (κ0 : O.le K.zero κ) (hl : ∀ x, O.le κ (K.mul (Sm K u m τ s x) (p x))) (hu : ∀ x, O.le (K.mul (Sm K u m τ s x) (p x)) K.one)

include w0 U hu in
theorem one_up (F : A → R) (F0 : ∀ x, O.le K.zero (F x)) (h : Iv K w l τ s (fun x => K.mul (p x) (F x))) : O.le (I K (wf K w s p) l F) (I K w l F) := by
  rw [I_wf, orb K w l u m τ s U _ h]
  refine I_mo K O w l w0 _ _ (fun x => of_cert K O _ _ _ (O.mul_nonneg _ _ (to_sub K O _ _ (hu x)) (F0 x)) ?_)
  generalize Sm K u m τ s x = y1
  generalize F x = y2
  generalize p x = y3
  lib_ring

include w0 U hl in
theorem one_low (F : A → R) (F0 : ∀ x, O.le K.zero (F x)) (h : Iv K w l τ s (fun x => K.mul (p x) (F x))) : O.le (K.mul κ (I K w l F)) (I K (wf K w s p) l F) := by
  rw [I_wf, orb K w l u m τ s U _ h, ← I_c]
  refine I_mo K O w l w0 _ _ (fun x => of_cert K O _ _ _ (O.mul_nonneg _ _ (to_sub K O _ _ (hl x)) (F0 x)) ?_)
  generalize Sm K u m τ s x = y1
  generalize F x = y2
  generalize p x = y3
  lib_ring

variable (W : A → A → R) (W0 : ∀ x y, O.le K.zero (W x y))
  (iv : ∀ n x y, Iv K w l τ s (fun z => K.mul (p z) (K.mul (W x z) (pow K w W l n z y))))

theorem wf_nn (w0 : ∀ x, O.le K.zero (w x)) (s0 : ∀ x, O.le K.zero (s x)) (p0 : ∀ x, O.le K.zero (p x)) (x : A) : O.le K.zero (wf K w s p x) :=
  O.mul_nonneg _ _ (w0 x) (O.mul_nonneg _ _ (s0 x) (p0 x))

include w0 s0 p0 U hu W0 iv in
/-- **the powers with the fixed gauge, from above** -/
theorem up : ∀ n x y, O.le (pow K (wf K w s p) W l n x y) (pow K w W l n x y)
  | 0, _, _ => O.le_refl _
  | n + 1, x, y => by
    rw [PowSym.pow_s, PowSym.pow_s]
    refine O.le_trans _ _ _ (I_mo K O _ l (wf_nn K O w s p w0 s0 p0) _ (fun z => K.mul (W x z) (pow K w W l n z y)) (fun z =>
      of_cert K O _ _ _ (O.mul_nonneg _ _ (W0 x z) (to_sub K O _ _ (up n z y))) (by
        generalize W x z = y1
        generalize pow K (wf K w s p) W l n z y = y2
        generalize pow K w W l n z y = y3
        lib_ring))) ?_
    exact one_up K O w l u m τ s p w0 U hu _ (fun z => O.mul_nonneg _ _ (W0 x z) (PathShift.pow_nn K O w W l w0 W0 n z y)) (iv n x y)

include w0 s0 p0 U κ0 hl W0 iv in
/-- **and from below** -/
theorem low : ∀ n x y, O.le (K.mul (pw K κ n) (pow K w W l n x y)) (pow K (wf K w s p) W l n x y)
  | 0, x, y => R2aAbs.leq K O _ _ (K.one_mul _)
  | n + 1, x, y => by
    have a := one_low K O w l u m τ s p w0 U κ hl _ (fun z => O.mul_nonneg _ _ (W0 x z) (PathShift.pow_nn K O w W l w0 W0 n z y)) (iv n x y)
    have b : O.le (K.mul (pw K κ n) (I K (wf K w s p) l (fun z => K.mul (W x z) (pow K w W l n z y)))) (I K (wf K w s p) l (fun z => K.mul (W x z) (pow K (wf K w s p) W l n z y))) := by
      rw [← I_c]
      refine I_mo K O _ l (wf_nn K O w s p w0 s0 p0) _ _ (fun z => of_cert K O _ _ _ (O.mul_nonneg _ _ (W0 x z) (to_sub K O _ _ (low n z y))) ?_)
      generalize W x z = y1
      generalize pow K (wf K w s p) W l n z y = y2
      generalize pow K w W l n z y = y3
      generalize pw K κ n = y4
      lib_ring
    have q : O.le K.zero (pw K κ n) := by
      have h1 : O.le K.zero K.one := by
        cases O.le_total K.zero K.one with
        | inl h => exact h
        | inr h => exact O.le_trans _ _ _ (O.mul_nonneg _ _ (to_sub K O _ _ h) (to_sub K O _ _ h)) (R2aAbs.leq K O _ _ (by lib_ring))
      exact pw_nn K O κ h1 κ0 n
    refine O.le_trans _ _ _ ?_ b
    rw [PowSym.pow_s]
    refine of_cert K O _ _ _ (O.mul_nonneg _ _ q (to_sub K O _ _ a)) ?_
    show K.add _ (K.neg (K.mul (K.mul κ (pw K κ n)) _)) = _
    generalize I K w l (fun z => K.mul (W x z) (pow K w W l n z y)) = y1
    generalize I K (wf K w s p) l (fun z => K.mul (W x z) (pow K w W l n z y)) = y2
    generalize pw K κ n = y3
    lib_ring

/-- the closed paths -/
def Tr (w : A → R) (n : Nat) : R := I K w l (fun x => pow K w W l n x x)

include w0 s0 p0 U κ0 hl hu W0 iv in
/-- **the loss does not see the gauge fixing** -/
theorem loss (h1 : O.le K.zero K.one) (n : Nat) (id : ∀ n, Iv K w l τ s (fun x => K.mul (p x) (pow K w W l n x x))) (Rr : R) (R0 : O.le K.zero Rr)
    (H : O.le (K.mul (Tr K l W (wf K w s p) n) (Tr K l W (wf K w s p) n)) (K.mul Rr (Tr K l W (wf K w s p) (n + n + 1)))) :
    O.le (K.mul (K.mul (pw K κ (n + 1)) (Tr K l W w n)) (K.mul (pw K κ (n + 1)) (Tr K l W w n))) (K.mul Rr (Tr K l W w (n + n + 1))) := by
  have P := PathShift.pow_nn K O w W l w0 W0
  have f0 := wf_nn K O w s p w0 s0 p0
  have a : O.le (Tr K l W (wf K w s p) (n + n + 1)) (Tr K l W w (n + n + 1)) :=
    O.le_trans _ _ _ (I_mo K O _ l f0 _ _ (fun x => up K O w l u m τ s p w0 s0 p0 U hu W W0 iv (n + n + 1) x x)) (one_up K O w l u m τ s p w0 U hu _ (fun x => P _ x x) (id _))
  have q := pw_nn K O κ h1 κ0 n
  have b : O.le (K.mul (pw K κ (n + 1)) (Tr K l W w n)) (Tr K l W (wf K w s p) n) := by
    have c := one_low K O w l u m τ s p w0 U κ hl _ (fun x => P n x x) (id n)
    have d : O.le (K.mul (pw K κ n) (I K (wf K w s p) l (fun x => pow K w W l n x x))) (Tr K l W (wf K w s p) n) := by
      rw [← I_c]
      exact I_mo K O _ l f0 _ _ (fun x => low K O w l u m τ s p w0 s0 p0 U κ κ0 hl W W0 iv n x x)
    refine O.le_trans _ _ _ (of_cert K O _ _ _ (O.mul_nonneg _ _ q (to_sub K O _ _ c)) ?_) d
    show K.add _ (K.neg (K.mul (K.mul κ (pw K κ n)) (I K w l (fun x => pow K w W l n x x)))) = _
    generalize I K w l (fun x => pow K w W l n x x) = y1
    generalize I K (wf K w s p) l (fun x => pow K w W l n x x) = y2
    generalize pw K κ n = y3
    lib_ring
  have t0 : O.le K.zero (K.mul (pw K κ (n + 1)) (Tr K l W w n)) := O.mul_nonneg _ _ (O.mul_nonneg _ _ κ0 q) (I_nn K O w l w0 _ (fun x => P n x x))
  refine O.le_trans _ _ _ (TwGroup.mul2 K O _ _ _ _ t0 t0 b b) (O.le_trans _ _ _ H (of_cert K O _ _ _ (O.mul_nonneg _ _ R0 (to_sub K O _ _ a)) ?_))
  generalize Tr K l W (wf K w s p) (n + n + 1) = y1
  generalize Tr K l W w (n + n + 1) = y2
  lib_ring
end

end GaugePol
#print axioms GaugePol.geo
#print axioms GaugePol.gs_nn
#print axioms GaugePol.pw_nn
#print axioms GaugePol.orb
#print axioms GaugePol.I_wf
#print axioms GaugePol.one_up
#print axioms GaugePol.one_low
#print axioms GaugePol.wf_nn
#print axioms GaugePol.up
#print axioms GaugePol.low
#print axioms GaugePol.loss

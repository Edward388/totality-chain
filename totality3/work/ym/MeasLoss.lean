/-
  ym/MeasLoss — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, part 2): the loss of a kernel under a substitution of
  the points when the two weighted sums agree only up to a factor.  The Haar sum over the links and a Gaussian sum over coordinates have
  different densities, so the equality asked in ym/SubLoss cannot be expected between them.
    Nr f       Σ_B f∘φ ≤ Σ_A f ≤ σ Σ_B f∘φ
    lo, up     the powers of V∘φ on B are below the powers of V on A, and these are at most σ^n times larger
    los_ms     **Los R for V∘φ on B gives Los (σ^(2(n+1)) R) for V on A**
    los_mc     if moreover V∘φ is within the factor ρ of a product V₁ ⊗ V₂:  the loss of V is at most σ^(2(n+1)) ρ^(2(n+1)) R₁ R₂
  So a factor in the density costs as much as the same factor in the kernel.  No such σ and φ are given here for the links of a slice.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.SubLoss

namespace MeasLoss

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open YMChain (Pos)
open GaussSum CellLoss CubeMono PushProd ModeProd SubLoss
open HolMove (kk)

theorem ml (c x y : Q) (hc : ratO.le ratR.zero c) (h : ratO.le x y) : ratO.le (ratR.mul c x) (ratR.mul c y) :=
  of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ hc (to_sub ratR ratO _ _ h)) (by lib_ring)

theorem sqm (a b : Q) (a0 : ratO.le ratR.zero a) (h : ratO.le a b) : ratO.le (ratR.mul a a) (ratR.mul b b) := by
  have d := to_sub ratR ratO _ _ h
  exact of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ d (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ a0 a0) d)) (by lib_ring)

/-- σ^n -/
def sp (σ : Q) : Nat → Q
  | 0 => ratR.one
  | n + 1 => ratR.mul σ (sp σ n)
theorem sp_nn (σ : Q) (s0 : ratO.le ratR.zero σ) : ∀ n, ratO.le ratR.zero (sp σ n)
  | 0 => LimLe.one_pos.1
  | n + 1 => ratO.mul_nonneg _ _ s0 (sp_nn σ s0 n)

section
variable {A B : Type} (w : A → Q) (l : List A) (V : A → A → Q) (w' : B → Q) (l' : List B) (φ : B → A) (σ : Q)

/-- the two sums agree on f up to the factor σ -/
def Nr (f : A → Q) : Prop := ratO.le (I ratR w' l' (fun x => f (φ x))) (I ratR w l f) ∧ ratO.le (I ratR w l f) (ratR.mul σ (I ratR w' l' (fun x => f (φ x))))

/-- the functions for which this is used -/
structure Un (n : Nat) : Prop where
  st : ∀ k p q, k < n → Nr w l w' l' φ σ (fun z => ratR.mul (V p z) (pow ratR w V l k z q))
  di : Nr w l w' l' φ σ (fun p => pow ratR w V l n p p)
  sq : ∀ p, Nr w l w' l' φ σ (fun q => ratR.mul (pow ratR w V l n p q) (pow ratR w V l n p q))
  so : Nr w l w' l' φ σ (fun p => I ratR w l (fun q => ratR.mul (pow ratR w V l n p q) (pow ratR w V l n p q)))

variable (w0' : ∀ z, ratO.le ratR.zero (w' z)) (V0 : ∀ x y, ratO.le ratR.zero (V x y)) (s0 : ratO.le ratR.zero σ)

include w0' V0 in
/-- **from below** -/
theorem lo : ∀ n, (∀ k p q, k < n → Nr w l w' l' φ σ (fun z => ratR.mul (V p z) (pow ratR w V l k z q))) → ∀ x y : B,
    ratO.le (pow ratR w' (Vs V φ) l' n x y) (pow ratR w V l n (φ x) (φ y))
  | 0, _, _, _ => ratO.le_refl _
  | n + 1, h, x, y => by
    refine ratO.le_trans _ _ _ ?_ (h n (φ x) (φ y) (Nat.lt_succ_self n)).1
    exact I_mo ratR ratO w' l' w0' _ _ (fun z => ml _ _ _ (V0 _ _) (lo n (fun k p q hk => h k p q (Nat.lt_succ_of_lt hk)) z y))

include w0' V0 s0 in
/-- **from above** -/
theorem up : ∀ n, (∀ k p q, k < n → Nr w l w' l' φ σ (fun z => ratR.mul (V p z) (pow ratR w V l k z q))) → ∀ x y : B,
    ratO.le (pow ratR w V l n (φ x) (φ y)) (ratR.mul (sp σ n) (pow ratR w' (Vs V φ) l' n x y))
  | 0, _, x, y => R2aAbs.leq ratR ratO _ _ (ratR.one_mul (V (φ x) (φ y))).symm
  | n + 1, h, x, y => by
    refine ratO.le_trans _ _ _ (h n (φ x) (φ y) (Nat.lt_succ_self n)).2 ?_
    have i : ratO.le (I ratR w' l' (fun z => ratR.mul (V (φ x) (φ z)) (pow ratR w V l n (φ z) (φ y))))
        (ratR.mul (sp σ n) (I ratR w' l' (fun z => ratR.mul (Vs V φ x z) (pow ratR w' (Vs V φ) l' n z y)))) := by
      rw [← I_c]
      refine I_mo ratR ratO w' l' w0' _ _ (fun z => ?_)
      refine ratO.le_trans _ _ _ (ml _ _ _ (V0 _ _) (up n (fun k p q hk => h k p q (Nat.lt_succ_of_lt hk)) z y)) (R2aAbs.leq ratR ratO _ _ ?_)
      show ratR.mul (V (φ x) (φ z)) _ = ratR.mul _ (ratR.mul (V (φ x) (φ z)) _)
      generalize pow ratR w' (Vs V φ) l' n z y = a
      generalize V (φ x) (φ z) = b
      generalize sp σ n = c
      lib_ring
    refine ratO.le_trans _ _ _ (ml _ _ _ s0 i) (R2aAbs.leq ratR ratO _ _ ?_)
    exact (ratR.mul_assoc _ _ _).symm

include w0' V0 s0 in
theorem T_up (n : Nat) (u : Un w l V w' l' φ σ n) : ratO.le (T w l V n) (ratR.mul (ratR.mul σ (sp σ n)) (T w' l' (Vs V φ) n)) := by
  refine ratO.le_trans _ _ _ u.di.2 ?_
  have i : ratO.le (I ratR w' l' (fun x => pow ratR w V l n (φ x) (φ x))) (ratR.mul (sp σ n) (T w' l' (Vs V φ) n)) := by
    unfold ModeProd.T
    rw [← I_c]
    exact I_mo ratR ratO w' l' w0' _ _ (fun x => up w l V w' l' φ σ w0' V0 s0 n u.st x x)
  exact ratO.le_trans _ _ _ (ml _ _ _ s0 i) (R2aAbs.leq ratR ratO _ _ (ratR.mul_assoc _ _ _).symm)

include w0' V0 in
theorem S_lo (n : Nat) (u : Un w l V w' l' φ σ n) : ratO.le (S w' l' (Vs V φ) n) (S w l V n) := by
  refine ratO.le_trans _ _ _ ?_ u.so.1
  refine I_mo ratR ratO w' l' w0' _ _ (fun x => ?_)
  refine ratO.le_trans _ _ _ ?_ (u.sq (φ x)).1
  exact I_mo ratR ratO w' l' w0' _ _ (fun y => sqm _ _ (TruncGo.pow_nn w' l' w0' (Vs V φ) (fun _ _ => V0 _ _) n x y) (lo w l V w' l' φ σ w0' V0 n u.st x y))

include w0' V0 s0 in
/-- **the loss on A from the loss on B** -/
theorem los_ms (n : Nat) (u : Un w l V w' l' φ σ n) (t0 : ratO.le ratR.zero (T w l V n)) (R : Q) (h : Los w' l' (Vs V φ) n R) :
    Los w l V n (ratR.mul (ratR.mul (ratR.mul σ (sp σ n)) (ratR.mul σ (sp σ n))) R) := by
  have k0 := ratO.mul_nonneg _ _ s0 (sp_nn σ s0 n)
  have a := sqm _ _ t0 (T_up w l V w' l' φ σ w0' V0 s0 n u)
  have b := S_lo w l V w' l' φ σ w0' V0 n u
  have h2 := h.2
  refine ⟨ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ k0 k0) h.1, ?_⟩
  generalize T w l V n = x1 at a ⊢
  generalize S w l V n = x2 at b ⊢
  generalize T w' l' (Vs V φ) n = x3 at a h2
  generalize S w' l' (Vs V φ) n = x4 at b h2
  generalize ratR.mul σ (sp σ n) = k at a k0 ⊢
  have kk0 := ratO.mul_nonneg _ _ k0 k0
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ a) (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ kk0 (to_sub ratR ratO _ _ h2))
    (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ kk0 h.1) (to_sub ratR ratO _ _ b)))) ?_
  lib_ring
end

/-- **coordinates with a density, and a kernel close to a product** -/
theorem los_mc {A B₁ B₂ : Type} (w : A → Q) (l : List A) (V : A → A → Q)
    (w₁ : B₁ → Q) (l₁ : List B₁) (V₁ : B₁ → B₁ → Q) (w₂ : B₂ → Q) (l₂ : List B₂) (V₂ : B₂ → B₂ → Q) (φ : B₁ × B₂ → A) (σ : Q) (s0 : ratO.le ratR.zero σ)
    (n : Nat) (u : Un w l V (ww ratR w₁ w₂) (px l₂ l₁) φ σ n) (wA : ∀ z, ratO.le ratR.zero (w z)) (VA : ∀ x y, ratO.le ratR.zero (V x y))
    (w0 : ∀ z, ratO.le ratR.zero (w₁ z)) (w0' : ∀ z, ratO.le ratR.zero (w₂ z)) (V0 : ∀ x y, ratO.le ratR.zero (V₁ x y)) (V0' : ∀ x y, ratO.le ratR.zero (V₂ x y))
    (c ρ : Q) (hc : Pos ratR ratO c) (ρ0 : ratO.le ratR.zero ρ)
    (h1 : ∀ x y, ratO.le (rr ratR V₁ V₂ x y) (ratR.mul c (V (φ x) (φ y)))) (h2 : ∀ x y, ratO.le (ratR.mul c (V (φ x) (φ y))) (ratR.mul ρ (rr ratR V₁ V₂ x y)))
    (R₁ R₂ : Q) (h : Los w₁ l₁ V₁ n R₁) (h' : Los w₂ l₂ V₂ n R₂) :
    Los w l V n (ratR.mul (ratR.mul (ratR.mul σ (sp σ n)) (ratR.mul σ (sp σ n))) (ratR.mul (ratR.mul (kk ratR ρ n) (kk ratR ρ n)) (ratR.mul R₁ R₂))) :=
  los_ms w l V (ww ratR w₁ w₂) (px l₂ l₁) φ σ (fun z => ratO.mul_nonneg _ _ (w0 z.1) (w0' z.2)) VA s0 n u
    (I_nn ratR ratO w l wA _ (fun p => TruncGo.pow_nn w l wA V VA n p p)) _
    (los_near w₁ l₁ V₁ w₂ l₂ V₂ w0 w0' V0 V0' (Vs V φ) c ρ hc ρ0 h1 h2 n R₁ R₂ h h')

end MeasLoss
#print axioms MeasLoss.ml
#print axioms MeasLoss.sqm
#print axioms MeasLoss.sp_nn
#print axioms MeasLoss.lo
#print axioms MeasLoss.up
#print axioms MeasLoss.T_up
#print axioms MeasLoss.S_lo
#print axioms MeasLoss.los_ms
#print axioms MeasLoss.los_mc

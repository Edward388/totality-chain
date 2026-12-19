/-
  lib/GaugeMix.lean — T46 shared library: exact mixing for an arbitrary plaquette weight on an arbitrary finite group, and
  the gap for closed surfaces (lib/GaugeGenus, lib/GaugeCross).  No characters and no class functions.
    If w = e + u with a constant e, N = |G|, W = Σ w, U = Σ u, then W = N e + U and
    mix          N w^(*n)(x) + U^n = W^n + N u^(*n)(x)                          (n convolution factors, exact)
    surf_mix     N Z_g(w^(*n)) + N^(2g) U^n = N^(2g) W^n + N Z_g(u^(*n))        for g handles
    cross_mix    the same with N^k for k crosscaps
    mix_lo, mix_up      W^n ≤ N w^(*n)(x) + U^n  and  N w^(*n)(x) ≤ W^n + N U^n   for weights in Nat
    surf_lo, surf_up    the same for every closed orientable surface:  the relative error is at most N (U / W)^n
    mix_check    spot check
  The identities hold in any commutative semiring.  (The one-step inequality is YMChain.doeblin.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.GaugeCross
import lib.SemiTac

namespace LibGaugeMix
open LibSum LibSemi LibGS LibLegSum LibGroupConv LibGaugeGenus LibGaugeCross

section Semi
variable {R : Type} (K : CSemi R) {G : Type} (Gp : Grp G) (els : List G)

/-- n + 1 convolution factors. -/
def Pk (f : G → R) : Nat → G → R
  | 0 => f
  | n + 1 => fun x => conv K Gp els (Pk f n) f x

theorem sum_c (c : R) (l : List G) : sum K (fun _ => c) l = K.mul c (sum K (fun _ => K.one) l) := by
  rw [mul_sum]; exact sum_ext K _ _ (fun _ => by rw [K.mul_comm, K.one_mul]) l

section Haar
variable [DecidableEq G] (hall : ∀ z, OneHotK K els z)

include hall in
theorem sum_conv (f h : G → R) : sum K (conv K Gp els f h) els = K.mul (sum K f els) (sum K h els) := by
  show sum K (fun x => sum K (fun y => K.mul (f y) (h (Gp.mul (Gp.inv y) x))) els) els = _
  rw [sum_swap, sum_mul]
  exact sum_ext K _ _ (fun y => by rw [← mul_sum, haar_left K Gp els hall]) els

include hall in
theorem sum_Pk (f : G → R) : ∀ n, sum K (Pk K Gp els f n) els = ipw K (sum K f els) (n + 1)
  | 0 => (K.one_mul _).symm
  | n + 1 => (sum_conv K Gp els hall _ f).trans (congrArg (fun z => K.mul z (sum K f els)) (sum_Pk f n))

/-- The constant part of w^(*(n+1)). -/
def cn (e W U : R) : Nat → R
  | 0 => e
  | n + 1 => K.add (K.mul (cn e W U n) W) (K.mul e (ipw K U (n + 1)))

variable (w u : G → R) (e : R) (hw : ∀ x, w x = K.add e (u x))

include hw in
omit [DecidableEq G] in
theorem tot : sum K w els = K.add (K.mul e (sum K (fun _ => K.one) els)) (sum K u els) := by
  rw [sum_ext K _ _ hw els, sum_add, sum_c]

include hall hw in
/-- **A power of w is a constant plus the same power of u.** -/
theorem split (n : Nat) : ∀ x, Pk K Gp els w n x = K.add (cn K e (sum K w els) (sum K u els) n) (Pk K Gp els u n x) := by
  induction n with
  | zero => exact hw
  | succ n ih =>
    intro x
    show sum K (fun y => K.mul (Pk K Gp els w n y) (w (Gp.mul (Gp.inv y) x))) els = _
    rw [sum_ext K _ (fun y => K.add (K.mul (cn K e (sum K w els) (sum K u els) n) (w (Gp.mul (Gp.inv y) x)))
        (K.add (K.mul (Pk K Gp els u n y) e) (K.mul (Pk K Gp els u n y) (u (Gp.mul (Gp.inv y) x))))) (fun y => by
          rw [ih y, K.mul_comm (K.add _ _), K.distrib, K.mul_comm (w _), ← K.distrib, K.mul_comm (w _), hw (Gp.mul (Gp.inv y) x)]) els,
      sum_add, sum_add, ← mul_sum, ← sum_mul, sum_Pk K Gp els hall, K.mul_comm _ e, ← K.add_assoc]
    have r : sum K (fun y => w (Gp.mul (Gp.inv y) x)) els = sum K w els :=
      (haar_inv K Gp els hall (fun y => w (Gp.mul y x))).trans (haar_right K Gp els hall x w)
    rw [r]; rfl

theorem cn_id (N W U : R) (h : W = K.add (K.mul e N) U) : ∀ n, K.add (K.mul N (cn K e W U n)) (ipw K U (n + 1)) = ipw K W (n + 1)
  | 0 => by show K.add (K.mul N e) (K.mul K.one U) = K.mul K.one W; rw [K.one_mul, K.one_mul, h, K.mul_comm N e]
  | n + 1 => by
    show K.add (K.mul N (K.add (K.mul (cn K e W U n) W) (K.mul e (ipw K U (n + 1))))) (K.mul (ipw K U (n + 1)) U) = K.mul (ipw K W (n + 1)) W
    rw [← cn_id N W U h n]
    generalize cn K e W U n = c; generalize ipw K U (n + 1) = p
    rw [h]; lib_semi

include hall hw in
/-- **Exact mixing.** -/
theorem mix (n : Nat) (x : G) : K.add (K.mul (sum K (fun _ => K.one) els) (Pk K Gp els w n x)) (ipw K (sum K u els) (n + 1))
    = K.add (ipw K (sum K w els) (n + 1)) (K.mul (sum K (fun _ => K.one) els) (Pk K Gp els u n x)) := by
  rw [split K Gp els hall w u e hw n x, ← cn_id K e (sum K (fun _ => K.one) els) _ _ (tot K els w u e hw) n]
  generalize cn K e _ _ n = c; generalize ipw K _ (n + 1) = p; generalize Pk K Gp els u n x = q
  generalize sum K (fun _ => K.one) els = N
  rw [K.distrib, K.add_assoc, K.add_assoc, K.add_comm (K.mul N q) p]

end Haar

theorem S_add (f h : G → R) : ∀ g x, S K Gp els (fun y => K.add (f y) (h y)) g x = K.add (S K Gp els f g x) (S K Gp els h g x)
  | 0, _ => rfl
  | g + 1, _ => (sum_ext K _ _ (fun _ => (sum_ext K _ _ (fun _ => S_add f h g _) els).trans (sum_add K _ _ els)) els).trans (sum_add K _ _ els)

theorem S_const' (c : R) : ∀ g x, S K Gp els (fun _ => c) g x
    = K.mul c (ipw K (K.mul (sum K (fun _ => K.one) els) (sum K (fun _ => K.one) els)) g)
  | 0, _ => by show c = K.mul c K.one; rw [K.mul_comm, K.one_mul]
  | g + 1, x => by
    show sum K (fun a => sum K (fun b => S K Gp els (fun _ => c) g _) els) els = _
    rw [sum_ext K _ _ (fun _ => (sum_ext K _ _ (fun _ => S_const' c g _) els).trans (sum_c K _ els)) els, sum_c, K.mul_assoc, K.mul_assoc]; rfl

theorem Cr_add' (f h : G → R) : ∀ k x, Cr K Gp els (fun y => K.add (f y) (h y)) k x = K.add (Cr K Gp els f k x) (Cr K Gp els h k x)
  | 0, _ => rfl
  | k + 1, _ => (sum_ext K _ _ (fun _ => Cr_add' f h k _) els).trans (sum_add K _ _ els)

theorem Cr_const (c : R) : ∀ k x, Cr K Gp els (fun _ => c) k x = K.mul c (ipw K (sum K (fun _ => K.one) els) k)
  | 0, _ => by show c = K.mul c K.one; rw [K.mul_comm, K.one_mul]
  | k + 1, x => by
    show sum K (fun a => Cr K Gp els (fun _ => c) k _) els = _
    rw [sum_ext K _ _ (fun _ => Cr_const c k _) els, sum_c, K.mul_assoc]; rfl

variable [DecidableEq G] (hall : ∀ z, OneHotK K els z) (w u : G → R) (e : R) (hw : ∀ x, w x = K.add e (u x))

include hall hw in
/-- **Exact mixing on a closed surface with g handles.** -/
theorem surf_mix (g n : Nat) (x : G) :
    K.add (K.mul (sum K (fun _ => K.one) els) (S K Gp els (Pk K Gp els w n) g x))
        (K.mul (ipw K (K.mul (sum K (fun _ => K.one) els) (sum K (fun _ => K.one) els)) g) (ipw K (sum K u els) (n + 1)))
      = K.add (K.mul (ipw K (K.mul (sum K (fun _ => K.one) els) (sum K (fun _ => K.one) els)) g) (ipw K (sum K w els) (n + 1)))
          (K.mul (sum K (fun _ => K.one) els) (S K Gp els (Pk K Gp els u n) g x)) := by
  rw [S_congr K Gp els _ _ (split K Gp els hall w u e hw n) g, S_add, S_const',
    ← cn_id K e (sum K (fun _ => K.one) els) _ _ (tot K els w u e hw) n]
  generalize cn K e _ _ n = c; generalize ipw K _ (n + 1) = p; generalize S K Gp els _ g x = q
  generalize ipw K _ g = r; generalize sum K (fun _ => K.one) els = N
  lib_semi

include hall hw in
/-- **Exact mixing with k crosscaps.** -/
theorem cross_mix (k n : Nat) (x : G) :
    K.add (K.mul (sum K (fun _ => K.one) els) (Cr K Gp els (Pk K Gp els w n) k x))
        (K.mul (ipw K (sum K (fun _ => K.one) els) k) (ipw K (sum K u els) (n + 1)))
      = K.add (K.mul (ipw K (sum K (fun _ => K.one) els) k) (ipw K (sum K w els) (n + 1)))
          (K.mul (sum K (fun _ => K.one) els) (Cr K Gp els (Pk K Gp els u n) k x)) := by
  rw [Cr_congr K Gp els _ _ (split K Gp els hall w u e hw n) k, Cr_add', Cr_const,
    ← cn_id K e (sum K (fun _ => K.one) els) _ _ (tot K els w u e hw) n]
  generalize cn K e _ _ n = c; generalize ipw K _ (n + 1) = p; generalize Cr K Gp els _ k x = q
  generalize ipw K _ k = r; generalize sum K (fun _ => K.one) els = N
  lib_semi

end Semi

/-! ## Bounds in the natural numbers -/

section Nat
variable {G : Type} (Gp : Grp G) (els : List G)

theorem le_sum (f : G → Nat) (x : G) : ∀ l : List G, x ∈ l → f x ≤ sum natS f l
  | a :: l, h => by
    show f x ≤ f a + sum natS f l
    cases h with
    | head => exact Nat.le_add_right _ _
    | tail _ h => exact Nat.le_trans (le_sum f x l h) (Nat.le_add_left _ _)

theorem sum_le (f h : G → Nat) (e : ∀ x, f x ≤ h x) : ∀ l : List G, sum natS f l ≤ sum natS h l
  | [] => Nat.le_refl _
  | a :: l => Nat.add_le_add (e a) (sum_le f h e l)

theorem S_le (f h : G → Nat) (e : ∀ x, f x ≤ h x) : ∀ g x, S natS Gp els f g x ≤ S natS Gp els h g x
  | 0, x => e x
  | g + 1, _ => sum_le _ _ (fun _ => sum_le _ _ (fun _ => S_le f h e g _) els) els

variable [DecidableEq G] (hall : ∀ z, OneHotK natS els z) (mem : ∀ z, z ∈ els) (w u : G → Nat) (e : Nat) (hw : ∀ x, w x = e + u x)

include hall mem in
theorem Pk_le (n : Nat) (x : G) : Pk natS Gp els u n x ≤ ipw natS (sum natS u els) (n + 1) :=
  Nat.le_trans (le_sum _ x els (mem x)) (Nat.le_of_eq (sum_Pk natS Gp els hall u n))

include hall hw in
/-- **Lower bound.** -/
theorem mix_lo (n : Nat) (x : G) : ipw natS (sum natS w els) (n + 1)
    ≤ sum natS (fun _ => 1) els * Pk natS Gp els w n x + ipw natS (sum natS u els) (n + 1) :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (mix natS Gp els hall w u e hw n x).symm)

include hall mem hw in
/-- **Upper bound.** -/
theorem mix_up (n : Nat) (x : G) : sum natS (fun _ => 1) els * Pk natS Gp els w n x
    ≤ ipw natS (sum natS w els) (n + 1) + sum natS (fun _ => 1) els * ipw natS (sum natS u els) (n + 1) :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_of_eq (mix natS Gp els hall w u e hw n x))
    (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul (Nat.le_refl _) (Pk_le Gp els hall mem u n x))))

include hall hw in
/-- **Lower bound for g handles.** -/
theorem surf_lo (g n : Nat) (x : G) :
    ipw natS (sum natS (fun _ => 1) els * sum natS (fun _ => 1) els) g * ipw natS (sum natS w els) (n + 1)
      ≤ sum natS (fun _ => 1) els * S natS Gp els (Pk natS Gp els w n) g x
        + ipw natS (sum natS (fun _ => 1) els * sum natS (fun _ => 1) els) g * ipw natS (sum natS u els) (n + 1) :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (surf_mix natS Gp els hall w u e hw g n x).symm)

include hall mem hw in
/-- **Upper bound for g handles.** -/
theorem surf_up (g n : Nat) (x : G) : sum natS (fun _ => 1) els * S natS Gp els (Pk natS Gp els w n) g x
    ≤ ipw natS (sum natS (fun _ => 1) els * sum natS (fun _ => 1) els) g * ipw natS (sum natS w els) (n + 1)
      + sum natS (fun _ => 1) els * (ipw natS (sum natS u els) (n + 1) * ipw natS (sum natS (fun _ => 1) els * sum natS (fun _ => 1) els) g) :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_of_eq (surf_mix natS Gp els hall w u e hw g n x))
    (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul (Nat.le_refl _)
      (Nat.le_trans (S_le Gp els _ _ (Pk_le Gp els hall mem u n) g x) (Nat.le_of_eq (S_const' natS Gp els _ g x))))))

end Nat

/-- **Spot check in the group of order two: weights 5 = 2 + 3 and 2 = 2 + 0, three factors: 2 · 185 + 27 = 343 + 2 · 27.** -/
theorem mix_check : Pk natS two [true, false] (fun x => cond x 2 5) 2 false = 185 ∧ 2 * 185 + 3 ^ 3 = 7 ^ 3 + 2 * 3 ^ 3 := by decide

end LibGaugeMix

#print axioms LibGaugeMix.sum_c
#print axioms LibGaugeMix.sum_conv
#print axioms LibGaugeMix.sum_Pk
#print axioms LibGaugeMix.tot
#print axioms LibGaugeMix.split
#print axioms LibGaugeMix.cn_id
#print axioms LibGaugeMix.mix
#print axioms LibGaugeMix.S_add
#print axioms LibGaugeMix.S_const'
#print axioms LibGaugeMix.Cr_add'
#print axioms LibGaugeMix.Cr_const
#print axioms LibGaugeMix.surf_mix
#print axioms LibGaugeMix.cross_mix
#print axioms LibGaugeMix.le_sum
#print axioms LibGaugeMix.sum_le
#print axioms LibGaugeMix.S_le
#print axioms LibGaugeMix.Pk_le
#print axioms LibGaugeMix.mix_lo
#print axioms LibGaugeMix.mix_up
#print axioms LibGaugeMix.surf_lo
#print axioms LibGaugeMix.surf_up
#print axioms LibGaugeMix.mix_check

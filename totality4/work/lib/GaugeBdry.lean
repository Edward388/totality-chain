/-
  lib/GaugeBdry.lean — T46 shared library: surfaces with a boundary circle and Wilson loops on closed surfaces in
  two-dimensional finite gauge theory (lib/GaugeGenus).
    Zb g n x       partition function of genus g with n + 1 plaquettes and boundary holonomy x
    bdry           Zb g n x = |G|^n Σ_s d_s c_s^(n+1) λ_s^g χ_s(x),  λ_s = (|G| / d_s)²
    glue           Σ_y Zb g n y * Zb h m (y⁻¹ x) = Zb (g + h) (n + m + 1) x
    loop_bdry      Σ_x Zb g n x χ_s(x⁻¹) = |G|^n (|G| d_s c_s^(n+1) λ_s^g)
    loop_plaq, loop_handle    one more plaquette multiplies it by |G| c_s, one more handle by λ_s
    loop_closed    the loop χ_r separating a closed surface into (g, n) and (h, m):
                   |G|^n |G|^m |G| Σ_(s,t) d_s c_s^(n+1) λ_s^g d_t c_t^(m+1) λ_t^h N r s t
  Any commutative semiring. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.GaugeGenus

namespace LibGaugeBdry
open LibSum LibSemi LibGS LibLegSum LibRepOps LibGroupConv LibCharPlanch LibHeatGroup LibGauge2DFin LibGaugeGenus

variable {R : Type} (K : CSemi R) {G : Type} (Gp : Grp G) (els : List G)

theorem gp_add (n : Nat) : ∀ m, K.mul (gp K els n) (gp K els m) = gp K els (n + m)
  | 0 => by show K.mul (gp K els n) K.one = _; rw [K.mul_comm, K.one_mul]; rfl
  | m + 1 => by show K.mul (gp K els n) (K.mul (gp K els m) _) = K.mul (gp K els (n + m)) _; rw [← gp_add n m, K.mul_assoc]

theorem ipw_add (x : R) (g : Nat) : ∀ h, K.mul (ipw K x g) (ipw K x h) = ipw K x (g + h)
  | 0 => by show K.mul (ipw K x g) K.one = _; rw [K.mul_comm, K.one_mul]; rfl
  | h + 1 => by show K.mul (ipw K x g) (K.mul (ipw K x h) _) = K.mul (ipw K x (g + h)) _; rw [← ipw_add x g h, K.mul_assoc]

section Surface
variable {J : Type} [DecidableEq J] (lr : List J) (hlr : ∀ s, s ∈ lr → OneHotK K lr s)
  (χ : J → G → R) (d : J → R)
  (cc : ∀ s, s ∈ lr → ∀ r x, K.mul (d s) (conv K Gp els (χ r) (χ s) x)
      = K.mul (indK K (decide (r = s))) (K.mul (sum K (fun _ => K.one) els) (χ s x)))
  (av : ∀ s, s ∈ lr → ∀ a y, K.mul (d s) (sum K (fun b => χ s (Gp.mul (Gp.mul (Gp.mul b a) (Gp.inv b)) y)) els)
      = K.mul (sum K (fun _ => K.one) els) (K.mul (χ s a) (χ s y)))
  (iv : J → R) (hi : ∀ s, s ∈ lr → K.mul (iv s) (d s) = K.one)

omit [DecidableEq J] in
theorem cp_add (c : J → R) (s : J) (n : Nat) : ∀ m, K.mul (cp K c n s) (cp K c m s) = cp K c (n + m + 1) s
  | 0 => rfl
  | m + 1 => by
    show K.mul (cp K c n s) (K.mul (cp K c m s) (c s)) = K.mul (cp K c (n + m + 1) s) (c s)
    rw [← cp_add c s n m, K.mul_assoc]

/-- Weight of the representation s for genus g and n + 1 plaquettes. -/
def wb (c : J → R) (g n : Nat) (s : J) : R := K.mul (cp K c n s) (ipw K (lam K els iv s) g)

/-- Genus g, n + 1 plaquettes, boundary holonomy x. -/
def Zb (c : J → R) (g n : Nat) (x : G) : R := S K Gp els (P K Gp els lr χ d c n) g x

include hlr cc av hi in
/-- **Character expansion with boundary.** -/
theorem bdry (c : J → R) (g n : Nat) (x : G) :
    Zb K Gp els lr χ d c g n x = K.mul (gp K els n) (H K lr χ d (wb K els iv c g n) x) := by
  show S K Gp els _ g x = _
  rw [S_congr K Gp els _ _ (disk_pow K Gp els lr hlr χ d cc c n) g, S_smul, S_H K Gp els lr χ d cc av iv hi]
  exact congrArg (K.mul _) (sum_ext K _ _ (fun s => by
    show _ = K.mul (K.mul (d s) (K.mul (cp K c n s) (ipw K (lam K els iv s) g))) (χ s x)
    rw [K.mul_assoc, K.mul_assoc, K.mul_assoc]) lr)

include hlr cc av hi in
/-- **Gluing along a circle: genera and areas add.** -/
theorem glue (c : J → R) (g h n m : Nat) (x : G) :
    conv K Gp els (Zb K Gp els lr χ d c g n) (Zb K Gp els lr χ d c h m) x = Zb K Gp els lr χ d c (g + h) (n + m + 1) x := by
  have right : conv K Gp els (Zb K Gp els lr χ d c g n) (Zb K Gp els lr χ d c h m) x
      = K.mul (gp K els m) (conv K Gp els (Zb K Gp els lr χ d c g n) (H K lr χ d (wb K els iv c h m)) x) := by
    unfold conv
    rw [mul_sum]
    exact sum_ext K _ _ (fun y => by rw [bdry K Gp els lr hlr χ d cc av iv hi c h m, mul_left_comm']) els
  rw [right, conv_congr_left K Gp els _ _ _ (bdry K Gp els lr hlr χ d cc av iv hi c g n), conv_smul_left,
    heat_semigroup K Gp els lr hlr χ d cc, bdry K Gp els lr hlr χ d cc av iv hi]
  have hw : H K lr χ d (fun r => K.mul (wb K els iv c g n r) (wb K els iv c h m r)) x = H K lr χ d (wb K els iv c (g + h) (n + m + 1)) x :=
    sum_ext K _ _ (fun s => by
      refine congrArg (fun z => K.mul (K.mul (d s) z) (χ s x)) ?_
      show K.mul (K.mul _ _) (K.mul _ _) = K.mul _ _
      rw [← cp_add K c s n m, ← ipw_add K (lam K els iv s) g h, K.mul_assoc, K.mul_assoc]
      exact congrArg (K.mul _) (mul_left_comm' K _ _ _)) lr
  rw [hw]
  show _ = K.mul (K.mul (gp K els (n + m)) (sum K (fun _ => K.one) els)) _
  rw [← gp_add K els n m, K.mul_comm (gp K els n) (gp K els m), K.mul_assoc, K.mul_assoc]

include hlr cc av hi in
/-- **Wilson loop on the boundary.** -/
theorem loop_bdry (orth : ∀ r s, sum K (fun g => K.mul (χ r g) (χ s (Gp.inv g))) els
      = K.mul (sum K (fun _ => K.one) els) (indK K (decide (r = s))))
    (c : J → R) (g n : Nat) (s : J) (hs : s ∈ lr) :
    sum K (fun x => K.mul (Zb K Gp els lr χ d c g n x) (χ s (Gp.inv x))) els
      = K.mul (gp K els n) (K.mul (sum K (fun _ => K.one) els) (K.mul (d s) (wb K els iv c g n s))) := by
  rw [sum_ext K _ _ (fun x => by rw [bdry K Gp els lr hlr χ d cc av iv hi c g n x, K.mul_assoc]) els, ← mul_sum]
  exact congrArg (K.mul (gp K els n))
    (coeff_extract K Gp els lr χ orth (fun r => K.mul (d r) (wb K els iv c g n r)) s (hlr s hs))

include hlr cc av hi in
/-- **One more plaquette inside the loop: factor |G| c_s.** -/
theorem loop_plaq (orth : ∀ r s, sum K (fun g => K.mul (χ r g) (χ s (Gp.inv g))) els
      = K.mul (sum K (fun _ => K.one) els) (indK K (decide (r = s))))
    (c : J → R) (g n : Nat) (s : J) (hs : s ∈ lr) :
    sum K (fun x => K.mul (Zb K Gp els lr χ d c g (n + 1) x) (χ s (Gp.inv x))) els
      = K.mul (K.mul (sum K (fun _ => K.one) els) (c s)) (sum K (fun x => K.mul (Zb K Gp els lr χ d c g n x) (χ s (Gp.inv x))) els) := by
  rw [loop_bdry K Gp els lr hlr χ d cc av iv hi orth c g (n + 1) s hs, loop_bdry K Gp els lr hlr χ d cc av iv hi orth c g n s hs]
  show K.mul (K.mul (gp K els n) _) (K.mul _ (K.mul _ (K.mul (K.mul (cp K c n s) (c s)) _))) = K.mul _ (K.mul _ (K.mul _ (K.mul _ (K.mul (cp K c n s) _))))
  generalize gp K els n = a; generalize sum K (fun _ => K.one) els = N; generalize cp K c n s = b; generalize c s = e
  generalize ipw K (lam K els iv s) g = f; generalize d s = i
  rw [K.mul_assoc b e f, mul_left_comm' K b e f, mul_left_comm' K i e, mul_left_comm' K N e, K.mul_assoc, mul_left_comm' K N e,
    K.mul_assoc N e, mul_left_comm' K a e, mul_left_comm' K N e, mul_left_comm' K a N]

include hlr cc av hi in
/-- **One more handle inside the loop: factor λ_s.** -/
theorem loop_handle (orth : ∀ r s, sum K (fun g => K.mul (χ r g) (χ s (Gp.inv g))) els
      = K.mul (sum K (fun _ => K.one) els) (indK K (decide (r = s))))
    (c : J → R) (g n : Nat) (s : J) (hs : s ∈ lr) :
    sum K (fun x => K.mul (Zb K Gp els lr χ d c (g + 1) n x) (χ s (Gp.inv x))) els
      = K.mul (lam K els iv s) (sum K (fun x => K.mul (Zb K Gp els lr χ d c g n x) (χ s (Gp.inv x))) els) := by
  rw [loop_bdry K Gp els lr hlr χ d cc av iv hi orth c (g + 1) n s hs, loop_bdry K Gp els lr hlr χ d cc av iv hi orth c g n s hs]
  show K.mul _ (K.mul _ (K.mul _ (K.mul _ (K.mul (ipw K (lam K els iv s) g) (lam K els iv s))))) = K.mul _ (K.mul _ (K.mul _ (K.mul _ (K.mul _ _))))
  generalize gp K els n = a; generalize sum K (fun _ => K.one) els = N; generalize cp K c n s = b
  generalize lam K els iv s = e; generalize ipw K e g = f; generalize d s = i
  rw [K.mul_comm f e, mul_left_comm' K b e f, mul_left_comm' K i e, mul_left_comm' K N e, mul_left_comm' K a e]

include hlr cc av hi in
/-- **A Wilson loop cutting a closed surface into two pieces.** -/
theorem loop_closed (N : J → J → J → R)
    (tri : ∀ r s t, sum K (fun x => K.mul (K.mul (χ r x) (χ s x)) (χ t (Gp.inv x))) els = K.mul (sum K (fun _ => K.one) els) (N r s t))
    (c : J → R) (g h n m : Nat) (r : J) :
    sum K (fun x => K.mul (K.mul (χ r x) (Zb K Gp els lr χ d c g n x)) (Zb K Gp els lr χ d c h m (Gp.inv x))) els
      = K.mul (K.mul (gp K els n) (gp K els m)) (K.mul (sum K (fun _ => K.one) els)
          (sum K (fun s => sum K (fun t => K.mul (K.mul (K.mul (d s) (wb K els iv c g n s)) (K.mul (d t) (wb K els iv c h m t))) (N r s t)) lr) lr)) := by
  have pt : ∀ x, K.mul (K.mul (χ r x) (Zb K Gp els lr χ d c g n x)) (Zb K Gp els lr χ d c h m (Gp.inv x))
      = K.mul (K.mul (gp K els n) (gp K els m)) (sum K (fun s => sum K (fun t =>
          K.mul (K.mul (K.mul (d s) (wb K els iv c g n s)) (K.mul (d t) (wb K els iv c h m t))) (K.mul (K.mul (χ r x) (χ s x)) (χ t (Gp.inv x)))) lr) lr) := fun x => by
    rw [bdry K Gp els lr hlr χ d cc av iv hi c g n x, bdry K Gp els lr hlr χ d cc av iv hi c h m (Gp.inv x),
      mul_left_comm' K (χ r x), LibRepOps.mul4]
    refine congrArg (K.mul _) ?_
    unfold H
    rw [mul_sum K (χ r x) _ lr, sum_mul_sum]
    exact sum_ext K _ _ (fun s => sum_ext K _ _ (fun t => by
      rw [mul_left_comm' K (χ r x), LibRepOps.mul4]) lr) lr
  rw [sum_ext K _ _ pt els, ← mul_sum]
  refine congrArg (K.mul _) ?_
  rw [sum_swap, mul_sum K (sum K (fun _ => K.one) els) _ lr]
  refine sum_ext K _ _ (fun s => ?_) lr
  rw [sum_swap, mul_sum K (sum K (fun _ => K.one) els) _ lr]
  refine sum_ext K _ _ (fun t => ?_) lr
  rw [← mul_sum, tri, mul_left_comm']

end Surface

end LibGaugeBdry

#print axioms LibGaugeBdry.gp_add
#print axioms LibGaugeBdry.ipw_add
#print axioms LibGaugeBdry.cp_add
#print axioms LibGaugeBdry.bdry
#print axioms LibGaugeBdry.glue
#print axioms LibGaugeBdry.loop_bdry
#print axioms LibGaugeBdry.loop_plaq
#print axioms LibGaugeBdry.loop_handle
#print axioms LibGaugeBdry.loop_closed

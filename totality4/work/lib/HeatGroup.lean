/-
  lib/HeatGroup.lean — T46 shared library (G871–G874): heat kernel semigroup on a finite group (character expansion).

  χ_r (r ∈ lr) characters, d_r dimensions, orthogonality hypothesis cc: d_s·(χ_r * χ_s) = |G|·δ_rs·χ_s (the form of LibCharConv's conclusion).
    conv_lin_right      f * (Σ_s b_s h_s) = Σ_s b_s (f * h_s)
    conv_congr_left, conv_smul_left
    H c = Σ_r d_r c_r χ_r                 (heat kernel: c_r = e^{−tC_r})
    heat_semigroup      H(c) * H(c') = |G|·H(cc')
    heat_block4         ((H(c)*H(c))*H(c))*H(c) = |G|³·H(c⁴)       (2×2 block: t ↦ 4t, finite group version of agent3 ym/HeatDec)
    heat_class, heat_comm   if χ_r are class functions then so is H(c), hence H(c) * f = f * H(c)
  Any commutative semiring. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CharPlanch

namespace LibHeatGroup
open LibSum LibSemi LibGS LibLegSum LibGroupConv LibCharPlanch

variable {R : Type} (K : CSemi R) {G : Type} (Gp : Grp G) (els : List G)

section Lin
variable {J : Type} (ls : List J)

theorem conv_lin_right (f : G → R) (b : J → R) (h : J → G → R) (x : G) :
    conv K Gp els f (fun g => sum K (fun s => K.mul (b s) (h s g)) ls) x
      = sum K (fun s => K.mul (b s) (conv K Gp els f (h s) x)) ls := by
  unfold conv
  have e : ∀ y, K.mul (f y) (sum K (fun s => K.mul (b s) (h s (Gp.mul (Gp.inv y) x))) ls)
      = sum K (fun s => K.mul (b s) (K.mul (f y) (h s (Gp.mul (Gp.inv y) x)))) ls := by
    intro y
    rw [mul_sum]
    exact sum_ext K _ _ (fun s => by rw [← K.mul_assoc, K.mul_comm (f y), K.mul_assoc]) ls
  rw [sum_ext K _ _ e els, sum_swap]
  exact sum_ext K _ _ (fun s => (mul_sum K (b s) _ els).symm) ls

end Lin

theorem conv_congr_left (f f' h : G → R) (hf : ∀ y, f y = f' y) (x : G) :
    conv K Gp els f h x = conv K Gp els f' h x :=
  sum_ext K _ _ (fun y => by rw [hf]) els

theorem conv_smul_left (a : R) (f h : G → R) (x : G) :
    conv K Gp els (fun y => K.mul a (f y)) h x = K.mul a (conv K Gp els f h x) := by
  unfold conv
  rw [mul_sum]
  exact sum_ext K _ _ (fun y => K.mul_assoc _ _ _) els

theorem rearr (d c c' C G' X : R) (hC : K.mul d C = K.mul G' (K.mul (K.mul d c) X)) :
    K.mul (K.mul d c') C = K.mul G' (K.mul (K.mul d (K.mul c c')) X) :=
  calc K.mul (K.mul d c') C = K.mul c' (K.mul d C) := by rw [K.mul_comm d c', K.mul_assoc]
    _ = K.mul c' (K.mul G' (K.mul (K.mul d c) X)) := by rw [hC]
    _ = K.mul G' (K.mul c' (K.mul (K.mul d c) X)) := by rw [← K.mul_assoc, K.mul_comm c' G', K.mul_assoc]
    _ = K.mul G' (K.mul (K.mul d (K.mul c c')) X) := by
      rw [← K.mul_assoc c', K.mul_comm c' (K.mul d c), K.mul_assoc d c c']

section Heat
variable {J : Type} [DecidableEq J] (lr : List J) (hlr : ∀ s, s ∈ lr → OneHotK K lr s)
  (χ : J → G → R) (d : J → R)
  (cc : ∀ s, s ∈ lr → ∀ r x, K.mul (d s) (conv K Gp els (χ r) (χ s) x)
      = K.mul (indK K (decide (r = s))) (K.mul (sum K (fun _ => K.one) els) (χ s x)))

/-- Heat-kernel-type character expansion. -/
def H (c : J → R) (g : G) : R := sum K (fun r => K.mul (K.mul (d r) (c r)) (χ r g)) lr

include hlr cc in
/-- **Heat kernel semigroup.** H(c) * H(c') = |G|·H(cc'). -/
theorem heat_semigroup (c c' : J → R) (x : G) :
    conv K Gp els (H K lr χ d c) (H K lr χ d c') x
      = K.mul (sum K (fun _ => K.one) els) (H K lr χ d (fun r => K.mul (c r) (c' r)) x) := by
  show conv K Gp els (H K lr χ d c) (fun g => sum K (fun s => K.mul (K.mul (d s) (c' s)) (χ s g)) lr) x = _
  rw [conv_lin_right]
  unfold H
  rw [mul_sum]
  refine sum_ext_mem K _ _ lr (fun s hs => ?_)
  have h1 := conv_expand K Gp els lr χ (fun r => K.mul (d r) (c r)) s (hlr s hs) (d s) (cc s hs) x
  exact rearr K (d s) (c s) (c' s) _ _ (χ s x) h1

include hlr cc in
/-- **2×2 block.** ((H(c)*H(c))*H(c))*H(c) = |G|³·H(c⁴). -/
theorem heat_block4 (c : J → R) (x : G) :
    conv K Gp els (conv K Gp els (conv K Gp els (H K lr χ d c) (H K lr χ d c)) (H K lr χ d c)) (H K lr χ d c) x
      = K.mul (sum K (fun _ => K.one) els) (K.mul (sum K (fun _ => K.one) els) (K.mul (sum K (fun _ => K.one) els)
          (H K lr χ d (fun r => K.mul (K.mul (K.mul (c r) (c r)) (c r)) (c r)) x))) := by
  have s2 := heat_semigroup K Gp els lr hlr χ d cc c c
  have s3 : ∀ y, conv K Gp els (conv K Gp els (H K lr χ d c) (H K lr χ d c)) (H K lr χ d c) y
      = K.mul (sum K (fun _ => K.one) els) (K.mul (sum K (fun _ => K.one) els)
          (H K lr χ d (fun r => K.mul (K.mul (c r) (c r)) (c r)) y)) := by
    intro y
    rw [conv_congr_left K Gp els _ _ _ s2, conv_smul_left,
      heat_semigroup K Gp els lr hlr χ d cc (fun r => K.mul (c r) (c r)) c]
  rw [conv_congr_left K Gp els _ _ _ s3, conv_smul_left, conv_smul_left,
    heat_semigroup K Gp els lr hlr χ d cc (fun r => K.mul (K.mul (c r) (c r)) (c r)) c]

omit [DecidableEq J] in
/-- Class function. -/
theorem heat_class (hχ : ∀ r x y, χ r (Gp.mul (Gp.mul y x) (Gp.inv y)) = χ r x) (c : J → R) (x y : G) :
    H K lr χ d c (Gp.mul (Gp.mul y x) (Gp.inv y)) = H K lr χ d c x :=
  sum_ext K _ _ (fun r => by rw [hχ]) lr

omit [DecidableEq J] in
/-- **The heat kernel commutes with every function under convolution.** -/
theorem heat_comm [DecidableEq G] (hall : ∀ z, OneHotK K els z)
    (hχ : ∀ r x y, χ r (Gp.mul (Gp.mul y x) (Gp.inv y)) = χ r x) (c : J → R) (f : G → R) (x : G) :
    conv K Gp els (H K lr χ d c) f x = conv K Gp els f (H K lr χ d c) x :=
  conv_comm_class K Gp els hall _ f (heat_class K Gp lr χ d hχ c) x

end Heat

end LibHeatGroup

#print axioms LibHeatGroup.conv_lin_right
#print axioms LibHeatGroup.conv_congr_left
#print axioms LibHeatGroup.conv_smul_left
#print axioms LibHeatGroup.rearr
#print axioms LibHeatGroup.heat_semigroup
#print axioms LibHeatGroup.heat_block4
#print axioms LibHeatGroup.heat_class
#print axioms LibHeatGroup.heat_comm

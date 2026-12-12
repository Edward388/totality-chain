/-
  lib/MKScale.lean — T46 shared library (G908): scaling law for one finite-group MK step.

    conv_smul_right     f * (a·h) = a·(f * h)
    p4_scale            p4(s·w) = ((ss)(ss))·p4(w)
    dec4_scale          dec4(q·w) = (((qq)q)q)·dec4(w)
    mk_scale            dec4(p4(s·w)) = s¹⁶·dec4(p4(w))   (q = s⁴) — normalization (dividing by w(1) = 1) commutes with the MK step
  Any commutative semiring. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.MKFinite

namespace LibMKScale
open LibSum LibSemi LibGS LibGroupConv LibHeatGroup LibRepOps LibMKFinite

variable {R : Type} (K : CSemi R) {G : Type} (Gp : Grp G) (els : List G)

theorem conv_smul_right (a : R) (f h : G → R) (x : G) :
    conv K Gp els f (fun y => K.mul a (h y)) x = K.mul a (conv K Gp els f h x) := by
  unfold conv
  rw [mul_sum]
  exact sum_ext K _ _ (fun y => by rw [← K.mul_assoc, K.mul_comm (f y) a, K.mul_assoc]) els

theorem p4_scale (s : R) (w : G → R) (g : G) :
    p4 K (fun y => K.mul s (w y)) g = K.mul (K.mul (K.mul s s) (K.mul s s)) (p4 K w g) := by
  show K.mul (K.mul (K.mul s (w g)) (K.mul s (w g))) (K.mul (K.mul s (w g)) (K.mul s (w g))) = _
  rw [mul4 K s (w g) s (w g), mul4 K (K.mul s s) (K.mul (w g) (w g)) (K.mul s s) (K.mul (w g) (w g))]
  rfl

theorem conv_scale2 (a b : R) (f h : G → R) (x : G) :
    conv K Gp els (fun y => K.mul a (f y)) (fun y => K.mul b (h y)) x = K.mul (K.mul a b) (conv K Gp els f h x) := by
  rw [conv_smul_left, conv_smul_right, ← K.mul_assoc]

theorem dec4_scale (q : R) (w : G → R) (x : G) :
    dec4 K Gp els (fun y => K.mul q (w y)) x = K.mul (K.mul (K.mul (K.mul q q) q) q) (dec4 K Gp els w x) := by
  unfold dec4
  rw [conv_congr2 K Gp els _ (fun y => K.mul (K.mul (K.mul q q) q) (conv K Gp els (fun z => conv K Gp els w w z) w y)) _ _
    (fun y => by
      rw [conv_congr2 K Gp els _ (fun z => K.mul (K.mul q q) (conv K Gp els w w z)) _ _
        (fun z => conv_scale2 K Gp els q q w w z) (fun _ => rfl) y]
      exact conv_scale2 K Gp els (K.mul q q) q _ w y) (fun _ => rfl) x]
  exact conv_scale2 K Gp els _ q _ w x

/-- **MK scaling law.** -/
theorem mk_scale (s : R) (w : G → R) (x : G) :
    dec4 K Gp els (p4 K (fun y => K.mul s (w y))) x
      = K.mul (let q := K.mul (K.mul s s) (K.mul s s); K.mul (K.mul (K.mul q q) q) q) (dec4 K Gp els (p4 K w) x) := by
  rw [dec4_congr K Gp els _ _ (p4_scale K s w)]
  exact dec4_scale K Gp els _ (p4 K w) x

end LibMKScale

#print axioms LibMKScale.conv_smul_right
#print axioms LibMKScale.p4_scale
#print axioms LibMKScale.conv_scale2
#print axioms LibMKScale.dec4_scale
#print axioms LibMKScale.mk_scale

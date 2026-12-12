/-
  lib/MKFinite.lean — T46 shared library (G906–G907): one Migdal–Kadanoff step for a finite gauge group (2D, blocks of length 2).

  Weight w = H(c) = Σ_r d_r c_r χ_r (LibHeatGroup), fusion χ_rχ_s = Σ_t N_rs^t χ_t (LibCharFusion).
    bond moving  w ↦ w⁴ (pointwise fourth power)        decimation  w ↦ ((w*w)*w)*w (gluing four plaquettes)
    pow4_heat     w⁴ = H(c′)   (d_r c′_r = b_r, b = pc(pc a a)(pc a a), a_r = d_r c_r)
    mk_step       decimation(w⁴) = |G|³·H(c′⁴)       — exact finite-group version of agent3 MigdalCone/HeatDec
    mk_nonneg     d, c, N ≥ 0 ⇒ b_r ≥ 0
  Any commutative semiring. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CharFusion
import lib.HeatGroup

namespace LibMKFinite
open LibSum LibSemi LibGS LibLegSum LibGroupConv LibHeatGroup LibCharFusion

variable {R : Type} (K : CSemi R) {G : Type} (Gp : Grp G) (els : List G)

theorem conv_congr2 (f f' h h' : G → R) (hf : ∀ y, f y = f' y) (hh : ∀ y, h y = h' y) (x : G) :
    conv K Gp els f h x = conv K Gp els f' h' x :=
  sum_ext K _ _ (fun y => by rw [hf, hh]) els

/-- Gluing four plaquettes. -/
def dec4 (w : G → R) (x : G) : R :=
  conv K Gp els (fun y => conv K Gp els (fun z => conv K Gp els w w z) w y) w x

theorem dec4_congr (w w' : G → R) (h : ∀ y, w y = w' y) (x : G) : dec4 K Gp els w x = dec4 K Gp els w' x :=
  conv_congr2 K Gp els _ _ _ _ (fun y => conv_congr2 K Gp els _ _ _ _
    (fun z => conv_congr2 K Gp els _ _ _ _ h h z) h y) h x

/-- Pointwise fourth power. -/
def p4 (w : G → R) (g : G) : R := K.mul (K.mul (w g) (w g)) (K.mul (w g) (w g))

variable {J : Type} [DecidableEq J] (lr : List J) (hlr : ∀ s, s ∈ lr → OneHotK K lr s)
  (χ : J → G → R) (d : J → R) (N : J → J → J → R)
  (hN : ∀ r s g, K.mul (χ r g) (χ s g) = sum K (fun t => K.mul (N r s t) (χ t g)) lr)
  (cc : ∀ s, s ∈ lr → ∀ r x, K.mul (d s) (conv K Gp els (χ r) (χ s) x)
      = K.mul (indK K (decide (r = s))) (K.mul (sum K (fun _ => K.one) els) (χ s x)))

/-- Coefficients b after bond moving. -/
def bcoef (c : J → R) : J → R :=
  pc K lr N (pc K lr N (fun r => K.mul (d r) (c r)) (fun r => K.mul (d r) (c r)))
    (pc K lr N (fun r => K.mul (d r) (c r)) (fun r => K.mul (d r) (c r)))

omit [DecidableEq J] in
include hN in
/-- **Bond moving: heat-kernel form maps to heat-kernel form.** -/
theorem pow4_heat (c c' : J → R) (hc' : ∀ r, K.mul (d r) (c' r) = bcoef K lr d N c r) (g : G) :
    p4 K (H K lr χ d c) g = H K lr χ d c' g := by
  show K.mul (K.mul (ex K lr χ _ g) (ex K lr χ _ g)) (K.mul (ex K lr χ _ g) (ex K lr χ _ g)) = _
  rw [pow4_expand K lr χ N hN]
  exact sum_ext K _ _ (fun r => congrArg (fun z => K.mul z (χ r g)) (hc' r).symm) lr

include hlr hN cc in
/-- **One MK step for a finite group.** decimation(H(c)⁴) = |G|³·H(c′⁴). -/
theorem mk_step (c c' : J → R) (hc' : ∀ r, K.mul (d r) (c' r) = bcoef K lr d N c r) (x : G) :
    dec4 K Gp els (p4 K (H K lr χ d c)) x
      = K.mul (sum K (fun _ => K.one) els) (K.mul (sum K (fun _ => K.one) els) (K.mul (sum K (fun _ => K.one) els)
          (H K lr χ d (fun r => K.mul (K.mul (K.mul (c' r) (c' r)) (c' r)) (c' r)) x))) := by
  rw [dec4_congr K Gp els _ _ (pow4_heat K lr χ d N hN c c' hc')]
  exact heat_block4 K Gp els lr hlr χ d cc c' x

omit [DecidableEq J] in
/-- **Positivity.** d, c, N ≥ 0 ⇒ bond-moving coefficients b ≥ 0. -/
theorem mk_nonneg (Q : NN K) (c : J → R) (hd : ∀ r, Q.P (d r)) (hc : ∀ r, Q.P (c r)) (hNn : ∀ r s t, Q.P (N r s t))
    (t : J) : Q.P (bcoef K lr d N c t) :=
  pow4_nonneg K lr N Q _ (fun r => Q.mul _ _ (hd r) (hc r)) hNn t

end LibMKFinite

#print axioms LibMKFinite.conv_congr2
#print axioms LibMKFinite.dec4_congr
#print axioms LibMKFinite.pow4_heat
#print axioms LibMKFinite.mk_step
#print axioms LibMKFinite.mk_nonneg

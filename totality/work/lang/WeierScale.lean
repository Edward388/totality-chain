/-
  lang/WeierScale — LGL Shimura step, piece E10 (the discriminant has weight 12). Under x ↦ u^2 x, y ↦ u^3 y the
  coefficients of y^2 = x^3 + a_2 x^2 + a_4 x + a_6 become u^2 a_2, u^4 a_4, u^6 a_6, and
      dcubH(h, w; u^2 a_2, u^4 a_4, u^6 a_6) = u^12 dcubH(h, w; a_2, a_4, a_6)   for all h, w     (dcubH_scale)
      Δ(u^2 a_2, u^4 a_4, u^6 a_6) = u^12 Δ(a_2, a_4, a_6)                                         (disc_scale)
  (the numerals are kept as atoms, so the identity is homogeneous of degree 12 with no numeral to expand). With c_4 of
  weight 4 (lang/WeierC4.c4_scale) this makes j = c_4^3 / Δ invariant under scaling.
    u2, u4, u6, u12, dcubH_scale, dcub_scale, disc_scale
  Lean 4 core plus lang/WeierTrans; proofs by hand (lib_ring), no axioms.
-/
import lang.WeierTrans

namespace WeierScale

open DetChain LibRing WeierC4 WeierTrans

section
variable {R : Type} (K : CRing R)

def u2 (u : R) : R := K.mul u u
def u4 (u : R) : R := K.mul (u2 K u) (u2 K u)
def u6 (u : R) : R := K.mul (u4 K u) (u2 K u)
def u12 (u : R) : R := K.mul (u6 K u) (u6 K u)

theorem dcubH_scale (h w u a2 a4 a6 : R) :
    dcubH K h w (K.mul (u2 K u) a2) (K.mul (u4 K u) a4) (K.mul (u6 K u) a6) = K.mul (u12 K u) (dcubH K h w a2 a4 a6) := by
  unfold dcubH u12 u6 u4 u2
  lib_ring

theorem dcub_scale (u a2 a4 a6 : R) :
    dcub K (K.mul (u2 K u) a2) (K.mul (u4 K u) a4) (K.mul (u6 K u) a6) = K.mul (u12 K u) (dcub K a2 a4 a6) :=
  dcubH_scale K (three K) (two K) u a2 a4 a6

/-- **Δ has weight 12.** -/
theorem disc_scale (u a2 a4 a6 : R) :
    discG K (K.mul (u2 K u) a2) (K.mul (u4 K u) a4) (K.mul (u6 K u) a6) = K.mul (u12 K u) (discG K a2 a4 a6) := by
  show K.mul (K.mul (K.mul (two K) (two K)) (K.mul (two K) (two K))) (dcub K (K.mul (u2 K u) a2) (K.mul (u4 K u) a4) (K.mul (u6 K u) a6))
    = K.mul (u12 K u) (K.mul (K.mul (K.mul (two K) (two K)) (K.mul (two K) (two K))) (dcub K a2 a4 a6))
  rw [dcub_scale K u a2 a4 a6]
  lib_ring

end

end WeierScale

#print axioms WeierScale.u2
#print axioms WeierScale.u4
#print axioms WeierScale.u6
#print axioms WeierScale.u12
#print axioms WeierScale.dcubH_scale
#print axioms WeierScale.dcub_scale
#print axioms WeierScale.disc_scale

/-
  lang/WeierJ — LGL Shimura step, piece E10 (the j-invariant is invariant under changes of coordinates). For
  y^2 = x^3 + a_2 x^2 + a_4 x + a_6 with c_4 (lang/WeierC4.c4G) and Δ (lang/WeierTrans.discG), j = c_4^3 / Δ; without
  division the statement is the cross-multiplied identity
      c_4(a')^3 Δ(a) = c_4(a)^3 Δ(a')
  for a' = a translated by x ↦ x + r (jcross_trans) and for a' = a scaled by x ↦ u^2 x (jcross_scale: c_4 has weight 4,
  Δ weight 12, so both sides pick up u^12). Hence j(a') = j(a) whenever Δ is invertible (j_trans, j_scale, with j given
  by an inverse of Δ).
    cube, jcross_trans, jcross_scale, jval, j_trans, j_scale
  Lean 4 core plus lang/WeierScale; proofs by hand (lib_ring), no axioms.
-/
import lang.WeierScale

namespace WeierJ

open DetChain LibRing WeierC4 WeierTrans WeierScale

section
variable {R : Type} (K : CRing R)

def cube (x : R) : R := K.mul x (K.mul x x)

theorem jcross_trans (r a2 a4 a6 : R) :
    K.mul (cube K (c4G K (trA2 K r a2) (trA4 K r a2 a4))) (discG K a2 a4 a6)
      = K.mul (cube K (c4G K a2 a4)) (discG K (trA2 K r a2) (trA4 K r a2 a4) (trA6 K r a2 a4 a6)) := by
  rw [c4_trans K r a2 a4, disc_trans K r a2 a4 a6]

theorem jcross_scale (u a2 a4 a6 : R) :
    K.mul (cube K (c4G K (K.mul (u2 K u) a2) (K.mul (u4 K u) a4))) (discG K a2 a4 a6)
      = K.mul (cube K (c4G K a2 a4)) (discG K (K.mul (u2 K u) a2) (K.mul (u4 K u) a4) (K.mul (u6 K u) a6)) := by
  have hc : c4G K (K.mul (u2 K u) a2) (K.mul (u4 K u) a4) = K.mul (u4 K u) (c4G K a2 a4) := c4_scale K u a2 a4
  rw [hc, disc_scale K u a2 a4 a6]
  unfold cube u12 u6 u4 u2
  lib_ring

/-- j = c_4^3 · e with e an inverse of Δ. -/
def jval (a2 a4 e : R) : R := K.mul (cube K (c4G K a2 a4)) e

/-- **j is invariant under x ↦ x + r** (e, e' inverses of Δ(a), Δ(a')). -/
theorem j_trans (r a2 a4 a6 e e' : R) (he : K.mul e (discG K a2 a4 a6) = K.one)
    (he' : K.mul e' (discG K (trA2 K r a2) (trA4 K r a2 a4) (trA6 K r a2 a4 a6)) = K.one) :
    jval K (trA2 K r a2) (trA4 K r a2 a4) e' = jval K a2 a4 e := by
  unfold jval
  have x := jcross_trans K r a2 a4 a6
  have h2 : K.mul (cube K (c4G K (trA2 K r a2) (trA4 K r a2 a4))) e'
      = K.mul (K.mul (K.mul (cube K (c4G K (trA2 K r a2) (trA4 K r a2 a4))) (discG K a2 a4 a6)) e) e' := by
    have h0 : K.mul (K.mul (K.mul (cube K (c4G K (trA2 K r a2) (trA4 K r a2 a4))) (discG K a2 a4 a6)) e) e'
        = K.mul (K.mul (cube K (c4G K (trA2 K r a2) (trA4 K r a2 a4))) e') (K.mul e (discG K a2 a4 a6)) := by lib_ring
    rw [h0, he]
    lib_ring
  rw [h2, x]
  have h3 : K.mul (K.mul (K.mul (cube K (c4G K a2 a4)) (discG K (trA2 K r a2) (trA4 K r a2 a4) (trA6 K r a2 a4 a6))) e) e'
      = K.mul (K.mul (cube K (c4G K a2 a4)) e) (K.mul e' (discG K (trA2 K r a2) (trA4 K r a2 a4) (trA6 K r a2 a4 a6))) := by lib_ring
  rw [h3, he']
  lib_ring

/-- **j is invariant under x ↦ u^2 x.** -/
theorem j_scale (u a2 a4 a6 e e' : R) (he : K.mul e (discG K a2 a4 a6) = K.one)
    (he' : K.mul e' (discG K (K.mul (u2 K u) a2) (K.mul (u4 K u) a4) (K.mul (u6 K u) a6)) = K.one) :
    jval K (K.mul (u2 K u) a2) (K.mul (u4 K u) a4) e' = jval K a2 a4 e := by
  unfold jval
  have x := jcross_scale K u a2 a4 a6
  have h2 : K.mul (cube K (c4G K (K.mul (u2 K u) a2) (K.mul (u4 K u) a4))) e'
      = K.mul (K.mul (K.mul (cube K (c4G K (K.mul (u2 K u) a2) (K.mul (u4 K u) a4))) (discG K a2 a4 a6)) e) e' := by
    have h0 : K.mul (K.mul (K.mul (cube K (c4G K (K.mul (u2 K u) a2) (K.mul (u4 K u) a4))) (discG K a2 a4 a6)) e) e'
        = K.mul (K.mul (cube K (c4G K (K.mul (u2 K u) a2) (K.mul (u4 K u) a4))) e') (K.mul e (discG K a2 a4 a6)) := by lib_ring
    rw [h0, he]
    lib_ring
  rw [h2, x]
  have h3 : K.mul (K.mul (K.mul (cube K (c4G K a2 a4)) (discG K (K.mul (u2 K u) a2) (K.mul (u4 K u) a4) (K.mul (u6 K u) a6))) e) e'
      = K.mul (K.mul (cube K (c4G K a2 a4)) e) (K.mul e' (discG K (K.mul (u2 K u) a2) (K.mul (u4 K u) a4) (K.mul (u6 K u) a6))) := by lib_ring
  rw [h3, he']
  lib_ring

end

end WeierJ

#print axioms WeierJ.cube
#print axioms WeierJ.jcross_trans
#print axioms WeierJ.jcross_scale
#print axioms WeierJ.jval
#print axioms WeierJ.j_trans
#print axioms WeierJ.j_scale

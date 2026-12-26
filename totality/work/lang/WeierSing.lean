/-
  lang/WeierSing — LGL Shimura step, piece E10 (a repeated root kills the discriminant). If
  x^3 + a_2 x^2 + a_4 x + a_6 = (x − e)^2 (x − e'), i.e. a_2 = −(2e + e'), a_4 = e^2 + 2 e e', a_6 = −e^2 e' (sgA2, sgA4,
  sgA6), then
      dcub(a_2, a_4, a_6) = 0,   Δ = 0                                                    (sing_dcub, sing_disc)
  so a smooth Weierstrass cubic (Δ a unit) has no repeated root; with e = e' (a triple root) also c_4 = 0 (cusp_c4).
    sgA2, sgA4, sgA6, sing_dcub, sing_disc, cusp_c4
  Lean 4 core plus lang/WeierTrans; proofs by hand (lib_ring), no axioms.
-/
import lang.WeierTrans

namespace WeierSing

open DetChain LibRing WeierC4 WeierTrans

section
variable {R : Type} (K : CRing R)

def sgA2 (e e' : R) : R := K.neg (K.add (K.add e e) e')
def sgA4 (e e' : R) : R := K.add (K.mul e e) (K.mul (K.add e e) e')
def sgA6 (e e' : R) : R := K.neg (K.mul (K.mul e e) e')

theorem sing_dcub (e e' : R) : dcub K (sgA2 K e e') (sgA4 K e e') (sgA6 K e e') = K.zero := by
  unfold dcub dcubH sgA2 sgA4 sgA6 three two
  lib_ring

theorem sing_disc (e e' : R) : discG K (sgA2 K e e') (sgA4 K e e') (sgA6 K e e') = K.zero := by
  unfold discG
  rw [sing_dcub K e e']
  lib_ring

theorem cusp_c4 (e : R) : c4G K (sgA2 K e e) (sgA4 K e e) = K.zero := by
  unfold c4G sgA2 sgA4 three two
  lib_ring

end

end WeierSing

#print axioms WeierSing.sgA2
#print axioms WeierSing.sgA4
#print axioms WeierSing.sgA6
#print axioms WeierSing.sing_dcub
#print axioms WeierSing.sing_disc
#print axioms WeierSing.cusp_c4

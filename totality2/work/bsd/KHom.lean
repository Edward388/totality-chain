/-
  bsd/KHom.lean — BSD goal T39F-E1c-2 (fourth piece): reduction modulo g is a ring map from ℚ[t] (bsd/PolyRing,
  normalized polynomials) onto ℚ[t]/(g) (bsd/KCRing):
      φ(x) = pmod g x,   φ(x + y) = φ x + φ y,   φ(x·y) = φ x · φ y,   φ(1) = 1,   φ(g) = 0,
  and φ fixes canonical elements. With bsd/KEuclid this turns a Bezout identity d = u·a + v·g into φ(d) = φ(u)·a.
    phi, phi_add, phi_mul, phi_one, phi_g, phi_canon
  Lean 4 core plus bsd/KCRing, bsd/KEuclid. Proofs by hand.
-/
import bsd.KCRing
import bsd.KEuclid

namespace KHom
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing PolyRing DetChain

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

/-- Reduction modulo g. -/
def phi (x : PolyRing.Pt) : Kt g := ⟨pmod g x.1, pmod_idem g n hg hg1 x.1⟩

theorem phi_add (x y : PolyRing.Pt) : phi g n hg hg1 (pRing.add x y) = (kRing g n hg hg1).add (phi g n hg hg1 x) (phi g n hg hg1 y) :=
  Subtype.ext (pmod_eq g n hg hg1 (cong_trans g (cong_of_ceq g (cpn _))
    (cong_padd g (pmod_cong g x.1) (pmod_cong g y.1))))

theorem phi_mul (x y : PolyRing.Pt) : phi g n hg hg1 (pRing.mul x y) = (kRing g n hg hg1).mul (phi g n hg hg1 x) (phi g n hg hg1 y) :=
  Subtype.ext (pmod_eq g n hg hg1 (cong_trans g (cong_of_ceq g (cpn _))
    (cong_pmul g (pmod_cong g x.1) (pmod_cong g y.1))))

theorem phi_one : phi g n hg hg1 pRing.one = (kRing g n hg hg1).one := rfl

theorem g_cong_nil : Cong g g [] :=
  ⟨[oneQ], fun k => by
    rw [padd_nil_l]
    exact pshift_mul g 0 k⟩

theorem phi_g (hgn : pnorm g = g) : phi g n hg hg1 ⟨g, hgn⟩ = (kRing g n hg hg1).zero :=
  Subtype.ext ((pmod_eq g n hg hg1 (g_cong_nil g)).trans (pmod_nil g n hg hg1))

theorem phi_canon (a : Kt g) (ha : pnorm a.1 = a.1) : phi g n hg hg1 ⟨a.1, ha⟩ = a := Subtype.ext a.2

end

end KHom

#print axioms KHom.phi_add
#print axioms KHom.phi_mul
#print axioms KHom.phi_one
#print axioms KHom.g_cong_nil
#print axioms KHom.phi_g
#print axioms KHom.phi_canon

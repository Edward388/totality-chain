/-
  lang/LevelFacL — the level factorization of the Hensel lifting as coefficient lists, through a ring map (LGL
  P2d-0, T4, K7c, MG9d-3c-3h: the input of lang/MonicCofL and lang/QuotTop in the layer). For a state St at level k
  of lang/HenselDegSeq (g = G1 G2 + m^(k+1) e + H f in polRing):
      g = G1 G2 + m^(k+1) e + H f    coefficientwise                                              (fac_ext)
  and for a ring map φ : S → T with φ(H) = 0, writing p^φ for p.map φ,
      g^φ = (g1^φ ++ [1]) G2^φ + φ(m^(k+1)) e^φ    coefficientwise                                (fac_map)
  the hypothesis hh of lang/MonicCofL.cof_ev and lang/QuotTop.cof_monic_ev.
    fac_ext, fac_map
  Lean 4 core plus lang/FactorRoot, lang/LayerRootSeq, lang/HenselDeg; proofs by hand (lib_ring), no axioms.
-/
import lang.FactorRoot
import lang.LayerRootSeq
import lang.HenselDeg
import lib.RingTac

namespace LevelFacL

open DetChain LibRing
open Found.Mot55 (RHom)
open Found.Mot57 (coef Ext)
open Found.Mot58 (addR scal mulR coef_add coef_scal)
open Found.Mot60 (ZTest PolT mk polRing)
open HenselDegSeq (DSt)
open FactorRoot (coef_mapH)

section
variable {S : Type} (K : CRing S) (Z : ZTest K)

/-- **the level factorization as coefficient lists.** -/
theorem fac_ext {g a b : List S} {m H : S} {r k : Nat} (St : DSt K Z g a b m H r k) :
    Ext K g (addR K (mulR K (St.g1 ++ [K.one]) St.G2) (addR K (scal K (pw K m (k + 1)) St.e) (scal K H St.f))) := by
  apply HenselDeg.ext_of_mk K Z
  rw [HenselDeg.mk_add, HenselDeg.mk_add, HenselDeg.mk_mul, HenselDeg.mk_scal, HenselDeg.mk_scal]
  exact St.hg

end

section
variable {S T : Type} (K : CRing S) (L : CRing T) (φ : RHom K L) (Z : ZTest K)

/-- **through φ with φ(H) = 0: g^φ = (g1^φ ++ [1]) G2^φ + φ(m^(k+1)) e^φ.** -/
theorem fac_map {g a b : List S} {m H : S} {r k : Nat} (St : DSt K Z g a b m H r k) (hH : φ.f H = L.zero) :
    Ext L (g.map φ.f) (addR L (mulR L (St.g1.map φ.f ++ [L.one]) (St.G2.map φ.f))
      (scal L (φ.f (pw K m (k + 1))) (St.e.map φ.f))) := fun i => by
  have hx := fac_ext K Z St i
  have e1 : coef K g i = K.add (coef K (mulR K (St.g1 ++ [K.one]) St.G2) i)
      (K.add (K.mul (pw K m (k + 1)) (coef K St.e i)) (K.mul H (coef K St.f i))) := by
    rw [hx, coef_add, coef_add, coef_scal, coef_scal]
  have e2 : coef L (addR L (mulR L (St.g1.map φ.f ++ [L.one]) (St.G2.map φ.f)) (scal L (φ.f (pw K m (k + 1))) (St.e.map φ.f))) i
      = L.add (coef L (mulR L (St.g1.map φ.f ++ [L.one]) (St.G2.map φ.f)) i)
          (L.mul (φ.f (pw K m (k + 1))) (coef L (St.e.map φ.f) i)) := by
    rw [coef_add, coef_scal]
  have hm0 := FactorRoot.map_mulR K L φ St.G2 (St.g1 ++ [K.one]) i
  rw [LayerRootSeq.map_app1, φ.one] at hm0
  have hm : coef L (mulR L (St.g1.map φ.f ++ [L.one]) (St.G2.map φ.f)) i = φ.f (coef K (mulR K (St.g1 ++ [K.one]) St.G2) i) :=
    hm0.symm.trans (coef_mapH K L φ _ i)
  rw [coef_mapH K L φ g i, e1, e2, hm, coef_mapH K L φ St.e i, φ.add, φ.add, φ.mul, φ.mul, hH]
  lib_ring

end

end LevelFacL

#print axioms LevelFacL.fac_ext
#print axioms LevelFacL.fac_map

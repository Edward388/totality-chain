/-
  lang/NumRel — the numerator relation of a root (LGL P2d-0, T4, Tr23f-3g, K7c, MG9c-0b). Let φ : K → L be a ring
  map with zero kernel, a ∈ L a root of the monic polynomial rv(φ(cs)) ++ [1] (lang/HqEv), and P, d ∈ K with
  φ(P) = φ(d) · a (P is a numerator of a over the denominator d). Then in K
      Q(P; d) = hq P d 0 cs 1 = 0                                                                 (num_rel)
  since φ(Q(P; d)) = Q(φ(d) a; φ(d)) = φ(d)^n · (root polynomial)(a) = 0. For the map ℤ[θ] → ℚ[θ] (injective by
  lang/QuotInj) this turns a conjugate a = P(θ)/d of θ in the number field into the relation in ℤ[θ] that
  lang/QuotRel lifts to ℤ[x] (num_rel_q).
    num_rel, num_rel_q
  Lean 4 core plus lang/HqEv, lang/HqMap, lang/QuotInj; proofs by hand (lib_ring), no axioms.
-/
import lang.HqEv
import lang.HqMap
import lang.QuotInj

namespace NumRel

open DetChain LibRing HomVal
open LibPoly (ev)
open HqEv (rv)
open Found.Mot55 (RHom)
open Found.Mot60 (ZTest)
open PolQuotZ (QT qRing)
open QuotMap (quotMapH)

/-- **the numerator relation, through a ring map with zero kernel.** -/
theorem num_rel {S T : Type} (K : CRing S) (L : CRing T) (φ : RHom K L) (hz : ∀ x, φ.f x = L.zero → x = K.zero)
    (P d : S) (a : T) (cs : List S) (hP : φ.f P = L.mul (φ.f d) a)
    (ha : ev L (rv (cs.map φ.f) ++ [L.one]) a = L.zero) : hq K P d 0 cs K.one = K.zero := by
  apply hz
  rw [HqMap.hq_map K L φ P d cs 0 K.one, hP, φ.one, HqEv.den_root L (φ.f d) a (cs.map φ.f), ha]
  lib_ring

/-- **for K[θ] → L[θ] induced by an injective coefficient map.** -/
theorem num_rel_q {S T : Type} (K : CRing S) (Z : ZTest K) (L : CRing T) (ZL : ZTest L) (φ : RHom K L) (h : List S)
    (hφ : ∀ x y, φ.f x = φ.f y → x = y) (P d : QT K Z h) (a : QT L ZL (h.map φ.f)) (cs : List (QT K Z h))
    (hP : (quotMapH K Z L ZL φ h).f P = (qRing L ZL (h.map φ.f)).mul ((quotMapH K Z L ZL φ h).f d) a)
    (ha : ev (qRing L ZL (h.map φ.f)) (rv (cs.map (quotMapH K Z L ZL φ h).f) ++ [(qRing L ZL (h.map φ.f)).one]) a
      = (qRing L ZL (h.map φ.f)).zero) :
    hq (qRing K Z h) P d 0 cs (qRing K Z h).one = (qRing K Z h).zero :=
  num_rel (qRing K Z h) (qRing L ZL (h.map φ.f)) (quotMapH K Z L ZL φ h)
    (fun x hx => QuotInj.psi_zero K Z L ZL φ h hφ x hx) P d a cs hP ha

end NumRel

#print axioms NumRel.num_rel
#print axioms NumRel.num_rel_q

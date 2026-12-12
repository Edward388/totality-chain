/-
  lang/ClassEqW — from an identity of classes in ℤ[y]/(G) to a congruence modulo (G, m) (LGL P2d-0, T4,
  Tr23f-3g, K7b-1: turning the Newton sequence of lang/RootLayer into AlgClos.RootSeq). For G = g ++ [1],
  x ∈ ℤ[y] and y ∈ ℤ[y], if the class of x is ι(m) times the class of y in R = ℤ[y]/(G) (lang/PolQuotZ), then
      x ≡ G u  (mod m)   for some u ∈ ℤ[y],   i.e.  GalRepW.EqW G m x []                         (class_eqw)
  (equal classes differ by a multiple of G: lang/PolQuotZ.red_cg twice).
    cg_of_qred, class_eqw
  Lean 4 core plus lang/AdjRootZ, lang/LocDich and found/Mot59; proofs by hand (lib_ring), no axioms.
-/
import lang.AdjRootZ
import lang.LocDich
import found.Mot59
import lib.RingTac

namespace ClassEqW

open DetChain LibRing
open LibInt (intR)
open Found.Mot57 (coef Ext)
open Found.Mot58 (addR scal mulR coef_add coef_scal)
open Found.Mot60 (ZTest PolT mk polRing mk_val)
open HenselDeg (mk_add mk_mul mk_scal ext_of_mk)
open PolQuotZ (QT qRing qred red red_cg Gm)
open AdjRootZ (iota qred_mul)
open LocDich (intZT)
open NumField (cf PEqMod addZ negZ mulZ)

section
variable {R : Type} (K : CRing R) (Z : ZTest K) (h : List R)

/-- equal classes differ by a multiple of G. -/
theorem cg_of_qred (x y : PolT K Z) (e : qred K Z h x = qred K Z h y) :
    Exists fun s : PolT K Z => x = (polRing K Z).add y ((polRing K Z).mul s (Gm K Z h)) := by
  obtain ⟨s1, e1⟩ := red_cg K Z h x
  obtain ⟨s2, e2⟩ := red_cg K Z h y
  have e3 : red K Z h x = red K Z h y := congrArg Subtype.val e
  have e4 : (polRing K Z).add x ((polRing K Z).mul s1 (Gm K Z h))
      = (polRing K Z).add y ((polRing K Z).mul s2 (Gm K Z h)) := e1.symm.trans (e3.trans e2)
  refine ⟨(polRing K Z).add s2 ((polRing K Z).neg s1), ?_⟩
  calc x = (polRing K Z).add ((polRing K Z).add x ((polRing K Z).mul s1 (Gm K Z h)))
        ((polRing K Z).neg ((polRing K Z).mul s1 (Gm K Z h))) := by lib_ring
    _ = (polRing K Z).add ((polRing K Z).add y ((polRing K Z).mul s2 (Gm K Z h)))
        ((polRing K Z).neg ((polRing K Z).mul s1 (Gm K Z h))) := by rw [e4]
    _ = _ := by lib_ring

end

theorem addZ_nil : ∀ p : List Int, addZ p [] = p
  | [] => rfl
  | _ :: _ => rfl

/-- **a class identity x̄ = ι(m) ȳ gives x ≡ G u modulo m.** -/
theorem class_eqw (g x : List Int) (m : Int) (y : PolT intR intZT)
    (hc : qred intR intZT g (mk intR intZT x) = (qRing intR intZT g).mul ((iota intR intZT g).f m) (qred intR intZT g y)) :
    GalRepW.EqW (g ++ [intR.one]) m x [] := by
  have h2 : qred intR intZT g (mk intR intZT x) = qred intR intZT g ((polRing intR intZT).mul (mk intR intZT [m]) y) :=
    hc.trans (qred_mul intR intZT g _ _).symm
  obtain ⟨s, hs⟩ := cg_of_qred intR intZT g _ _ h2
  have hx : mk intR intZT x = mk intR intZT (addR intR (scal intR m y.1) (mulR intR s.1 (g ++ [intR.one]))) := by
    rw [mk_add, mk_scal, mk_mul, mk_val, mk_val]
    exact hs
  have hE := ext_of_mk intR intZT _ _ hx
  refine ⟨s.1, fun i => ⟨coef intR y.1 i, ?_⟩⟩
  have hn : negZ ([] : List Int) = [] := rfl
  rw [hn, addZ_nil, KronMap.cf_eq x i, KronMap.cf_eq (mulZ (g ++ [intR.one]) s.1) i, KronMap.mulZ_eq, hE i, coef_add intR,
    coef_scal intR, Found.Mot59.mul_comm' intR s.1 (g ++ [intR.one]) i]
  show intR.add (intR.add (intR.mul m (coef intR y.1 i)) (coef intR (mulR intR (g ++ [intR.one]) s.1) i))
      (intR.neg (coef intR (mulR intR (g ++ [intR.one]) s.1) i)) = intR.mul m (coef intR y.1 i)
  lib_ring

end ClassEqW

#print axioms ClassEqW.cg_of_qred
#print axioms ClassEqW.addZ_nil
#print axioms ClassEqW.class_eqw

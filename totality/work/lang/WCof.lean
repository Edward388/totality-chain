/-
  lang/WCof — the local factorization of lang/LocFirst with the monic quotient as cofactor, at every point of a
  layer (LGL P2d-0, T4, K7c, MG9d-3c-3h: the hypothesis hev of lang/WPick, toward Tower.galois). The cofactor b of
  H = w b + M_n e′ carries no degree; in the layer ℤ[y]/(g) it is replaced by the monic quotient
      B = firstN q d ++ [1],     q = quotient of H^ι by w0^ι (lang/MonicDiv.divM),
  of length d + 1. From the polRing identity, the coefficientwise identity over ℤ (ext_poly, lang/HenselDeg) is
  carried through ι (ext_layer; map_scal), H^ι stays monic (monic_map), and lang/QuotTop.cof_monic_ev with
  ι(M_n) = ι(ℓ)^(2δ+1+n) (lang/LayerEval.iota_Mn_pw) gives at every point s
      H(s) = w(s) B(s) + ι(ℓ)^K0 E                                                                (w_cof)
    map_scal, len_map, ext_poly, ext_layer, monic_map, w_cof
  Lean 4 core plus lang/QuotTop, lang/LayerEval, lang/HenselDeg, lang/LayerRootSeq; proofs by hand (lib_ring),
  no axioms.
-/
import lang.QuotTop
import lang.LayerEval
import lang.HenselDeg
import lang.LayerRootSeq
import lib.RingTac

namespace WCof

open DetChain LibRing
open LibInt (intR)
open LibPoly (ev)
open Found.Mot55 (RHom)
open Found.Mot57 (coef Ext ext_trans)
open Found.Mot58 (addR scal mulR add_congr)
open Found.Mot60 (PolT mk polRing mk_val)
open PolQuotZ (QT qRing)
open AdjRootZ (iota)
open LocDich (intZT)
open LocFirst (Mn)
open MonicD (MonicD firstN)

/-- a ring map commutes with scaling. -/
theorem map_scal {S T : Type} (K : CRing S) (L : CRing T) (φ : RHom K L) (c : S) :
    ∀ l : List S, (scal K c l).map φ.f = scal L (φ.f c) (l.map φ.f)
  | [] => rfl
  | a :: l => by
    show φ.f (K.mul c a) :: (scal K c l).map φ.f = L.mul (φ.f c) (φ.f a) :: scal L (φ.f c) (l.map φ.f)
    rw [φ.mul, map_scal K L φ c l]

theorem len_map {S T : Type} (f : S → T) : ∀ l : List S, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_map f l)

/-- the polRing identity coefficientwise. -/
theorem ext_poly (H w : List Int) (b e1 : PolT intR intZT) (M : Int)
    (hH : mk intR intZT H = (polRing intR intZT).add ((polRing intR intZT).mul (mk intR intZT w) b)
      ((polRing intR intZT).mul (mk intR intZT [M]) e1)) :
    Ext intR H (addR intR (mulR intR w b.1) (scal intR M e1.1)) :=
  HenselDeg.ext_of_mk intR intZT _ _ (by
    rw [HenselDeg.mk_add intR intZT, HenselDeg.mk_mul intR intZT, HenselDeg.mk_scal intR intZT, mk_val, mk_val]
    exact hH)

/-- the identity carried into the layer, coefficientwise. -/
theorem ext_layer (g H w0 : List Int) (b e1 : PolT intR intZT) (M : Int)
    (hH : mk intR intZT H = (polRing intR intZT).add ((polRing intR intZT).mul (mk intR intZT (w0 ++ [intR.one])) b)
      ((polRing intR intZT).mul (mk intR intZT [M]) e1)) :
    Ext (qRing intR intZT g) (H.map (iota intR intZT g).f)
      (addR (qRing intR intZT g)
        (mulR (qRing intR intZT g) (w0.map (iota intR intZT g).f ++ [(qRing intR intZT g).one])
          (b.1.map (iota intR intZT g).f))
        (scal (qRing intR intZT g) ((iota intR intZT g).f M) (e1.1.map (iota intR intZT g).f))) := by
  have hw : (w0 ++ [intR.one]).map (iota intR intZT g).f
      = w0.map (iota intR intZT g).f ++ [(qRing intR intZT g).one] :=
    (LayerRootSeq.map_app1 (iota intR intZT g).f intR.one w0).trans
      (congrArg (fun c => w0.map (iota intR intZT g).f ++ [c]) (iota intR intZT g).one)
  exact ext_trans _ _ _ _ (FactorRoot.map_ext intR (qRing intR intZT g) (iota intR intZT g) _ _
      (ext_poly H (w0 ++ [intR.one]) b e1 M hH))
    (ext_trans _ _ _ _ (FactorRoot.map_addR intR (qRing intR intZT g) (iota intR intZT g) _ _)
      (add_congr (qRing intR intZT g) _ _ _ _
        (ext_trans _ _ _ _ (FactorRoot.map_mulR intR (qRing intR intZT g) (iota intR intZT g) b.1 (w0 ++ [intR.one]))
          (fun i => congrArg (fun l => coef (qRing intR intZT g) (mulR (qRing intR intZT g) l
            (b.1.map (iota intR intZT g).f)) i) hw))
        (fun i => congrArg (fun l => coef (qRing intR intZT g) l i)
          (map_scal intR (qRing intR intZT g) (iota intR intZT g) M e1.1))))

/-- a monic integer polynomial stays monic in the layer. -/
theorem monic_map (g H : List Int) (D : Nat) (hm : MonicD intR H D) :
    MonicD (qRing intR intZT g) (H.map (iota intR intZT g).f) D :=
  ⟨(FactorRoot.coef_mapH intR (qRing intR intZT g) (iota intR intZT g) H D).trans
      ((congrArg (iota intR intZT g).f hm.1).trans (iota intR intZT g).one),
    fun i hi => (FactorRoot.coef_mapH intR (qRing intR intZT g) (iota intR intZT g) H i).trans
      ((congrArg (iota intR intZT g).f (hm.2 i hi)).trans (iota intR intZT g).zero)⟩

/-- **H(s) = w(s) B(s) + ι(ℓ)^K0 E with the monic quotient B, at every point of the layer.** -/
theorem w_cof (g H w0 : List Int) (b e1 : PolT intR intZT) (l' δ n K0 d : Nat) (hK : δ + δ + 1 + n = K0)
    (hH : mk intR intZT H = (polRing intR intZT).add ((polRing intR intZT).mul (mk intR intZT (w0 ++ [intR.one])) b)
      ((polRing intR intZT).mul (mk intR intZT [Mn l' δ n]) e1))
    (hm : MonicD intR H (d + w0.length)) (s : QT intR intZT g) :
    Exists fun E : QT intR intZT g => ev (qRing intR intZT g) (H.map (iota intR intZT g).f) s
      = (qRing intR intZT g).add
        ((qRing intR intZT g).mul (ev (qRing intR intZT g) (w0.map (iota intR intZT g).f ++ [(qRing intR intZT g).one]) s)
          (ev (qRing intR intZT g) (firstN (qRing intR intZT g)
            (MonicDiv.divM (qRing intR intZT g) (w0.map (iota intR intZT g).f) (H.map (iota intR intZT g).f)).1 d
              ++ [(qRing intR intZT g).one]) s))
        ((qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (l' + 1 + 1))) K0) E) := by
  have hm' : MonicD (qRing intR intZT g) (H.map (iota intR intZT g).f) (d + (w0.map (iota intR intZT g).f).length) := by
    rw [len_map]
    exact monic_map g H (d + w0.length) hm
  obtain ⟨E, hE⟩ := QuotTop.cof_monic_ev (qRing intR intZT g) ((iota intR intZT g).f (Mn l' δ n)) s
    (w0.map (iota intR intZT g).f) (b.1.map (iota intR intZT g).f) (e1.1.map (iota intR intZT g).f)
    (H.map (iota intR intZT g).f) d hm' (ext_layer g H w0 b e1 (Mn l' δ n) hH)
  refine ⟨E, ?_⟩
  rw [hE, LayerEval.iota_Mn_pw g l' δ n K0 hK]
  lib_ring

end WCof

#print axioms WCof.map_scal
#print axioms WCof.len_map
#print axioms WCof.ext_poly
#print axioms WCof.ext_layer
#print axioms WCof.monic_map
#print axioms WCof.w_cof

/-
  lang/LayerEval — the identity H = w b + M_n e′ of lang/LocFirst evaluated at any point of a layer (LGL P2d-0, T4,
  K7c, MG9d-3c-3h: the hypothesis hev of lang/Pick1Dich, toward Tower.galois). For integer polynomials H, w,
  polRing elements b, e′ with mk H = mk w · b + mk [M_n] · e′ and any s in a layer ℤ[y]/(g), evaluation through ι
  (lang/FactorRoot.EV, a ring map) gives
      H(s) = w(s) b(s) + ι(ℓ)^K0 e′(s),       K0 = 2δ + 1 + n                                     (ev_split)
  with ι(M_n) = ι(ℓ^(2δ+1)) ι(ℓ^n) (lang/RootLayer.iota_Mn) = ι(ℓ)^(2δ+1+n) (iota_Mn_pw).
    iota_Mn_pw, ev_split
  Lean 4 core plus lang/FactorRoot, lang/RootLayer, lang/RootDichM, lang/TVal; proofs by hand, no axioms.
-/
import lang.FactorRoot
import lang.RootLayer
import lang.RootDichM
import lang.TVal

namespace LayerEval

open DetChain LibRing
open LibInt (intR)
open LibPoly (ev)
open Found.Mot60 (PolT mk polRing)
open PolQuotZ (QT qRing)
open AdjRootZ (iota)
open LocDich (intZT)
open LocFirst (Mn)

/-- ι(M_n) = ι(ℓ)^(2δ+1+n). -/
theorem iota_Mn_pw (g : List Int) (l' δ n K0 : Nat) (hK : δ + δ + 1 + n = K0) :
    (iota intR intZT g).f (Mn l' δ n) = pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (l' + 1 + 1))) K0 := by
  rw [RootLayer.iota_Mn g l' δ n, ← RootDichM.pw_layer g (l' + 1 + 1) (δ + δ + 1),
    HSplitE.pw_iota intR intZT g (Int.ofNat (l' + 1 + 1)) n,
    ← TVal.pw_add (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (l' + 1 + 1))) (δ + δ + 1) n, hK]

/-- **H(s) = w(s) b(s) + ι(ℓ)^K0 e′(s) at every point s of the layer.** -/
theorem ev_split (g H w : List Int) (b e' : PolT intR intZT) (l' δ n K0 : Nat) (hK : δ + δ + 1 + n = K0)
    (hH : mk intR intZT H = (polRing intR intZT).add ((polRing intR intZT).mul (mk intR intZT w) b)
      ((polRing intR intZT).mul (mk intR intZT [Mn l' δ n]) e'))
    (s : QT intR intZT g) :
    ev (qRing intR intZT g) (H.map (iota intR intZT g).f) s
      = (qRing intR intZT g).add
        ((qRing intR intZT g).mul (ev (qRing intR intZT g) (w.map (iota intR intZT g).f) s)
          (ev (qRing intR intZT g) (b.1.map (iota intR intZT g).f) s))
        ((qRing intR intZT g).mul
          (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (l' + 1 + 1))) K0)
          (ev (qRing intR intZT g) (e'.1.map (iota intR intZT g).f) s)) := by
  have h := congrArg (FactorRoot.EV intR (qRing intR intZT g) (iota intR intZT g) intZT s) hH
  rw [FactorRoot.EV_add, FactorRoot.EV_mul, FactorRoot.EV_mul, FactorRoot.EV_C, FactorRoot.EV_mk,
    FactorRoot.EV_mk, iota_Mn_pw g l' δ n K0 hK] at h
  exact h

end LayerEval

#print axioms LayerEval.iota_Mn_pw
#print axioms LayerEval.ev_split

/-
  lang/WPickC — the roots of the layer polynomial among the conjugate samples, with the local factorization of
  lang/LocFirst and the monic cofactor (LGL P2d-0, T4, K7c, MG9d-3c-3h, toward Tower.galois). With w = w0 ++ [1],
  H = w b + M_n e′ (2δ + 1 + n = (cG + 1) + (cB + 1) + c), H monic of degree dq + deg w, the layer factors are
      Gw = w0^ι ++ [1]   (length deg w + 1),       Bq = firstN q dq ++ [1]   (length dq + 1)        (GwL, BqL)
  with top coefficient 1, and lang/WCof.w_cof gives the pointwise identity; so lang/WPick.w_pick picks exactly
  deg w of the conjugate samples, approximate roots of Gw modulo the root bound, once deg w + dq samples are given
  (w_pick_c). The hypotheses left are the Dedekind data of the layer, the moduli and the pair hypotheses.
    GwL, BqL, len_GwL, len_BqL, w_pick_c
  Lean 4 core plus lang/WPick, lang/WCof, lang/LevelPick; proofs by hand, no axioms.
-/
import lang.WPick
import lang.WCof
import lang.LevelPick

namespace WPickC

open DetChain LibRing
open LibInt (intR)
open LibPoly (ev)
open Found.Mot57 (coef)
open Found.Mot60 (ZTest PolT mk polRing)
open PolQuotZ (QT qRing qred)
open AdjRootZ (iota)
open LocDich (intZT)
open LocFirst (Mn)
open HSplitC (AllPair)
open HSplitD (tri)
open FiltCount (filt)
open RootFix (pT)
open RootDichM (pm2)
open MonicD (MonicD firstN)

/-- the layer polynomial w0^ι ++ [1]. -/
def GwL (g w0 : List Int) : List (QT intR intZT g) := w0.map (iota intR intZT g).f ++ [(qRing intR intZT g).one]

/-- the monic quotient of H^ι by w0^ι ++ [1], truncated to degree dq. -/
def BqL (g H w0 : List Int) (dq : Nat) : List (QT intR intZT g) :=
  firstN (qRing intR intZT g) (MonicDiv.divM (qRing intR intZT g) (w0.map (iota intR intZT g).f) (H.map (iota intR intZT g).f)).1 dq ++ [(qRing intR intZT g).one]

theorem len_GwL (g w0 : List Int) : (GwL g w0).length = w0.length + 1 :=
  (LevelPick.len_cap _ (w0.map (iota intR intZT g).f)).trans (congrArg Nat.succ (WCof.len_map (iota intR intZT g).f w0))

theorem len_BqL (g H w0 : List Int) (dq : Nat) : (BqL g H w0 dq).length = dq + 1 :=
  (LevelPick.len_cap _ _).trans (congrArg Nat.succ (MonicD.len_firstN (qRing intR intZT g) dq _))

/-- **exactly deg w of the conjugate samples are approximate roots of the layer polynomial w.** -/
theorem w_pick_c (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (g p : List Int)
    (hI : ResField.Irr (ZMod.ring (j + 1)) (ZpField.zpField j hpr) (p.map (IntRed.rho (j + 1)).f))
    (f' : Nat) (hφ : MonicD intR (p ++ [intR.one]) (f' + 1)) (e' : Nat) (hdeg : (e' + 1) * (f' + 1) ≤ g.length)
    (F U V W : QT intR intZT g)
    (hG : (qRing intR intZT g).add
      (pw (qRing intR intZT g) (qred intR intZT g (mk intR intZT (p ++ [intR.one]))) (e' + 1))
      ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (j + 1 + 1))) F) = (qRing intR intZT g).zero)
    (hB : (qRing intR intZT g).add ((qRing intR intZT g).mul F U)
      ((qRing intR intZT g).mul (qred intR intZT g (mk intR intZT (p ++ [intR.one]))) V)
      = (qRing intR intZT g).add (qRing intR intZT g).one ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (j + 1 + 1))) W))
    (hg : 1 ≤ g.length) (Zq : ZTest (qRing intR intZT g)) (d cG cB a c : Nat)
    (H w0 : List Int) (b e1 : PolT intR intZT) (δ n dq : Nat) (hK : δ + δ + 1 + n = cG + 0 + 1 + (cB + 0 + 1) + c)
    (hH : mk intR intZT H = (polRing intR intZT).add ((polRing intR intZT).mul (mk intR intZT (w0 ++ [intR.one])) b)
      ((polRing intR intZT).mul (mk intR intZT [Mn j δ n]) e1))
    (hm : MonicD intR H (dq + w0.length))
    (r : Nat → Nat → List Int) (hr : ∀ i, AlgClos.RootSeq (j + 2) H (g ++ [intR.one]) (r i)) (ix : List Nat)
    (hab : w0.length + dq = (ix.map fun i => qred intR intZT g (mk intR intZT (r i (cG + 0 + 1 + (cB + 0 + 1) + a)))).length)
    (hcP : Exists fun t : Nat => pm2 j (cG + 0) + 1 + 1 = (j + 2) ^ ((d + 1) ^ tri (GwL g w0).length) * t)
    (hcQ : Exists fun t : Nat => pm2 j (cB + 0) + 1 + 1 = (j + 2) ^ ((d + 1) ^ tri (BqL g H w0 dq).length) * t)
    (hlG : AllPair (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat ((j + 2) ^ ((d + 1) ^ tri (GwL g w0).length))))
      ((iota intR intZT g).f (Int.ofNat (d + 1))) (ix.map fun i => qred intR intZT g (mk intR intZT (r i (cG + 0 + 1 + (cB + 0 + 1) + a)))))
    (hlB : AllPair (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat ((j + 2) ^ ((d + 1) ^ tri (BqL g H w0 dq).length))))
      ((iota intR intZT g).f (Int.ofNat (d + 1))) (ix.map fun i => qred intR intZT g (mk intR intZT (r i (cG + 0 + 1 + (cB + 0 + 1) + a))))) :
    (filt (pT (fun _ => pm2 j (cG + 0)) g (GwL g w0) 0) (ix.map fun i => qred intR intZT g (mk intR intZT (r i (cG + 0 + 1 + (cB + 0 + 1) + a))))).length = w0.length ∧
      ∀ x, x ∈ (ix.map fun i => qred intR intZT g (mk intR intZT (r i (cG + 0 + 1 + (cB + 0 + 1) + a)))) → pT (fun _ => pm2 j (cG + 0)) g (GwL g w0) 0 x = true →
        Exists fun e : QT intR intZT g => ev (qRing intR intZT g) (GwL g w0) x
          = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat ((j + 2) ^ ((d + 1) ^ tri (GwL g w0).length)))) e :=
  WPick.w_pick j hpr g p hI f' hφ e' hdeg F U V W hG hB hg Zq d cG cB a c H (GwL g w0) (BqL g H w0 dq)
    (fun s => WCof.w_cof g H w0 b e1 j δ n _ dq hK hH hm s) r hr ix w0.length dq (w0.map (iota intR intZT g).f).length
    (firstN (qRing intR intZT g) (MonicDiv.divM (qRing intR intZT g) (w0.map (iota intR intZT g).f) (H.map (iota intR intZT g).f)).1 dq).length
    (LevelPick.coef_cap (qRing intR intZT g) (qRing intR intZT g).one (w0.map (iota intR intZT g).f))
    (LevelPick.coef_cap (qRing intR intZT g) (qRing intR intZT g).one _)
    (len_GwL g w0) (len_BqL g H w0 dq) hab hcP hcQ hlG hlB

end WPickC

#print axioms WPickC.GwL
#print axioms WPickC.BqL
#print axioms WPickC.len_GwL
#print axioms WPickC.len_BqL
#print axioms WPickC.w_pick_c

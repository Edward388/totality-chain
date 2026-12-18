/-
  lang/WRootNear — every picked conjugate sample starts a root sequence of the layer polynomial that stays near it
  (LGL P2d-0, T4, K7c, MG9d-3c-3h: distinct root sequences, toward Tower.galois). Under the hypotheses of
  lang/WRootPick.w_roots, with the root bound exponent written (d+1)^tri(deg w + 1) = 2δ + 1 + s instead of a multiple
  of 2δ + 1, each passing sample x is a root of w modulo ℓ^(2δ+1) · ℓ^s, and lang/PRootNear.p_root_near gives a
  root sequence r of w with r 0 = x whose terms represent x + ι(ℓ^δ) ι(ℓ) ι(ℓ^s) y (w_roots_near).
    w_roots_near
  Lean 4 core plus lang/WRootPick, lang/PRootNear; proofs by hand, no axioms.
-/
import lang.WRootPick
import lang.PRootNear

namespace WRootNear

open DetChain LibRing
open LibInt (intR)
open LibPoly (ev)
open Found.Mot57 (coef)
open Found.Mot60 (ZTest PolT mk polRing)
open PolQuotZ (QT qRing qred)
open AdjRootZ (iota)
open LocDich (intZT)
open LocFirst (Mn HB)
open HSplitC (AllPair)
open HSplitD (tri)
open FiltCount (filt)
open RootFix (pT)
open RootDichM (pm2)
open MonicD (MonicD firstN)
open WPickC (GwL BqL)

/-- **exactly deg w samples pass, and each passing sample starts a root sequence of w staying near it.** -/
theorem w_roots_near (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (g p : List Int)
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
      ((iota intR intZT g).f (Int.ofNat (d + 1))) (ix.map fun i => qred intR intZT g (mk intR intZT (r i (cG + 0 + 1 + (cB + 0 + 1) + a)))))
    (hp : ∀ d, d ∣ (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (wd : Nat) (hnd : FTAChain.Dv (j + 1 + 1) wd → False)
    (Aw Bw Ew : List Int) (hBw : HB j δ wd (w0 ++ [intR.one]) Aw Bw Ew)
    (s : Nat) (hRs : (d + 1) ^ tri (GwL g w0).length = δ + δ + 1 + s) :
    (filt (pT (fun _ => pm2 j (cG + 0)) g (GwL g w0) 0) (ix.map fun i => qred intR intZT g (mk intR intZT (r i (cG + 0 + 1 + (cB + 0 + 1) + a))))).length = w0.length ∧
      ∀ x, x ∈ (ix.map fun i => qred intR intZT g (mk intR intZT (r i (cG + 0 + 1 + (cB + 0 + 1) + a)))) → pT (fun _ => pm2 j (cG + 0)) g (GwL g w0) 0 x = true →
        Exists fun r : Nat → List Int => AlgClos.RootSeq (j + 1 + 1) (w0 ++ [intR.one]) (g ++ [intR.one]) r ∧ r 0 = x.1.1 ∧
          ∀ N, Exists fun s' : QT intR intZT g => r N = s'.1.1 ∧ Exists fun y : QT intR intZT g =>
            s' = (qRing intR intZT g).add x ((qRing intR intZT g).mul ((qRing intR intZT g).mul ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat ((j + 1 + 1) ^ δ)))
              ((iota intR intZT g).f (Int.ofNat (j + 1 + 1)))) ((iota intR intZT g).f (Int.ofNat ((j + 1 + 1) ^ s)))) y) := by
  have h := WPickC.w_pick_c j hpr g p hI f' hφ e' hdeg F U V W hG hB hg Zq d cG cB a c H w0 b e1 δ n dq hK hH hm r hr ix hab hcP hcQ hlG hlB
  refine ⟨h.1, fun x hx hpx => ?_⟩
  obtain ⟨e, he⟩ := h.2 x hx hpx
  refine PRootNear.p_root_near j hp δ wd hnd g (w0 ++ [intR.one]) Aw Bw Ew x
    ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat ((j + 1 + 1) ^ s))) e) ((iota intR intZT g).f (Int.ofNat ((j + 1 + 1) ^ s))) e ?_ rfl hBw
  rw [WRootPick.gw_map g w0, he, hRs, RootSeqLayer.iota_pow g (j + 2) (δ + δ + 1 + s),
    RootSeqLayer.iota_pow g (j + 1 + 1) (δ + δ + 1), RootSeqLayer.iota_pow g (j + 1 + 1) s,
    HomVal.pw_add' (qRing intR intZT g) _ (δ + δ + 1) s]
  exact ((qRing intR intZT g).mul_assoc _ _ _)

end WRootNear

#print axioms WRootNear.w_roots_near

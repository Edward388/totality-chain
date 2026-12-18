/-
  lang/WRootsCN — lang/WRootsC.w_roots_c with the root sequences staying near the picked samples (LGL P2d-0, T4, K7c,
  MG9d-3c-3h, toward Tower.galois). With the root bound exponent written 2δ + 1 + s, the samples over an index
  list below n are those of the extended family (WRootsC.rext, map_mem_congr) and lang/WRootNear.w_roots_near
  applies: exactly deg w samples pass, each starting a root sequence of w whose terms represent
  x + ι(ℓ^δ) ι(ℓ) ι(ℓ^s) y (w_roots_cn).
    w_roots_cn
  Lean 4 core plus lang/WRootsC, lang/WRootNear; proofs by hand, no axioms.
-/
import lang.WRootsC
import lang.WRootNear

namespace WRootsCN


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

/-- **w_roots_near with root sequences below n only.** -/
theorem w_roots_cn (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (g p : List Int)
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
    (r : Nat → Nat → List Int) (nc : Nat) (hn : 0 < nc) (hr : ∀ i, i < nc → AlgClos.RootSeq (j + 2) H (g ++ [intR.one]) (r i))
    (ix : List Nat) (hix : ∀ i, i ∈ ix → i < nc)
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
  have e : (ix.map fun i => qred intR intZT g (mk intR intZT (WRootsC.rext nc r i (cG + 0 + 1 + (cB + 0 + 1) + a)))) = (ix.map fun i => qred intR intZT g (mk intR intZT (r i (cG + 0 + 1 + (cB + 0 + 1) + a)))) :=
    WRootsC.map_mem_congr _ _ ix (fun i hi =>
      congrArg (fun s : Nat → List Int => qred intR intZT g (mk intR intZT (s (cG + 0 + 1 + (cB + 0 + 1) + a))))
        (WRootsC.rext_lt nc r i (hix i hi)))
  have hab' := hab
  have hlG' := hlG
  have hlB' := hlB
  rw [← e] at hab' hlG' hlB'
  have h := WRootNear.w_roots_near j hpr g p hI f' hφ e' hdeg F U V W hG hB hg Zq d cG cB a c H w0 b e1 δ n dq hK hH hm (WRootsC.rext nc r) (WRootsC.rext_root (j + 2) H (g ++ [intR.one]) nc r hn hr) ix hab' hcP hcQ hlG' hlB' hp wd hnd Aw Bw Ew hBw s hRs
  rw [e] at h
  exact h

end WRootsCN

#print axioms WRootsCN.w_roots_cn

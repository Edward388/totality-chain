/-
  lang/RootPickV — the consistent choice of roots of a level factor, assembled from the Hensel states (LGL P2d-0,
  T4, K7c, MG9d-3c-3h, toward the roots of the layer polynomial in Tower.galois). Data:
    * the Dedekind layer ℤ[y]/(w) of lang/RootDich (prime ℓ = j + 2, generator data F, U, V, W);
    * Hensel states dSeq S0 over a ring S for a polynomial hS = G1 G2 + m^(k+1) e + H f, and a ring map
      φ : S → ℤ[y]/(w) with φ(H) = 0 and φ(m) = ι(ℓ), hS^φ = h^ι monic of degree d + r;
    * root sequences rs i (i ∈ l) of h, sampled at the precisions idx N = M N + 1 of lang/RootSeqQ.
  At level N the factor is G N = g1(M N)^φ ++ [1] (lang/LevelPick, level M N = (cG+N+1)+(cB+N+1)) and the cofactor
  the monic quotient B N of length d + 1. Then the hypotheses of lang/RootIdxV.pick_idx_intV other than the moduli
  and pair hypotheses are proved: the dichotomy (lang/RootDichV.dich_idxV with lang/LevelPick.fac_level), the
  compatibility of the level factors (lang/LevelPick.compat_level lowered to ℓ^(cG+N+1)), the compatibility of the
  samples (lang/RootSeqQ.hcomp_root), the degrees and top coefficients; so exactly r indices pass at every level and
  they are the same at every level (pick_level).
    kap, kap_succ, len_map, GL, BL, hfac_level, hGc_level, pick_level
  Lean 4 core plus lang/RootIdxV, lang/RootDichV, lang/RootSeqQ, lang/RootShift, lang/LevelPick; proofs by hand
  (lib_ring, lib_nat), no axioms.
-/
import lang.RootIdxV
import lang.RootDichV
import lang.RootSeqQ
import lang.RootShift
import lang.LevelPick
import lib.Semi
import lib.RingTac

namespace RootPickV

open DetChain LibRing
open LibInt (intR)
open LibPoly (ev)
open Found.Mot55 (RHom)
open Found.Mot57 (coef Ext)
open Found.Mot60 (ZTest mk)
open PolQuotZ (QT qRing qred)
open AdjRootZ (iota)
open LocDich (intZT)
open HSplitC (AllPair)
open HSplitD (tri)
open FiltCount (filt)
open HenselDegSeq (DSt dSeq)
open MonicD (MonicD firstN)
open RootDichM (pm2 pm2_eq)
open RootSeqQ (idx)
open RootFix (pT)

/-- the Hensel level used at step N: M N = (cG + N + 1) + (cB + N + 1). -/
def kap (cG cB N : Nat) : Nat := cG + N + 1 + (cB + N + 1)

theorem kap_succ (cG cB N : Nat) : kap cG cB (N + 1) = kap cG cB N + 1 + 1 := by
  show cG + (N + 1) + 1 + (cB + (N + 1) + 1) = cG + N + 1 + (cB + N + 1) + 1 + 1
  lib_nat

theorem len_map {α β : Type} (f : α → β) : ∀ l : List α, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_map f l)

section
variable (w : List Int) {S : Type} (K : CRing S) (Z : ZTest K) (φ : RHom K (qRing intR intZT w))
  {hS a b : List S} {m H : S} {r : Nat} (S0 : DSt K Z hS a b m H r 0) (cG cB : Nat)

/-- the level factor at step N. -/
def GL (N : Nat) : List (QT intR intZT w) :=
  (dSeq S0 (kap cG cB N)).g1.map φ.f ++ [(qRing intR intZT w).one]

/-- the monic cofactor at step N. -/
def BL (d N : Nat) : List (QT intR intZT w) :=
  firstN (qRing intR intZT w) (MonicDiv.divM (qRing intR intZT w) ((dSeq S0 (kap cG cB N)).g1.map φ.f) (hS.map φ.f)).1 d
    ++ [(qRing intR intZT w).one]

theorem len_g1 (N : Nat) : ((dSeq S0 (kap cG cB N)).g1.map φ.f).length = r :=
  (len_map φ.f _).trans (HenselDegSeq.dSeq_len S0 (kap cG cB N))

/-- **the level factorization at step N, with the polynomial read as h^ι.** -/
theorem hfac_level (j : Nat) (h : List Int) (hH : φ.f H = (qRing intR intZT w).zero)
    (hm : φ.f m = (iota intR intZT w).f (Int.ofNat (j + 1 + 1)))
    (hmap : Ext (qRing intR intZT w) (hS.map φ.f) (h.map (iota intR intZT w).f)) (d : Nat)
    (hmon : MonicD (qRing intR intZT w) (hS.map φ.f) (d + r)) (N : Nat) (x : QT intR intZT w) :
    Exists fun e : QT intR intZT w =>
      ev (qRing intR intZT w) (h.map (iota intR intZT w).f) x = (qRing intR intZT w).add
        ((qRing intR intZT w).mul (ev (qRing intR intZT w) (GL w K Z φ S0 cG cB N) x)
          (ev (qRing intR intZT w) (BL w K Z φ S0 cG cB d N) x))
        ((qRing intR intZT w).mul (pw (qRing intR intZT w) ((iota intR intZT w).f (Int.ofNat (j + 1 + 1)))
          (cG + N + 1 + (cB + N + 1) + 1)) e) := by
  have hmon' : MonicD (qRing intR intZT w) (hS.map φ.f) (d + ((dSeq S0 (kap cG cB N)).g1.map φ.f).length) := by
    rw [len_g1 w K Z φ S0 cG cB N]
    exact hmon
  obtain ⟨E, hE⟩ := LevelPick.fac_level K (qRing intR intZT w) φ Z (dSeq S0 (kap cG cB N)) hH d hmon' x
  refine ⟨E, ?_⟩
  rw [← MonicDiv.ev_ext (qRing intR intZT w) x _ _ hmap, hE, hm]
  all_goals rfl

/-- **the level factors of consecutive steps agree modulo ℓ^(cG+N+1) at every point.** -/
theorem hGc_level (j : Nat) (hm : φ.f m = (iota intR intZT w).f (Int.ofNat (j + 1 + 1))) (N : Nat)
    (x : QT intR intZT w) :
    Exists fun E : QT intR intZT w => ev (qRing intR intZT w) (GL w K Z φ S0 cG cB (N + 1)) x
      = (qRing intR intZT w).add (ev (qRing intR intZT w) (GL w K Z φ S0 cG cB N) x)
        ((qRing intR intZT w).mul ((iota intR intZT w).f (Int.ofNat (pm2 j (cG + N) + 1 + 1))) E) := by
  have hkn : kap cG cB N ≤ kap cG cB (N + 1) := by
    rw [kap_succ]
    exact Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)
  obtain ⟨E, hE⟩ := LevelPick.compat_level K (qRing intR intZT w) φ Z S0 (kap cG cB N) (kap cG cB (N + 1)) hkn x
  rw [hm] at hE
  have hE2 := LevelPick.mod_low (qRing intR intZT w) ((iota intR intZT w).f (Int.ofNat (j + 1 + 1))) _ _ E
    (cG + N + 1) (cB + N + 1 + 1) hE
  refine ⟨(qRing intR intZT w).mul (pw (qRing intR intZT w) ((iota intR intZT w).f (Int.ofNat (j + 1 + 1))) (cB + N + 1 + 1)) E, ?_⟩
  rw [pm2_eq, ← RootDichM.pw_layer w (j + 1 + 1) (cG + N + 1)]
  exact hE2

/-- **exactly r indices pass at every step, the same ones, for the level factors.** -/
theorem pick_level (hw : 1 ≤ w.length) (Zq : ZTest (qRing intR intZT w)) (j : Nat)
    (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (p : List Int)
    (hI : ResField.Irr (ZMod.ring (j + 1)) (ZpField.zpField j hpr) (p.map (IntRed.rho (j + 1)).f))
    (f' : Nat) (hφ' : MonicD.MonicD intR (p ++ [intR.one]) (f' + 1)) (e' : Nat) (hdeg : (e' + 1) * (f' + 1) ≤ w.length)
    (F U V W : QT intR intZT w)
    (hG : (qRing intR intZT w).add
      (pw (qRing intR intZT w) (qred intR intZT w (mk intR intZT (p ++ [intR.one]))) (e' + 1))
      ((qRing intR intZT w).mul ((iota intR intZT w).f (Int.ofNat (j + 1 + 1))) F) = (qRing intR intZT w).zero)
    (hB : (qRing intR intZT w).add ((qRing intR intZT w).mul F U)
      ((qRing intR intZT w).mul (qred intR intZT w (mk intR intZT (p ++ [intR.one]))) V)
      = (qRing intR intZT w).add (qRing intR intZT w).one
        ((qRing intR intZT w).mul ((iota intR intZT w).f (Int.ofNat (j + 1 + 1))) W))
    (h : List Int) (hH : φ.f H = (qRing intR intZT w).zero)
    (hm : φ.f m = (iota intR intZT w).f (Int.ofNat (j + 1 + 1)))
    (hmap : Ext (qRing intR intZT w) (hS.map φ.f) (h.map (iota intR intZT w).f)) (d : Nat)
    (hmon : MonicD (qRing intR intZT w) (hS.map φ.f) (d + r))
    (rs : Nat → Nat → List Int) (l : List Nat) (hr : ∀ i, i ∈ l → AlgClos.RootSeq (j + 2) h (w ++ [intR.one]) (rs i))
    (hab : r + d = l.length) (l' D : Nat)
    (hcP : ∀ K, Exists fun c : Nat => pm2 j (cG + K) + 1 + 1 = (l' + 2) ^ ((D + 1) ^ tri (r + 1)) * c)
    (hcQ : ∀ K, Exists fun c : Nat => pm2 j (cB + K) + 1 + 1 = (l' + 2) ^ ((D + 1) ^ tri (d + 1)) * c)
    (hlG : ∀ N, AllPair (qRing intR intZT w)
      ((iota intR intZT w).f (Int.ofNat ((l' + 2) ^ ((D + 1) ^ tri (r + 1)))))
      ((iota intR intZT w).f (Int.ofNat (D + 1))) (l.map fun i => qred intR intZT w (mk intR intZT (rs i (idx cG cB N)))))
    (hlB : ∀ N, AllPair (qRing intR intZT w)
      ((iota intR intZT w).f (Int.ofNat ((l' + 2) ^ ((D + 1) ^ tri (d + 1)))))
      ((iota intR intZT w).f (Int.ofNat (D + 1))) (l.map fun i => qred intR intZT w (mk intR intZT (rs i (idx cG cB N))))) :
    (∀ N, (filt (fun i => pT (fun N => pm2 j (cG + N)) w (GL w K Z φ S0 cG cB N) N
        (qred intR intZT w (mk intR intZT (rs i (idx cG cB N))))) l).length = r) ∧
      ∀ N i, i ∈ l → pT (fun N => pm2 j (cG + N)) w (GL w K Z φ S0 cG cB N) N
          (qred intR intZT w (mk intR intZT (rs i (idx cG cB N))))
        = pT (fun N => pm2 j (cG + N)) w (GL w K Z φ S0 cG cB 0) 0 (qred intR intZT w (mk intR intZT (rs i (idx cG cB 0)))) :=
  RootIdxV.pick_idx_intV w hw Zq l' D (fun N => pm2 j (cG + N)) (fun N => pm2 j (cB + N))
    (GL w K Z φ S0 cG cB) (BL w K Z φ S0 cG cB d) (fun i N => qred intR intZT w (mk intR intZT (rs i (idx cG cB N))))
    l r d r d
    (fun N => (congrArg (coef (qRing intR intZT w) (GL w K Z φ S0 cG cB N)) (len_g1 w K Z φ S0 cG cB N)).symm.trans
      (LevelPick.coef_cap (qRing intR intZT w) (qRing intR intZT w).one _))
    (fun N => (congrArg (coef (qRing intR intZT w) (BL w K Z φ S0 cG cB d N))
        (MonicD.len_firstN (qRing intR intZT w) d _)).symm.trans
      (LevelPick.coef_cap (qRing intR intZT w) (qRing intR intZT w).one _))
    (fun N => (LevelPick.len_cap _ _).trans (congrArg Nat.succ (len_g1 w K Z φ S0 cG cB N)))
    (fun _ => (LevelPick.len_cap _ _).trans (congrArg Nat.succ (MonicD.len_firstN (qRing intR intZT w) d _)))
    hab
    (RootDichV.dich_idxV j hpr w p hI f' hφ' e' hdeg F U V W hG hB h cG cB (fun _ => 1)
      (GL w K Z φ S0 cG cB) (BL w K Z φ S0 cG cB d) rs l hr
      (fun N x => hfac_level w K Z φ S0 cG cB j h hH hm hmap d hmon N x))
    (fun N => RootShift.hP_shift j cG N)
    (fun N _ _ => hGc_level w K Z φ S0 cG cB j hm N _)
    (fun N i hi => RootSeqQ.hcomp_root w h j cG cB (rs i) (hr i hi) N)
    hcP hcQ hlG hlB

end

end RootPickV

#print axioms RootPickV.kap
#print axioms RootPickV.kap_succ
#print axioms RootPickV.len_map
#print axioms RootPickV.GL
#print axioms RootPickV.BL
#print axioms RootPickV.len_g1
#print axioms RootPickV.hfac_level
#print axioms RootPickV.hGc_level
#print axioms RootPickV.pick_level

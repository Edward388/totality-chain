/-
  lang/RootPickF — the consistent choice of roots of a level factor with the moduli and pair hypotheses supplied
  (LGL P2d-0, T4, K7c, MG9d-3c-3h, toward the roots of the layer polynomial in Tower.galois). In
  lang/RootPickV.pick_level the step constants cG, cB are free; choosing cG + 1 = (D+1)^tri(r+1) and
  cB + 1 = (D+1)^tri(d+1) (lang/HSplitE.pow_form):
    * the moduli ℓ^(cG+K+1), ℓ^(cB+K+1) are multiples of ℓ^((D+1)^tri(r+1)), ℓ^((D+1)^tri(d+1)) (mod_G, as in
      lang/RootShift.hc_shift);
    * the sampled precision idx N splits as (cG + 1) + e_N and as (cB + 1) + e′_N (idx_G, idx_B), so pair relations
      b (s_i − s_i2) = ι(D+1) + ι(ℓ^N) E between the root sequences of distinct indices of a repetition-free list
      give the pair hypotheses (pair_G, by lang/PairIdx.allPair_pow).
  Hence, from the Dedekind layer, the Hensel states and pairwise related root sequences alone, there are step
  constants for which exactly r indices pass at every step, the same ones (pick_final).
    mod_G, idx_G, idx_B, pair_G, pick_final
  Lean 4 core plus lang/RootPickV, lang/PairIdx; proofs by hand (lib_nat), no axioms.
-/
import lang.RootPickV
import lang.PairIdx
import lib.Semi

namespace RootPickF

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
open MonicD (MonicD)
open RootDichM (pm2 pm2_eq)
open RootSeqQ (idx)
open RootFix (pT)
open PairIdx (DistL)

/-- **the moduli are multiples of ℓ^(c+1).** -/
theorem mod_G (j c : Nat) (K : Nat) : Exists fun t : Nat => pm2 j (c + K) + 1 + 1 = (j + 2) ^ (c + 1) * t := by
  refine ⟨(j + 2) ^ K, ?_⟩
  rw [pm2_eq]
  show (j + 2) ^ (c + K) * (j + 2) = (j + 2) ^ c * (j + 2) * (j + 2) ^ K
  rw [RootShift.pw_split (j + 2) c K]
  generalize (j + 2) ^ c = A
  generalize (j + 2) ^ K = B
  lib_nat

theorem idx_G (cG cB N : Nat) : cG + 1 + (N + (cB + N + 1) + 1) = idx cG cB N := by
  show _ = cG + N + 1 + (cB + N + 1) + 1
  lib_nat

theorem idx_B (cG cB N : Nat) : cB + 1 + (cG + N + 1 + N + 1) = idx cG cB N := by
  show _ = cG + N + 1 + (cB + N + 1) + 1
  lib_nat

/-- **pair relations at every precision give the pair hypothesis modulo ℓ^K0 at precision K0 + e.** -/
theorem pair_G (w : List Int) (j D K0 e : Nat) (s : Nat → Nat → QT intR intZT w) (l : List Nat) (hd : DistL l)
    (hrel : ∀ i i2, i ∈ l → i2 ∈ l → (i = i2 → False) → ∀ N, Exists fun b : QT intR intZT w => Exists fun E : QT intR intZT w =>
      (qRing intR intZT w).mul b ((qRing intR intZT w).add (s i N) ((qRing intR intZT w).neg (s i2 N)))
        = (qRing intR intZT w).add ((iota intR intZT w).f (Int.ofNat (D + 1)))
          ((qRing intR intZT w).mul ((iota intR intZT w).f (Int.ofNat ((j + 2) ^ N))) E)) :
    AllPair (qRing intR intZT w) ((iota intR intZT w).f (Int.ofNat ((j + 2) ^ K0)))
      ((iota intR intZT w).f (Int.ofNat (D + 1))) (l.map fun i => s i (K0 + e)) :=
  PairIdx.allPair_pow w (j + 2) K0 e ((iota intR intZT w).f (Int.ofNat (D + 1))) (fun i => s i (K0 + e)) l
    (fun i i2 hi hi2 hne => hrel i i2 hi hi2 hne (K0 + e)) l hd (fun _ hi => hi)

section
variable (w : List Int) {S : Type} (K : CRing S) (Z : ZTest K) (φ : RHom K (qRing intR intZT w))
  {hS a b : List S} {m H : S} {r : Nat} (S0 : DSt K Z hS a b m H r 0)

/-- **from pairwise related root sequences: step constants for which exactly r indices pass at every step.** -/
theorem pick_final (hw : 1 ≤ w.length) (Zq : ZTest (qRing intR intZT w)) (j : Nat)
    (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (p : List Int)
    (hI : ResField.Irr (ZMod.ring (j + 1)) (ZpField.zpField j hpr) (p.map (IntRed.rho (j + 1)).f))
    (f' : Nat) (hφ' : MonicD intR (p ++ [intR.one]) (f' + 1)) (e' : Nat) (hdeg : (e' + 1) * (f' + 1) ≤ w.length)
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
    (hab : r + d = l.length) (D : Nat) (hd : DistL l)
    (hrel : ∀ i i2, i ∈ l → i2 ∈ l → (i = i2 → False) → ∀ N, Exists fun b : QT intR intZT w => Exists fun E : QT intR intZT w =>
      (qRing intR intZT w).mul b ((qRing intR intZT w).add (qred intR intZT w (mk intR intZT (rs i N)))
          ((qRing intR intZT w).neg (qred intR intZT w (mk intR intZT (rs i2 N)))))
        = (qRing intR intZT w).add ((iota intR intZT w).f (Int.ofNat (D + 1)))
          ((qRing intR intZT w).mul ((iota intR intZT w).f (Int.ofNat ((j + 2) ^ N))) E)) :
    Exists fun cG : Nat => Exists fun cB : Nat =>
      (∀ N, (filt (fun i => pT (fun N => pm2 j (cG + N)) w (RootPickV.GL w K Z φ S0 cG cB N) N
          (qred intR intZT w (mk intR intZT (rs i (idx cG cB N))))) l).length = r) ∧
        ∀ N i, i ∈ l → pT (fun N => pm2 j (cG + N)) w (RootPickV.GL w K Z φ S0 cG cB N) N
            (qred intR intZT w (mk intR intZT (rs i (idx cG cB N))))
          = pT (fun N => pm2 j (cG + N)) w (RootPickV.GL w K Z φ S0 cG cB 0) 0
            (qred intR intZT w (mk intR intZT (rs i (idx cG cB 0)))) := by
  obtain ⟨cG, hcG⟩ := HSplitE.pow_form D (tri (r + 1))
  obtain ⟨cB, hcB⟩ := HSplitE.pow_form D (tri (d + 1))
  have hcP : ∀ K, Exists fun c : Nat => pm2 j (cG + K) + 1 + 1 = (j + 2) ^ ((D + 1) ^ tri (r + 1)) * c := by
    rw [hcG]
    exact mod_G j cG
  have hcQ : ∀ K, Exists fun c : Nat => pm2 j (cB + K) + 1 + 1 = (j + 2) ^ ((D + 1) ^ tri (d + 1)) * c := by
    rw [hcB]
    exact mod_G j cB
  have hlG : ∀ N, AllPair (qRing intR intZT w)
      ((iota intR intZT w).f (Int.ofNat ((j + 2) ^ ((D + 1) ^ tri (r + 1)))))
      ((iota intR intZT w).f (Int.ofNat (D + 1))) (l.map fun i => qred intR intZT w (mk intR intZT (rs i (idx cG cB N))))
    := fun N => by
      rw [hcG, ← idx_G cG cB N]
      exact pair_G w j D (cG + 1) (N + (cB + N + 1) + 1) (fun i N => qred intR intZT w (mk intR intZT (rs i N))) l hd hrel
  have hlB : ∀ N, AllPair (qRing intR intZT w)
      ((iota intR intZT w).f (Int.ofNat ((j + 2) ^ ((D + 1) ^ tri (d + 1)))))
      ((iota intR intZT w).f (Int.ofNat (D + 1))) (l.map fun i => qred intR intZT w (mk intR intZT (rs i (idx cG cB N))))
    := fun N => by
      rw [hcB, ← idx_B cG cB N]
      exact pair_G w j D (cB + 1) (cG + N + 1 + N + 1) (fun i N => qred intR intZT w (mk intR intZT (rs i N))) l hd hrel
  exact ⟨cG, cB, RootPickV.pick_level w K Z φ S0 cG cB hw Zq j hpr p hI f' hφ' e' hdeg F U V W hG hB h hH hm hmap d hmon
    rs l hr hab j D hcP hcQ hlG hlB⟩

end

end RootPickF

#print axioms RootPickF.mod_G
#print axioms RootPickF.idx_G
#print axioms RootPickF.idx_B
#print axioms RootPickF.pair_G
#print axioms RootPickF.pick_final

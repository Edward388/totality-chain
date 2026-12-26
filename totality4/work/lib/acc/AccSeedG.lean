/-
  lib/acc/AccSeedG.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, window-5 request TLA9f): the seed list of
  AccSeedD for any finite-field data G, not only the Kummer tower ffD. seedG G e B t q is the coefficient-vector list of
  G; seedG_ok: if G has characteristic q + 1 (G.p1 = q) and (q + 1)^(e + 1) elements, then SeedOK e B t (seedG G e B t q) q.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSeedD

namespace LibAccSeedG
open DetChain LibRing LibPoly LibDist LibMod LibZp LibAccSmallBias LibAccFqRounds LibAccFqOr LibAccFqGate LibAccUnion
  LibAccGatePolL LibAccLayerC LibAccTopMajC LibAccUnionL LibAccFqLayer LibAccFqShape LibAccShortSize LibAccGoodSeed
  LibAccProdBad LibAccMixedMaj LibAccSumFold LibAccMixedField LibAccClosedField LibAccClosedArith LibAccFqData
  LibKumTower LibAccSymClosedP LibAccToLCGL LibAccPrimeList LibAccFieldTowerD LibAccFactorD LibAccMixedSeeds LibKumTowerList

/-- the seed list of any finite-field data G. -/
def seedG {T : Type} (G : FFData T) (e B t q : Nat) : List (List (List Nat)) :=
  letI : DecidableEq T := G.dec
  mapL (vecsT G.K q (e + 1) B) (tupL (prodL G.els G.els) t)

/-- **Good seeds from any field of size (q + 1)^(e + 1).** -/
theorem seedG_ok {T : Type} (G : FFData T) (e B t q : Nat) (hq1 : 1 ≤ q) (hp : Prime1 q) (hp1 : G.p1 = q)
    (hsz : usz G + 1 = (q + 1) ^ (e + 1)) : SeedOK e B t (seedG G e B t q) q := by
  letI : DecidableEq T := G.dec
  show SeedOK e B t (mapL (vecsT G.K q (e + 1) B) (tupL (prodL G.els G.els) t)) q
  have hc : castN G.K (q + 1) = G.K.zero := by rw [← hp1]; exact G.hch
  have hF : ∀ a : T, pw G.K a ((q + 1) ^ (e + 1)) = a := by
    have h := fq_hF G e (by rw [hp1]; exact hsz)
    rw [hp1] at h; exact h
  have hlen : G.els.length = (q + 1) ^ (e + 1) := by rw [fq_len]; exact hsz
  obtain ⟨q', hq'⟩ : ∃ q', q = q' + 1 :=
    match Nat.le.dest hq1 with
    | ⟨q', h⟩ => ⟨q', (h.symm.trans (Nat.add_comm 1 q'))⟩
  refine ⟨field_tupB G.K q hp hc G.nozd G.one_ne e hF B t G.els, ?_, fun vals gs hg => ?_⟩
  · rw [field_cnt, len_tup, cnt_prodL, hlen]
  · have h := field_bad G.K q hp hc G.nozd G.one_ne q' hq' e hF vals B B (B * G.els.length + G.els.length * (q + 1) ^ e)
      (Nat.le_refl B) G.els G.dist t (Nat.le_add_right _ _) gs hg
    rw [hlen] at h; exact h

/-- the tower seeds are the special case G = ffD. -/
theorem seedF_eq (e B t q : Nat) (hp : Prime1 q) : LibAccSeedD.seedF e B t q hp = seedG (ffD q hp (e + 1)).2 e B t q := rfl

end LibAccSeedG

#print axioms LibAccSeedG.seedG_ok
#print axioms LibAccSeedG.seedF_eq

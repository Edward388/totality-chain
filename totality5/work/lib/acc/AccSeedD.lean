/-
  lib/acc/AccSeedD.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, connection C2a): the seed lists of
  AccMixedSeeds as one function. seedD e B t q is the coefficient-vector list of the field ffD q (e + 1) when q + 1 is
  prime (tested by lpk (q + 1) + 2 = q + 1), and [] otherwise; seedD_ok: SeedOK e B t (seedD e B t q) q for every prime
  q + 1, the constructive replacement of mixed_seeds.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldTowerD
import lib.acc.AccMixedSem

namespace LibAccSeedD
open DetChain LibRing LibPoly LibDist LibMod LibZp LibAccSmallBias LibAccFqRounds LibAccFqOr LibAccFqGate LibAccUnion
  LibAccGatePolL LibAccLayerC LibAccTopMajC LibAccUnionL LibAccFqLayer LibAccFqShape LibAccShortSize LibAccGoodSeed
  LibAccProdBad LibAccMixedMaj LibAccSumFold LibAccMixedField LibAccClosedField LibAccClosedArith LibAccFqData
  LibKumTower LibAccSymClosedP LibAccToLCGL LibAccPrimeList LibAccFieldTowerD LibAccFactorD LibAccMixedSeeds LibKumTowerList

theorem pr_of (q : Nat) (h1 : 1 ≤ q) (he : LibAccFactorD.lpk (q + 1) + 2 = q + 1) : Prime1 q :=
  LibPrimeB.prime1_of_prime (he ▸ LibAccFactorD.prime_lpk (q + 1) (Nat.succ_le_succ h1))

/-- the seed list of q from the field of size (q + 1)^(e + 1). -/
def seedF (e B t q : Nat) (hp : Prime1 q) : List (List (List Nat)) :=
  letI : DecidableEq (ffD q hp (e + 1)).1 := (ffD q hp (e + 1)).2.dec
  mapL (vecsT (ffD q hp (e + 1)).2.K q (e + 1) B) (tupL (prodL (ffD q hp (e + 1)).2.els (ffD q hp (e + 1)).2.els) t)

/-- **The seed function.** -/
def seedD (e B t q : Nat) : List (List (List Nat)) :=
  match Nat.decLe 1 q with
  | isFalse _ => []
  | isTrue h1 => match Nat.decEq (LibAccFactorD.lpk (q + 1) + 2) (q + 1) with
    | isFalse _ => []
    | isTrue he => seedF e B t q (pr_of q h1 he)

theorem seedF_ok (e B t q : Nat) (hq1 : 1 ≤ q) (hp : Prime1 q) : SeedOK e B t (seedF e B t q hp) q := by
  obtain ⟨hp1, hsz⟩ := ff_spec q hq1 hp (e + 1) (Nat.le_add_left 1 e)
  unfold seedF
  generalize ffD q hp (e + 1) = TG at hp1 hsz ⊢
  obtain ⟨T, G⟩ := TG
  letI : DecidableEq T := G.dec
  show SeedOK e B t (mapL (vecsT G.K q (e + 1) B) (tupL (prodL G.els G.els) t)) q
  letI : DecidableEq T := G.dec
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

theorem lpk_prime (q : Nat) (hq1 : 1 ≤ q) (hp : Prime1 q) : LibAccFactorD.lpk (q + 1) + 2 = q + 1 := by
  have hd := (LibAccFactorD.lpk_dvd (q + 1) (Nat.succ_le_succ hq1)).2
  cases hp _ hd with
  | inl h => exact Nat.noConfusion (Nat.succ.inj h)
  | inr h => exact h

/-- **Every listed prime gets good seeds.** -/
theorem seedD_ok (e B t q : Nat) (hq : 1 ≤ q ∧ Prime1 q) : SeedOK e B t (seedD e B t q) q := by
  show SeedOK e B t (match Nat.decLe 1 q with
    | isFalse _ => []
    | isTrue h1 => match Nat.decEq (LibAccFactorD.lpk (q + 1) + 2) (q + 1) with
      | isFalse _ => []
      | isTrue he => seedF e B t q (pr_of q h1 he)) q
  cases Nat.decLe 1 q with
  | isFalse h => exact absurd hq.1 h
  | isTrue h1 =>
    cases Nat.decEq (LibAccFactorD.lpk (q + 1) + 2) (q + 1) with
    | isFalse h => exact absurd (lpk_prime q hq.1 hq.2) h
    | isTrue he => exact seedF_ok e B t q hq.1 _

theorem seeds_ok (e B t : Nat) (qs : List Nat) (hP : AllPr qs) :
    ∀ q, MemN q qs → SeedOK e B t (seedD e B t q) q :=
  fun q hm => seedD_ok e B t q (LibAccMixedSem.allPr_mem qs q hP hm)

end LibAccSeedD

#print axioms LibAccSeedD.pr_of
#print axioms LibAccSeedD.seedF_ok
#print axioms LibAccSeedD.lpk_prime
#print axioms LibAccSeedD.seedD_ok
#print axioms LibAccSeedD.seeds_ok

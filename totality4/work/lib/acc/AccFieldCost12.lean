/-
  lib/acc/AccFieldCost12.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F12: the counted seed
  function seedDC (the prime test of seedD counted as q + 2 trial steps, then seedQC), its value seedD (seedDC_val),
  and a bound free of the primality proof: with f = e + 1 ≤ 2^K, S = (q+1)^((2f)^K), E = (2f)^K,
      cost ≤ 1 + (q + 2) + f·(Xb S E f + 1) + S·((q+1)^f + 1) + seed-tuple terms                 (seedDC_le)
    Xb_mono, ff_bound, seedDC, seedDC_val, seedDC_le
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost11

namespace LibAccFieldCost12
open LibKumTower LibKumTowerList LibAccFieldTowerD LibAccFieldCost5 LibAccFieldCost7 LibAccFieldCost8 LibAccFieldCost9
  LibAccFieldCost10 LibAccFieldCost11 LibAccSatCostB4 LibAccSeedD

theorem Xb_mono {S E N S' E' : Nat} (hS : S ≤ S') (hE : E ≤ E') : Xb S E N ≤ Xb S' E' N := by
  unfold Xb
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left N hS) 2)
    (Nat.mul_le_mul hS (Nat.add_le_add_right (Nat.mul_le_mul_right _ hE) 2)))
    (Nat.mul_le_mul hS (Nat.add_le_add_right hS 3))

/-- the field-build bound free of the primality proof. -/
def ffB (q f K : Nat) : Nat :=
  f * (Xb ((q + 1) ^ ((2 * f) ^ K)) ((2 * f) ^ K) f + 1) + (q + 1) ^ ((2 * f) ^ K) * ((q + 1) ^ f + 1)

theorem ff_bound (q : Nat) (hq : 1 ≤ q) (hp : LibZp.Prime1 q) (f K : Nat) (hf : 1 ≤ f) (hK : f ≤ 2 ^ K) :
    ffCost q hp f ≤ ffB q f K := by
  have hb := base_spec q hq hp
  have hd := deg_spec (baseD q hp).2 hb.2 f f (Nat.le_refl f) hf
  have hS := top_sz q hq hp f K hf hK
  have hE : (degD (baseD q hp).2 f f).2.e ≤ (2 * f) ^ K := by
    refine Nat.le_trans (LibAccFieldCost1.degD_e_le (baseD q hp).2 f f) ?_
    rw [hb.2, Nat.one_mul]
    exact LibAccFieldCost2.TD_le K f f hf hK
  refine Nat.le_trans (ffCost_top q hp f) ?_
  rw [hd.1, hb.1]
  unfold ffB
  exact Nat.add_le_add (Nat.mul_le_mul_left f (Nat.add_le_add_right (Xb_mono hS hE) 1))
    (Nat.mul_le_mul_right _ hS)

/-- the tuple part of the seed cost. -/
def tupB (e B t q : Nat) : Nat :=
  (q + 1) ^ (e + 1) + (2 * ((q + 1) ^ (e + 1) * (q + 1) ^ (e + 1)) +
      2 * (t + 1) * ((q + 1) ^ (e + 1) * (q + 1) ^ (e + 1)) ^ t +
      ((q + 1) ^ (e + 1) * (q + 1) ^ (e + 1)) ^ t * (t * (B * Cc q (e + 1) B) + 1))

/-- the counted seed function. -/
def seedDC (e B t q : Nat) : List (List (List Nat)) × Nat :=
  match Nat.decLe 1 q with
  | isFalse _ => ([], 1)
  | isTrue h1 => match Nat.decEq (LibAccFactorD.lpk (q + 1) + 2) (q + 1) with
    | isFalse _ => ([], 1 + (q + 2))
    | isTrue he => ((seedQC e B t q (pr_of q h1 he)).1, 1 + (q + 2) + (seedQC e B t q (pr_of q h1 he)).2)

theorem seedDC_val (e B t q : Nat) : (seedDC e B t q).1 = seedD e B t q := by
  unfold seedDC seedD
  cases Nat.decLe 1 q with
  | isFalse _ => rfl
  | isTrue h1 =>
    cases Nat.decEq (LibAccFactorD.lpk (q + 1) + 2) (q + 1) with
    | isFalse _ => rfl
    | isTrue he => exact seedQC_val e B t q (pr_of q h1 he)

/-- **The seed cost of q, free of the primality proof.** -/
theorem seedDC_le (e B t q K : Nat) (hK : e + 1 ≤ 2 ^ K) :
    (seedDC e B t q).2 ≤ 1 + (q + 2) + (ffB q (e + 1) K + tupB e B t q) := by
  unfold seedDC
  cases Nat.decLe 1 q with
  | isFalse _ =>
    show 1 ≤ 1 + (q + 2) + (ffB q (e + 1) K + tupB e B t q)
    exact Nat.le_trans (Nat.le_add_right 1 (q + 2)) (Nat.le_add_right _ _)
  | isTrue h1 =>
    cases Nat.decEq (LibAccFactorD.lpk (q + 1) + 2) (q + 1) with
    | isFalse _ => exact Nat.le_add_right _ _
    | isTrue he =>
      have hs := seedQC_le e B t q h1 (pr_of q h1 he)
      have hf := ff_bound q h1 (pr_of q h1 he) (e + 1) K (Nat.succ_pos e) hK
      exact Nat.add_le_add_left (Nat.le_trans hs (Nat.add_le_add_right hf _)) _

end LibAccFieldCost12

#print axioms LibAccFieldCost12.Xb_mono
#print axioms LibAccFieldCost12.ff_bound
#print axioms LibAccFieldCost12.seedDC_val
#print axioms LibAccFieldCost12.seedDC_le

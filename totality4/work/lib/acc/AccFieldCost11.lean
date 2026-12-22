/-
  lib/acc/AccFieldCost11.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F11: the seed list of
  one prime, counted from scratch. seedQC e B t q builds the field ffD q (e + 1) (ffCost) and then the counted seed list
  on codes (seedFC, AccSatCostB21); its value is the seed list seedF of AccSeedD (seedQC_val), and with
  Q = (q + 1)^(e + 1) field elements its cost is at most
      ffCost q (e+1) + Q + 2Q² + 2(t + 1)(Q²)^t + (Q²)^t·(t·(B·Cc q (e+1) B) + 1)               (seedQC_le)
  so the seed cost is the field build plus a polynomial in Q^t.
    cnt_len, seedQC, seedQC_val, seedQC_le
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost10
import lib.acc.AccSatCostB21

namespace LibAccFieldCost11
open LibKumTower LibKumTowerList LibAccFieldTowerD LibAccFieldCost5 LibAccProdBad LibAccSmallBias LibAccSatCostB21
  LibAccSatCostB4 LibAccSeedD

theorem cnt_len {A : Type} : ∀ V : List A, cntL V = V.length
  | [] => rfl
  | _ :: l => by
    show 1 + sumS (fun _ => 1) l = l.length + 1
    have ih : sumS (fun _ => 1) l = l.length := cnt_len l
    rw [ih]; exact Nat.add_comm 1 _

/-- the counted seed list of one prime. -/
def seedQC (e B t q : Nat) (hp : LibZp.Prime1 q) : List (List (List Nat)) × Nat :=
  ((seedFC (ffD q hp (e + 1)).2 q (e + 1) B t).1, ffCost q hp (e + 1) + (seedFC (ffD q hp (e + 1)).2 q (e + 1) B t).2)

theorem seedQC_val (e B t q : Nat) (hp : LibZp.Prime1 q) : (seedQC e B t q hp).1 = seedF e B t q hp :=
  seedFC_val (ffD q hp (e + 1)).2 q (e + 1) B t

/-- **The seed cost of one prime.** -/
theorem seedQC_le (e B t q : Nat) (hq : 1 ≤ q) (hp : LibZp.Prime1 q) :
    (seedQC e B t q hp).2 ≤ ffCost q hp (e + 1) + ((q + 1) ^ (e + 1) + (2 * ((q + 1) ^ (e + 1) * (q + 1) ^ (e + 1)) +
      2 * (t + 1) * ((q + 1) ^ (e + 1) * (q + 1) ^ (e + 1)) ^ t +
      ((q + 1) ^ (e + 1) * (q + 1) ^ (e + 1)) ^ t * (t * (B * Cc q (e + 1) B) + 1))) := by
  have hs := (ff_spec q hq hp (e + 1) (Nat.succ_pos e)).2
  have hc : cntL (ffD q hp (e + 1)).2.els = (q + 1) ^ (e + 1) := by
    rw [cnt_len, ← len_units]; exact hs
  have hm : 1 ≤ cntL (ffD q hp (e + 1)).2.els := by
    rw [hc]; exact LibAccFieldCost2.pow_pos1 (q + 1) (Nat.succ_pos q) (e + 1)
  have h := seedFC_le (ffD q hp (e + 1)).2 q (e + 1) B t hm
  rw [hc] at h
  exact Nat.add_le_add_left h _

end LibAccFieldCost11

#print axioms LibAccFieldCost11.cnt_len
#print axioms LibAccFieldCost11.seedQC_val
#print axioms LibAccFieldCost11.seedQC_le

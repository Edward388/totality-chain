/-
  lib/acc/AccSubsK.lean — T46 shared library, P vs NP cell 5' (round 244, route (ii) for moduli 3^j): the list of
  AND-k-subsets of a list of AF formulas (subsK l k: one AND gate per k-subset of the children, built as nested
  AND-pairs), and its count: for every assignment the number of true entries is C(n, k) where n is the number of true
  children (cnt_subsK). It keeps MOD-3-only formulas (modL_subsK), fan-in ≤ K for K ≥ 2 (fanL_subsK), and adds at
  most k + 1 to the depth (dpL_subsK). This generalizes AccMod9.pairs/trip to every k (the MOD 3^j removal needs k = 3^i).
    subsK, cnt_subsK, modL_subsK, fanL_subsK, dpL_subsK
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccT9Low

namespace LibAccSubsK
open Found.Pnp815 LibAccBinom LibAccMod9 LibAccT9 LibAccT9Low LibAccF3Ap LibAccEwAF2 LibAccEwAF3 LibAccEwAF4

def subsK : AFL → Nat → AFL
  | .nil, 0 => .cons (.andG .nil) .nil
  | .nil, _ + 1 => .nil
  | .cons _ _, 0 => .cons (.andG .nil) .nil
  | .cons f l, k + 1 => appL (mapA f (subsK l k)) (subsK l (k + 1))

/-- **The number of true AND-k-subsets is C(n, k).** -/
theorem cnt_subsK (x : Nat → Bool) : ∀ (l : AFL) (k : Nat), cntN x (subsK l k) = ch (cntN x l) k
  | .nil, 0 => rfl
  | .nil, _ + 1 => rfl
  | .cons f l, 0 => by
    show 0 + 1 = ch (cntN x (.cons f l)) 0
    rw [LibAccLucas3.ch_zero_r]
  | .cons f l, k + 1 => by
    show cntN x (appL (mapA f (subsK l k)) (subsK l (k + 1))) =
      ch (match evA x f with | true => cntN x l + 1 | false => cntN x l) (k + 1)
    rw [cnt_app, cnt_subsK x l (k + 1)]
    cases hf : evA x f with
    | true =>
      rw [cnt_mapT x f hf, cnt_subsK x l k]
      rfl
    | false =>
      rw [cnt_mapF x f hf]
      exact Nat.zero_add _

theorem modL_subsK : ∀ (l : AFL) (k : Nat), ModP3L l → ModP3L (subsK l k)
  | .nil, 0, _ => ⟨trivial, trivial⟩
  | .nil, _ + 1, _ => trivial
  | .cons _ _, 0, _ => ⟨trivial, trivial⟩
  | .cons f l, k + 1, h => modL_app _ _ (modL_mapA f h.1 _ (modL_subsK l k h.2)) (modL_subsK l (k + 1) h.2)

theorem fanL_subsK (K : Nat) (hK : 2 ≤ K) : ∀ (l : AFL) (k : Nat), FanKL K l → FanKL K (subsK l k)
  | .nil, 0, _ => ⟨⟨Nat.zero_le _, trivial⟩, trivial⟩
  | .nil, _ + 1, _ => trivial
  | .cons _ _, 0, _ => ⟨⟨Nat.zero_le _, trivial⟩, trivial⟩
  | .cons f l, k + 1, h =>
    fanL_app K _ _ (fanL_mapA K hK f h.1 _ (fanL_subsK K hK l k h.2)) (fanL_subsK K hK l (k + 1) h.2)

/-- **AND-k-subsets add at most k + 1 to the depth.** -/
theorem dpL_subsK (B : Nat) : ∀ (l : AFL) (k : Nat), dpL l ≤ B → dpL (subsK l k) ≤ B + k + 1
  | .nil, 0, _ => max_le _ _ _ (Nat.succ_le_succ (Nat.zero_le _)) (Nat.zero_le _)
  | .nil, _ + 1, _ => Nat.zero_le _
  | .cons _ _, 0, _ => max_le _ _ _ (Nat.succ_le_succ (Nat.zero_le _)) (Nat.zero_le _)
  | .cons f l, k + 1, h => by
    have h1 := (dpL_le f l B h).1
    have h2 := (dpL_le f l B h).2
    refine dpL_app _ _ _ ?_ (dpL_subsK B l (k + 1) h2)
    exact dpL_mapA f (B + k + 1) (Nat.le_trans h1 (Nat.le_trans (Nat.le_add_right B k) (Nat.le_succ _))) _ (dpL_subsK B l k h2)

end LibAccSubsK

#print axioms LibAccSubsK.cnt_subsK
#print axioms LibAccSubsK.modL_subsK
#print axioms LibAccSubsK.fanL_subsK
#print axioms LibAccSubsK.dpL_subsK

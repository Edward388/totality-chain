/-
  lib/acc/AccT9Low.lean — T46 shared library, P vs NP cell 5' (round 242, route (ii) for moduli 3^j): the depth of the
  MOD 9 removal and **Smolensky's lower bound for moduli {3, 9}**. dpA (t9 f) ≤ 4·dpA f (dp_t9: a MOD 9 gate becomes
  OR over MOD 3 over AND over AND); hence if an AF formula f whose MOD gates have modulus 3 or 9, with OR/AND fan-in
  ≤ K (K ≥ 2) and depth h, computes the parity of 2m bits, then for every t ≥ 1 with 16((2t)^(4h) + 1)² ≤ 3m + 1,
  3^t ≤ 4 · szA (t9 f) (smol_lower9). (The size of t9 f is bounded separately.)
    dpL_le, dpL_app, dp_andP, dpL_mapA, dpL_pairs, dpL_trip, dp_t9, dpL_tL, smol_lower9
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccT9

namespace LibAccT9Low
open Found.Pnp815 LibAccMod9 LibAccT9 LibAccF3Ap LibAccF3Par LibAccF3Lower LibAccEwAF2 LibAccEwAF3 LibAccEwAF4

theorem dpL_le (f : AF) (l : AFL) (B : Nat) (h : dpL (.cons f l) ≤ B) : dpA f ≤ B ∧ dpL l ≤ B :=
  ⟨Nat.le_trans (max_l _ _) h, Nat.le_trans (max_r _ _) h⟩

theorem dpL_app (B : Nat) : ∀ a b : AFL, dpL a ≤ B → dpL b ≤ B → dpL (appL a b) ≤ B
  | .nil, _, _, hb => hb
  | .cons f a, b, ha, hb => max_le _ _ _ (dpL_le f a B ha).1 (dpL_app B a b (dpL_le f a B ha).2 hb)

theorem dp_andP (f g : AF) (B : Nat) (hf : dpA f ≤ B) (hg : dpA g ≤ B) : dpA (andP f g) ≤ B + 1 :=
  Nat.succ_le_succ (max_le _ _ _ hf (max_le _ _ _ hg (Nat.zero_le _)))

theorem dpL_mapA (f : AF) (B : Nat) (hf : dpA f ≤ B) : ∀ l, dpL l ≤ B → dpL (mapA f l) ≤ B + 1
  | .nil, _ => Nat.zero_le _
  | .cons g l, h => max_le _ _ _ (dp_andP f g B hf (dpL_le g l B h).1) (dpL_mapA f B hf l (dpL_le g l B h).2)

theorem dpL_pairs (B : Nat) : ∀ l, dpL l ≤ B → dpL (pairs l) ≤ B + 1
  | .nil, _ => Nat.zero_le _
  | .cons f l, h => dpL_app _ _ _ (dpL_mapA f B (dpL_le f l B h).1 l (dpL_le f l B h).2) (dpL_pairs B l (dpL_le f l B h).2)

theorem dpL_trip (B : Nat) : ∀ l, dpL l ≤ B → dpL (trip l) ≤ B + 2
  | .nil, _ => Nat.zero_le _
  | .cons f l, h => dpL_app _ _ _
      (dpL_mapA f (B + 1) (Nat.le_succ_of_le (dpL_le f l B h).1) _ (dpL_pairs B l (dpL_le f l B h).2))
      (dpL_trip B l (dpL_le f l B h).2)

mutual
/-- **dpA (t9 f) ≤ 4·dpA f.** -/
theorem dp_t9 : ∀ f : AF, dpA (t9 f) ≤ 4 * dpA f
  | .var _ => Nat.zero_le _
  | .neg f => dp_t9 f
  | .andG l => by
    show dpL (tL l) + 1 ≤ 4 * (dpL l + 1)
    exact Nat.le_trans (Nat.succ_le_succ (dpL_tL l)) (by
      show 4 * dpL l + 1 ≤ 4 * (dpL l + 1)
      generalize dpL l = a; exact Nat.le_of_lt (by
        show 4 * a + 1 < 4 * (a + 1)
        have e : 4 * (a + 1) = 4 * a + 1 + 3 := by lib_nat
        rw [e]; exact Nat.lt_add_of_pos_right (by decide)))
  | .orG l => by
    show dpL (tL l) + 1 ≤ 4 * (dpL l + 1)
    exact Nat.le_trans (Nat.succ_le_succ (dpL_tL l)) (by
      show 4 * dpL l + 1 ≤ 4 * (dpL l + 1)
      generalize dpL l = a; exact Nat.le_of_lt (by
        show 4 * a + 1 < 4 * (a + 1)
        have e : 4 * (a + 1) = 4 * a + 1 + 3 := by lib_nat
        rw [e]; exact Nat.lt_add_of_pos_right (by decide)))
  | .modG m l => by
    have h1 := dpL_tL l
    rw [t9_mod]
    cases Nat.beq m 9 with
    | true =>
      show Nat.max (dpL (tL l) + 1) (Nat.max (dpL (trip (tL l)) + 1) 0) + 1 ≤ 4 * (dpL l + 1)
      have h2 := dpL_trip _ (tL l) (Nat.le_refl _)
      have e : 4 * (dpL l + 1) = 4 * dpL l + 3 + 1 := by lib_nat
      rw [e]
      refine Nat.succ_le_succ (max_le _ _ _ ?_ (max_le _ _ _ ?_ (Nat.zero_le _)))
      · exact Nat.le_trans (Nat.succ_le_succ h1) (Nat.add_le_add_left (by decide : 1 ≤ 3) _)
      · refine Nat.le_trans (Nat.succ_le_succ h2) ?_
        show dpL (tL l) + 2 + 1 ≤ 4 * dpL l + 3
        have e3 : 4 * dpL l + 3 = 4 * dpL l + 2 + 1 := rfl
        rw [e3]; exact Nat.succ_le_succ (Nat.add_le_add_right h1 2)
    | false =>
      show dpL (tL l) + 1 ≤ 4 * (dpL l + 1)
      refine Nat.le_trans (Nat.succ_le_succ h1) ?_
      have e : 4 * (dpL l + 1) = 4 * dpL l + 1 + 3 := by lib_nat
      rw [e]; exact Nat.le_add_right _ _
theorem dpL_tL : ∀ l : AFL, dpL (tL l) ≤ 4 * dpL l
  | .nil => Nat.zero_le _
  | .cons f l => by
    show Nat.max (dpA (t9 f)) (dpL (tL l)) ≤ 4 * Nat.max (dpA f) (dpL l)
    exact max_le _ _ _ (Nat.le_trans (dp_t9 f) (Nat.mul_le_mul_left 4 (max_l _ _)))
      (Nat.le_trans (dpL_tL l) (Nat.mul_le_mul_left 4 (max_r _ _)))
end

/-- **Smolensky's lower bound for formulas with MOD 3 and MOD 9 gates.** -/
theorem smol_lower9 (m K t : Nat) (hK2 : 2 ≤ K) (ht : 1 ≤ t) (f : AF) (hm : ModP39 f) (hK : FanK K f)
    (hf : ∀ y : List Bool, y.length = m + m → evA (asgB y) f = parX y)
    (hD : 16 * (((t + t) ^ (4 * dpA f) + 1) * ((t + t) ^ (4 * dpA f) + 1)) ≤ 3 * m + 1) :
    3 ^ t ≤ 4 * szA (t9 f) := by
  have hle : (t + t) ^ dpA (t9 f) ≤ (t + t) ^ (4 * dpA f) :=
    LibAccEwParam.pow_le_exp (Nat.le_trans ht (Nat.le_add_left t t)) (dp_t9 f)
  have hsq : ((t + t) ^ dpA (t9 f) + 1) * ((t + t) ^ dpA (t9 f) + 1) ≤
      ((t + t) ^ (4 * dpA f) + 1) * ((t + t) ^ (4 * dpA f) + 1) :=
    Nat.mul_le_mul (Nat.succ_le_succ hle) (Nat.succ_le_succ hle)
  exact smol_lower m K t ht (t9 f) (modP3_t9 f hm) (fanK_t9 K hK2 f hK)
    (fun y hy => (ev_t9 (asgB y) f).trans (hf y hy)) (Nat.le_trans (Nat.mul_le_mul_left 16 hsq) hD)

end LibAccT9Low

#print axioms LibAccT9Low.dpL_le
#print axioms LibAccT9Low.dpL_app
#print axioms LibAccT9Low.dp_andP
#print axioms LibAccT9Low.dpL_mapA
#print axioms LibAccT9Low.dpL_pairs
#print axioms LibAccT9Low.dpL_trip
#print axioms LibAccT9Low.dp_t9
#print axioms LibAccT9Low.dpL_tL
#print axioms LibAccT9Low.smol_lower9

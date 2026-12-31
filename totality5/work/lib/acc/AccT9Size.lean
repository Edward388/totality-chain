/-
  lib/acc/AccT9Size.lean — T46 shared library, P vs NP cell 5' (round 243, route (ii) for moduli 3^j): the size of the
  MOD 9 removal. With the node count wz (every gate and leaf counts 1; szA ≤ wz), the AND-pairs and AND-triples of a
  list of total weight W weigh ≤ 2W² and ≤ 4W³ (wzL_pairs, wzL_trip), and
      wz (t9 f) ≤ (3 · wz f)^(8^(dpA f))                          (wz_t9)
  — polynomial for constant depth. With AccT9Low.smol_lower9: a formula with MOD 3 and MOD 9 gates, fan-in ≤ K
  (K ≥ 2) and depth h computing parity on 2m bits has 3^t ≤ 4·(3·wz f)^(8^h) whenever 16((2t)^(4h)+1)² ≤ 3m+1
  (smol_lower9w).
    wz, wzL, wz_pos, len_le_wz, sz_le_wz, szL_le_wz, wzL_app, wzL_mapA, wzL_pairs, wzL_trip, pow_super, pow_one_le, e8_pos,
    gate, neg_step, mod_step, cons_step, wz_t9, wzL_tL, smol_lower9w
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccT9Low

namespace LibAccT9Size
open Found.Pnp815 LibAccMod9 LibAccT9 LibAccT9Low LibAccF3Ap LibAccF3Par LibAccEwAF2 LibAccEwAF3 LibAccEwAF4 LibAccF3RS

mutual
def wz : AF → Nat
  | .var _ => 1
  | .neg f => wz f + 1
  | .andG l => wzL l + 1
  | .orG l => wzL l + 1
  | .modG _ l => wzL l + 1
def wzL : AFL → Nat
  | .nil => 0
  | .cons f l => wz f + wzL l
end

theorem wz_pos : ∀ f : AF, 1 ≤ wz f
  | .var _ => Nat.le_refl 1
  | .neg _ => Nat.succ_le_succ (Nat.zero_le _)
  | .andG _ => Nat.succ_le_succ (Nat.zero_le _)
  | .orG _ => Nat.succ_le_succ (Nat.zero_le _)
  | .modG _ _ => Nat.succ_le_succ (Nat.zero_le _)

theorem len_le_wz : ∀ l : AFL, lenL l ≤ wzL l
  | .nil => Nat.le_refl 0
  | .cons f l => by
    show lenL l + 1 ≤ wz f + wzL l
    rw [Nat.add_comm (wz f)]; exact Nat.add_le_add (len_le_wz l) (wz_pos f)

mutual
theorem sz_le_wz : ∀ f : AF, szA f ≤ wz f
  | .var _ => Nat.zero_le _
  | .neg f => Nat.succ_le_succ (sz_le_wz f)
  | .andG l => Nat.succ_le_succ (szL_le_wz l)
  | .orG l => Nat.succ_le_succ (szL_le_wz l)
  | .modG _ l => Nat.succ_le_succ (szL_le_wz l)
theorem szL_le_wz : ∀ l : AFL, szL l ≤ wzL l
  | .nil => Nat.le_refl 0
  | .cons f l => Nat.add_le_add (sz_le_wz f) (szL_le_wz l)
end

theorem wzL_app : ∀ a b : AFL, wzL (appL a b) = wzL a + wzL b
  | .nil, b => (Nat.zero_add _).symm
  | .cons f a, b => by
    show wz f + wzL (appL a b) = wz f + wzL a + wzL b
    rw [wzL_app a b, Nat.add_assoc]

theorem wzL_mapA (f : AF) : ∀ l : AFL, wzL (mapA f l) = lenL l * (wz f + 1) + wzL l
  | .nil => (Nat.zero_mul _).symm
  | .cons g l => by
    show (wz f + (wz g + 0) + 1) + wzL (mapA f l) = (lenL l + 1) * (wz f + 1) + (wz g + wzL l)
    rw [wzL_mapA f l]
    generalize wz f = a; generalize wz g = b; generalize lenL l = n; generalize wzL l = W; lib_nat

theorem wzL_pairs : ∀ l : AFL, wzL (pairs l) ≤ 2 * wzL l * wzL l
  | .nil => Nat.le_refl 0
  | .cons f l => by
    show wzL (appL (mapA f l) (pairs l)) ≤ 2 * (wz f + wzL l) * (wz f + wzL l)
    rw [wzL_app, wzL_mapA]
    have hn := len_le_wz l
    have ih := wzL_pairs l
    have ha := wz_pos f
    obtain ⟨a', ea⟩ := Nat.le.dest ha
    rw [← ea]
    generalize lenL l = n at hn ⊢
    generalize wzL (pairs l) = P at ih ⊢
    generalize wzL l = W at hn ih ⊢
    have h1 : n * (1 + a' + 1) + W + P ≤ W * (a' + 2) + W + 2 * W * W := by
      have e : n * (1 + a' + 1) = n * (a' + 2) := by lib_nat
      rw [e]; exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) _) ih
    refine Nat.le_trans h1 (Nat.le_trans (Nat.le_add_right _ (2 * ((a' + 1) * (a' + 1)) + 3 * a' * W + W)) (Nat.le_of_eq ?_))
    lib_nat

theorem wzL_trip : ∀ l : AFL, wzL (trip l) ≤ 4 * (wzL l * wzL l * wzL l)
  | .nil => Nat.le_refl 0
  | .cons f l => by
    show wzL (appL (mapA f (pairs l)) (trip l)) ≤ 4 * ((wz f + wzL l) * (wz f + wzL l) * (wz f + wzL l))
    rw [wzL_app, wzL_mapA]
    have hp := wzL_pairs l
    have hlp := len_le_wz (pairs l)
    have ih := wzL_trip l
    have ha := wz_pos f
    obtain ⟨a', ea⟩ := Nat.le.dest ha
    rw [← ea]
    generalize lenL (pairs l) = n at hlp ⊢
    generalize wzL (pairs l) = P at hp hlp ⊢
    generalize wzL (trip l) = T at ih ⊢
    generalize wzL l = W at hp ih ⊢
    have hn : n ≤ 2 * W * W := Nat.le_trans hlp hp
    have h1 : n * (1 + a' + 1) + P + T ≤ 2 * W * W * (a' + 2) + 2 * W * W + 4 * (W * W * W) := by
      have e : n * (1 + a' + 1) = n * (a' + 2) := by lib_nat
      rw [e]; exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hn) hp) ih
    refine Nat.le_trans h1 (Nat.le_trans (Nat.le_add_right _ (10 * a' * W * W + 6 * W * W + 12 * ((a' + 1) * (a' + 1)) * W +
      4 * ((a' + 1) * (a' + 1) * (a' + 1)))) (Nat.le_of_eq ?_))
    lib_nat

/-- **Super-additivity of powers.** -/
theorem pow_super (a b : Nat) : ∀ E, 1 ≤ E → a ^ E + b ^ E ≤ (a + b) ^ E
  | 0, h => absurd h (by decide)
  | 1, _ => Nat.le_of_eq (by show 1 * a + 1 * b = 1 * (a + b); lib_nat)
  | E + 2, _ => by
    have ih := pow_super a b (E + 1) (Nat.succ_le_succ (Nat.zero_le _))
    show a ^ (E + 1) * a + b ^ (E + 1) * b ≤ (a + b) ^ (E + 1) * (a + b)
    have ha : a ^ (E + 1) ≤ (a + b) ^ (E + 1) := Nat.le_trans (Nat.le_add_right _ _) ih
    have hb : b ^ (E + 1) ≤ (a + b) ^ (E + 1) := Nat.le_trans (Nat.le_add_left _ _) ih
    refine Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_right a ha) (Nat.mul_le_mul_right b hb)) (Nat.le_of_eq ?_)
    generalize (a + b) ^ (E + 1) = P; lib_nat

theorem pow_one_le (x : Nat) (hx : 1 ≤ x) : ∀ E, 1 ≤ x ^ E := LibAccEwParam.one_le_pow x hx

theorem e8_pos : ∀ d, 1 ≤ 8 ^ d := LibAccEwParam.one_le_pow 8 (by decide)

theorem gate (l : AFL) (ih : wzL (tL l) ≤ (3 * wzL l + 1) ^ (8 ^ dpL l)) :
  wzL (tL l) + 1 ≤ (3 * (wzL l + 1)) ^ (8 ^ (dpL l + 1)) := by
  have hE1 := e8_pos (dpL l)
  refine Nat.le_trans (Nat.add_le_add_right ih 1) ?_
  have h1 := pow_super (3 * wzL l + 1) 1 _ hE1
  rw [Nat.one_pow] at h1
  refine Nat.le_trans h1 (Nat.le_trans (LibAccConvClosed.pow_le_base' (Nat.le_add_right (3 * wzL l + 1 + 1) 1) _) ?_)
  have e3 : 3 * wzL l + 1 + 1 + 1 = 3 * (wzL l + 1) := by lib_nat
  rw [e3]
  exact LibAccEwParam.pow_le_exp (Nat.le_trans (by decide : 1 ≤ 3 * 1) (Nat.mul_le_mul_left 3 (Nat.le_add_left 1 _)))
    (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ (by decide : 1 ≤ 8)))

theorem neg_step (w x E : Nat) (hE1 : 1 ≤ E) (ih : x ≤ (3 * w) ^ E) : x + 1 ≤ (3 * (w + 1)) ^ E := by
  refine Nat.le_trans (Nat.add_le_add_right ih 1) ?_
  have h1 := pow_super (3 * w) 1 E hE1
  rw [Nat.one_pow] at h1
  have hb : 3 * w + 1 ≤ 3 * (w + 1) := Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_of_eq (by lib_nat))
  exact Nat.le_trans h1 (LibAccConvClosed.pow_le_base' hb _)

theorem mod_step (Q T W d : Nat) (ih : Q ≤ (3 * W + 1) ^ (8 ^ d)) (ht : T ≤ 4 * (Q * Q * Q)) :
    Q + 1 + (T + 1 + 0) + 1 ≤ (3 * (W + 1)) ^ (8 ^ (d + 1)) := by
  have hE1 : 1 ≤ 8 ^ d := e8_pos d
  have hx : 1 ≤ 3 * W + 3 := Nat.le_trans (by decide : 1 ≤ 3) (Nat.le_add_left 3 (3 * W))
  have hQ1 : Q + 1 ≤ (3 * W + 3) ^ (8 ^ d) := by
    refine Nat.le_trans (Nat.add_le_add_right ih 1) ?_
    have h1 := pow_super (3 * W + 1) 1 (8 ^ d) hE1
    rw [Nat.one_pow] at h1
    exact Nat.le_trans h1 (LibAccConvClosed.pow_le_base' (Nat.le_add_right (3 * W + 1 + 1) 1) _)
  have hc : Q + 1 + (T + 1 + 0) + 1 ≤ 8 * ((Q + 1) * (Q + 1) * (Q + 1)) := by
    refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right ht 1) 0) _) _) ?_
    exact Nat.le_trans (Nat.le_add_right _ (4 * (Q * Q * Q) + 24 * (Q * Q) + 23 * Q + 5)) (Nat.le_of_eq (by lib_nat))
  refine Nat.le_trans hc ?_
  have hcube : (Q + 1) * (Q + 1) * (Q + 1) ≤ (3 * W + 3) ^ (8 ^ d * 3) := by
    rw [← pow_mul']
    show (Q + 1) * (Q + 1) * (Q + 1) ≤ 1 * (3 * W + 3) ^ (8 ^ d) * (3 * W + 3) ^ (8 ^ d) * (3 * W + 3) ^ (8 ^ d)
    rw [Nat.one_mul]; exact Nat.mul_le_mul (Nat.mul_le_mul hQ1 hQ1) hQ1
  have h8 : 8 ≤ (3 * W + 3) ^ 2 := by
    show 8 ≤ 1 * (3 * W + 3) * (3 * W + 3)
    refine Nat.le_trans (by decide : 8 ≤ 1 * 3 * 3) (Nat.mul_le_mul (Nat.mul_le_mul_left 1 ?_) ?_) <;>
      exact Nat.le_add_left 3 _
  refine Nat.le_trans (Nat.mul_le_mul h8 hcube) ?_
  rw [← LibAccRSRounds.pow_add']
  have e3 : 3 * (W + 1) = 3 * W + 3 := by lib_nat
  rw [e3]
  refine LibAccEwParam.pow_le_exp hx ?_
  show 2 + 8 ^ d * 3 ≤ 8 ^ d * 8
  generalize 8 ^ d = F at hE1 ⊢
  obtain ⟨g, hg⟩ := Nat.le.dest hE1
  rw [← hg]; exact Nat.le_trans (Nat.le_add_right _ (3 + 5 * g)) (Nat.le_of_eq (by lib_nat))

theorem cons_step (a b c B d e : Nat) (h1 : a ≤ (3 * b) ^ (8 ^ d)) (h2 : c ≤ (3 * B + 1) ^ (8 ^ e)) (hb : 1 ≤ b) :
    a + c ≤ (3 * (b + B) + 1) ^ (8 ^ Nat.max d e) := by
  have hb1 : 1 ≤ 3 * b := Nat.le_trans hb (Nat.le_trans (Nat.le_of_eq (Nat.one_mul b).symm) (Nat.mul_le_mul_right b (by decide : 1 ≤ 3)))
  have e1 : (3 * b) ^ (8 ^ d) ≤ (3 * b) ^ (8 ^ Nat.max d e) :=
    LibAccEwParam.pow_le_exp hb1 (LibAccEwParam.pow_le_exp (by decide) (max_l _ _))
  have e2 : (3 * B + 1) ^ (8 ^ e) ≤ (3 * B + 1) ^ (8 ^ Nat.max d e) :=
    LibAccEwParam.pow_le_exp (Nat.le_add_left 1 _) (LibAccEwParam.pow_le_exp (by decide) (max_r _ _))
  refine Nat.le_trans (Nat.add_le_add (Nat.le_trans h1 e1) (Nat.le_trans h2 e2)) ?_
  refine Nat.le_trans (pow_super _ _ _ (e8_pos _)) (Nat.le_of_eq ?_)
  have e : 3 * b + (3 * B + 1) = 3 * (b + B) + 1 := by lib_nat
  rw [e]

mutual
/-- **The size of the MOD 9 removal.** -/
theorem wz_t9 : ∀ f : AF, wz (t9 f) ≤ (3 * wz f) ^ (8 ^ dpA f)
  | .var _ => (by decide : 1 ≤ (3 * 1) ^ (8 ^ 0))
  | .neg f => neg_step (wz f) (wz (t9 f)) _ (e8_pos _) (wz_t9 f)
  | .andG l => gate l (wzL_tL l)
  | .orG l => gate l (wzL_tL l)
  | .modG m l => by
    have ih := wzL_tL l
    rw [t9_mod]
    cases Nat.beq m 9 with
    | true =>
      show (wzL (tL l) + 1 + (wzL (trip (tL l)) + 1 + 0)) + 1 ≤ (3 * (wzL l + 1)) ^ (8 ^ (dpL l + 1))
      exact mod_step _ _ _ _ ih (wzL_trip (tL l))
    | false => exact gate l ih
theorem wzL_tL : ∀ l : AFL, wzL (tL l) ≤ (3 * wzL l + 1) ^ (8 ^ dpL l)
  | .nil => Nat.zero_le _
  | .cons f l => cons_step _ _ _ _ _ _ (wz_t9 f) (wzL_tL l) (wz_pos f)
end

/-- **Smolensky's lower bound for moduli {3, 9}, in the size of f.** -/
theorem smol_lower9w (m K t : Nat) (hK2 : 2 ≤ K) (ht : 1 ≤ t) (f : AF) (hm : ModP39 f) (hK : FanK K f)
    (hf : ∀ y : List Bool, y.length = m + m → evA (asgB y) f = parX y)
    (hD : 16 * (((t + t) ^ (4 * dpA f) + 1) * ((t + t) ^ (4 * dpA f) + 1)) ≤ 3 * m + 1) :
    3 ^ t ≤ 4 * (3 * wz f) ^ (8 ^ dpA f) :=
  Nat.le_trans (smol_lower9 m K t hK2 ht f hm hK hf hD)
    (Nat.mul_le_mul_left 4 (Nat.le_trans (sz_le_wz (t9 f)) (wz_t9 f)))

end LibAccT9Size

#print axioms LibAccT9Size.wz_pos
#print axioms LibAccT9Size.len_le_wz
#print axioms LibAccT9Size.sz_le_wz
#print axioms LibAccT9Size.szL_le_wz
#print axioms LibAccT9Size.wzL_app
#print axioms LibAccT9Size.wzL_mapA
#print axioms LibAccT9Size.wzL_pairs
#print axioms LibAccT9Size.wzL_trip
#print axioms LibAccT9Size.pow_super
#print axioms LibAccT9Size.pow_one_le
#print axioms LibAccT9Size.e8_pos
#print axioms LibAccT9Size.gate
#print axioms LibAccT9Size.neg_step
#print axioms LibAccT9Size.mod_step
#print axioms LibAccT9Size.cons_step
#print axioms LibAccT9Size.wz_t9
#print axioms LibAccT9Size.wzL_tL
#print axioms LibAccT9Size.smol_lower9w

/-
  lib/acc/AccT9.lean — T46 shared library, P vs NP cell 5' (round 241, route (ii) for moduli 3^j): the formula
  transformation t9 that replaces every MOD 9 gate by OR[MOD 3 (children), MOD 3 (AND-triples of children)]
  (AccMod9.ev_mod9), applied bottom-up. It keeps every value (ev_t9), turns a formula whose MOD gates have modulus 3
  or 9 (ModP39) into one whose MOD gates all have modulus 3 (modP3_t9), and keeps the OR/AND fan-in bound K for
  K ≥ 2 (fanK_t9), so the F_3 machinery (AccF3RS, AccF3Lower) applies to t9 f.
    t9, tL, t9_mod, lenL_tL, ev_t9, evL_t9, ModP39, ModP39L, modL_app, mod_andP, modL_mapA, modL_pairs, modL_trip, modP3_t9,
    modP3L_tL, fanL_app, fan_andP, fanL_mapA, fanL_pairs, fanL_trip, fanK_t9, fanKL_tL
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMod9

namespace LibAccT9
open Found.Pnp815 LibMod LibAccMod9 LibAccF3Ap LibAccEwAF3

mutual
def t9 : AF → AF
  | .var i => .var i
  | .neg f => .neg (t9 f)
  | .andG l => .andG (tL l)
  | .orG l => .orG (tL l)
  | .modG m l => cond (Nat.beq m 9) (.orG (.cons (.modG 3 (tL l)) (.cons (.modG 3 (trip (tL l))) .nil)))
      (.modG m (tL l))
def tL : AFL → AFL
  | .nil => .nil
  | .cons f l => .cons (t9 f) (tL l)
end

theorem t9_mod (m : Nat) (l : AFL) : t9 (.modG m l) =
    cond (Nat.beq m 9) (.orG (.cons (.modG 3 (tL l)) (.cons (.modG 3 (trip (tL l))) .nil))) (.modG m (tL l)) := rfl

theorem lenL_tL : ∀ l : AFL, lenL (tL l) = lenL l
  | .nil => rfl
  | .cons _ l => congrArg (· + 1) (lenL_tL l)

mutual
/-- **t9 keeps every value.** -/
theorem ev_t9 (x : Nat → Bool) : ∀ f : AF, evA x (t9 f) = evA x f
  | .var _ => rfl
  | .neg f => by show (!evA x (t9 f)) = !evA x f; rw [ev_t9 x f]
  | .andG l => (evL_t9 x l).1
  | .orG l => (evL_t9 x l).2.1
  | .modG m l => by
    have hc := (evL_t9 x l).2.2
    rw [t9_mod]
    cases hb : Nat.beq m 9 with
    | true =>
      have hm : m = 9 := beq_true hb
      subst hm
      show evA x (.orG (.cons (.modG 3 (tL l)) (.cons (.modG 3 (trip (tL l))) .nil))) = evA x (.modG 9 l)
      rw [← ev_mod9]
      show nzN (cntM x 9 (tL l)) = nzN (cntM x 9 l)
      rw [hc 9]
    | false =>
      show nzN (cntM x m (tL l)) = nzN (cntM x m l)
      rw [hc m]
theorem evL_t9 (x : Nat → Bool) : ∀ l : AFL,
    allA x (tL l) = allA x l ∧ anyA x (tL l) = anyA x l ∧ ∀ m, cntM x m (tL l) = cntM x m l
  | .nil => ⟨rfl, rfl, fun _ => rfl⟩
  | .cons f l => by
    have ih := evL_t9 x l
    have hf := ev_t9 x f
    refine ⟨?_, ?_, fun m => ?_⟩
    · show (evA x (t9 f) && allA x (tL l)) = (evA x f && allA x l)
      rw [hf, ih.1]
    · show (evA x (t9 f) || anyA x (tL l)) = (evA x f || anyA x l)
      rw [hf, ih.2.1]
    · show (match evA x (t9 f) with | true => wrapM m (cntM x m (tL l) + 1) | false => cntM x m (tL l)) =
        (match evA x f with | true => wrapM m (cntM x m l + 1) | false => cntM x m l)
      rw [hf, ih.2.2 m]
end

mutual
def ModP39 : AF → Prop
  | .var _ => True
  | .neg f => ModP39 f
  | .andG l => ModP39L l
  | .orG l => ModP39L l
  | .modG m l => (m = 3 ∨ m = 9) ∧ ModP39L l
def ModP39L : AFL → Prop
  | .nil => True
  | .cons f l => ModP39 f ∧ ModP39L l
end

theorem modL_app : ∀ a b : AFL, ModP3L a → ModP3L b → ModP3L (appL a b)
  | .nil, _, _, hb => hb
  | .cons _ a, b, ha, hb => ⟨ha.1, modL_app a b ha.2 hb⟩

theorem mod_andP (f g : AF) (hf : ModP3 f) (hg : ModP3 g) : ModP3 (andP f g) := ⟨hf, hg, trivial⟩

theorem modL_mapA (f : AF) (hf : ModP3 f) : ∀ l, ModP3L l → ModP3L (mapA f l)
  | .nil, _ => trivial
  | .cons g l, h => ⟨mod_andP f g hf h.1, modL_mapA f hf l h.2⟩

theorem modL_pairs : ∀ l, ModP3L l → ModP3L (pairs l)
  | .nil, _ => trivial
  | .cons f l, h => modL_app _ _ (modL_mapA f h.1 l h.2) (modL_pairs l h.2)

theorem modL_trip : ∀ l, ModP3L l → ModP3L (trip l)
  | .nil, _ => trivial
  | .cons f l, h => modL_app _ _ (modL_mapA f h.1 _ (modL_pairs l h.2)) (modL_trip l h.2)

mutual
/-- **t9 leaves only MOD 3 gates.** -/
theorem modP3_t9 : ∀ f : AF, ModP39 f → ModP3 (t9 f)
  | .var _, _ => trivial
  | .neg f, h => modP3_t9 f h
  | .andG l, h => modP3L_tL l h
  | .orG l, h => modP3L_tL l h
  | .modG m l, ⟨hm, hl⟩ => by
    have h3 := modP3L_tL l hl
    rw [t9_mod]
    cases hb : Nat.beq m 9 with
    | true =>
      show ModP3 (.orG (.cons (.modG 3 (tL l)) (.cons (.modG 3 (trip (tL l))) .nil)))
      exact ⟨⟨rfl, h3⟩, ⟨rfl, modL_trip _ h3⟩, trivial⟩
    | false =>
      show ModP3 (.modG m (tL l))
      match hm with
      | Or.inl h => exact ⟨h, h3⟩
      | Or.inr h => exact absurd hb (by rw [h]; exact fun e => Bool.noConfusion e)
theorem modP3L_tL : ∀ l : AFL, ModP39L l → ModP3L (tL l)
  | .nil, _ => trivial
  | .cons f l, h => ⟨modP3_t9 f h.1, modP3L_tL l h.2⟩
end

theorem fanL_app (K : Nat) : ∀ a b : AFL, FanKL K a → FanKL K b → FanKL K (appL a b)
  | .nil, _, _, hb => hb
  | .cons _ a, b, ha, hb => ⟨ha.1, fanL_app K a b ha.2 hb⟩

theorem fan_andP (K : Nat) (hK : 2 ≤ K) (f g : AF) (hf : FanK K f) (hg : FanK K g) : FanK K (andP f g) :=
  ⟨hK, hf, hg, trivial⟩

theorem fanL_mapA (K : Nat) (hK : 2 ≤ K) (f : AF) (hf : FanK K f) : ∀ l, FanKL K l → FanKL K (mapA f l)
  | .nil, _ => trivial
  | .cons g l, h => ⟨fan_andP K hK f g hf h.1, fanL_mapA K hK f hf l h.2⟩

theorem fanL_pairs (K : Nat) (hK : 2 ≤ K) : ∀ l, FanKL K l → FanKL K (pairs l)
  | .nil, _ => trivial
  | .cons f l, h => fanL_app K _ _ (fanL_mapA K hK f h.1 l h.2) (fanL_pairs K hK l h.2)

theorem fanL_trip (K : Nat) (hK : 2 ≤ K) : ∀ l, FanKL K l → FanKL K (trip l)
  | .nil, _ => trivial
  | .cons f l, h => fanL_app K _ _ (fanL_mapA K hK f h.1 _ (fanL_pairs K hK l h.2)) (fanL_trip K hK l h.2)

mutual
/-- **t9 keeps the fan-in bound.** -/
theorem fanK_t9 (K : Nat) (hK : 2 ≤ K) : ∀ f : AF, FanK K f → FanK K (t9 f)
  | .var _, _ => trivial
  | .neg f, h => fanK_t9 K hK f h
  | .andG l, h => ⟨by rw [lenL_tL]; exact h.1, fanKL_tL K hK l h.2⟩
  | .orG l, h => ⟨by rw [lenL_tL]; exact h.1, fanKL_tL K hK l h.2⟩
  | .modG m l, h => by
    have h3 := fanKL_tL K hK l h
    rw [t9_mod]
    cases Nat.beq m 9 with
    | true =>
      show FanK K (.orG (.cons (.modG 3 (tL l)) (.cons (.modG 3 (trip (tL l))) .nil)))
      exact ⟨hK, h3, fanL_trip K hK _ h3, trivial⟩
    | false =>
      show FanK K (.modG m (tL l))
      exact h3
theorem fanKL_tL (K : Nat) (hK : 2 ≤ K) : ∀ l : AFL, FanKL K l → FanKL K (tL l)
  | .nil, _ => trivial
  | .cons f l, h => ⟨fanK_t9 K hK f h.1, fanKL_tL K hK l h.2⟩
end

end LibAccT9

#print axioms LibAccT9.t9_mod
#print axioms LibAccT9.lenL_tL
#print axioms LibAccT9.ev_t9
#print axioms LibAccT9.evL_t9
#print axioms LibAccT9.modL_app
#print axioms LibAccT9.mod_andP
#print axioms LibAccT9.modL_mapA
#print axioms LibAccT9.modL_pairs
#print axioms LibAccT9.modL_trip
#print axioms LibAccT9.modP3_t9
#print axioms LibAccT9.modP3L_tL
#print axioms LibAccT9.fanL_app
#print axioms LibAccT9.fan_andP
#print axioms LibAccT9.fanL_mapA
#print axioms LibAccT9.fanL_pairs
#print axioms LibAccT9.fanL_trip
#print axioms LibAccT9.fanK_t9
#print axioms LibAccT9.fanKL_tL

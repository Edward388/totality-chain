/-
  lib/acc/AccCrtAF.lean — T46 shared library, P vs NP cell 5' (round 1606, route (b1) for composite moduli): the Chinese
  remainder split of MOD gates in AF formulas. For coprime a, b ≥ 1, a MOD (a b) gate is the OR of a MOD a gate and a
  MOD b gate over the same inputs (AccCRT.modB_cop). tc a b replaces every
  MOD (a b) gate in this way and keeps every value (ev_tc). Applied along the factorisation of a composite modulus, a
  formula of modulus M becomes one whose MOD gates have prime-power moduli only.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPnpBridge
import lib.acc.AccCRT

namespace LibAccCrtAF
open Found.Pnp815 LibMod LibAccPnpBridge LibAccFermatInd

mutual
/-- replace every MOD (a b) gate by OR (MOD a, MOD b). -/
def tc (a b : Nat) : AF → AF
  | .var i => .var i
  | .neg f => .neg (tc a b f)
  | .andG l => .andG (tcL a b l)
  | .orG l => .orG (tcL a b l)
  | .modG m l => match Nat.beq m (a * b) with
    | true => .orG (.cons (.modG a (tcL a b l)) (.cons (.modG b (tcL a b l)) .nil))
    | false => .modG m (tcL a b l)
def tcL (a b : Nat) : AFL → AFL
  | .nil => .nil
  | .cons f l => .cons (tc a b f) (tcL a b l)
end

mutual
/-- **tc keeps every value.** -/
theorem ev_tc (a b : Nat) (ha : 0 < a) (hb : 0 < b) (hc : ∀ d, d ∣ a → d ∣ b → d = 1) (x : Nat → Bool) :
    ∀ f : AF, evA x (tc a b f) = evA x f
  | .var _ => rfl
  | .neg f => by show (!evA x (tc a b f)) = !evA x f; rw [ev_tc a b ha hb hc x f]
  | .andG l => (evL_tc a b ha hb hc x l).1
  | .orG l => (evL_tc a b ha hb hc x l).2.1
  | .modG m l => by
    have hl := evL_tc a b ha hb hc x l
    show evA x (match Nat.beq m (a * b) with
      | true => .orG (.cons (.modG a (tcL a b l)) (.cons (.modG b (tcL a b l)) .nil))
      | false => .modG m (tcL a b l)) = evA x (.modG m l)
    match hm : Nat.beq m (a * b) with
    | true =>
      have em : m = a * b := LibMod.beq_true hm
      rw [em]
      show (evA x (.modG a (tcL a b l)) || (evA x (.modG b (tcL a b l)) || false)) = evA x (.modG (a * b) l)
      rw [ev_modG x a _ ha, ev_modG x b _ hb, ev_modG x (a * b) _ (Nat.mul_le_mul ha hb), hl.2.2.1,
        LibAccCRT.modB_cop ha hb hc]
      cases modB b (cntT x l) <;> cases modB a (cntT x l) <;> rfl
    | false =>
      show (match cntM x m (tcL a b l) with | 0 => false | _ + 1 => true) =
        (match cntM x m l with | 0 => false | _ + 1 => true)
      rw [hl.2.2.2 m]
theorem evL_tc (a b : Nat) (ha : 0 < a) (hb : 0 < b) (hc : ∀ d, d ∣ a → d ∣ b → d = 1) (x : Nat → Bool) :
    ∀ l : AFL, allA x (tcL a b l) = allA x l ∧ anyA x (tcL a b l) = anyA x l ∧ cntT x (tcL a b l) = cntT x l ∧
      ∀ m, cntM x m (tcL a b l) = cntM x m l
  | .nil => ⟨rfl, rfl, rfl, fun _ => rfl⟩
  | .cons f l => by
    have ih := evL_tc a b ha hb hc x l
    have hf := ev_tc a b ha hb hc x f
    refine ⟨?_, ?_, ?_, fun m => ?_⟩
    · show (evA x (tc a b f) && allA x (tcL a b l)) = (evA x f && allA x l)
      rw [hf, ih.1]
    · show (evA x (tc a b f) || anyA x (tcL a b l)) = (evA x f || anyA x l)
      rw [hf, ih.2.1]
    · show (match evA x (tc a b f) with | true => 1 | false => 0) + cntT x (tcL a b l) =
        (match evA x f with | true => 1 | false => 0) + cntT x l
      rw [hf, ih.2.2.1]
    · show (match evA x (tc a b f) with | true => wrapM m (cntM x m (tcL a b l) + 1) | false => cntM x m (tcL a b l)) =
        (match evA x f with | true => wrapM m (cntM x m l + 1) | false => cntM x m l)
      rw [hf, ih.2.2.2 m]
end

end LibAccCrtAF

#print axioms LibAccCrtAF.ev_tc
#print axioms LibAccCrtAF.evL_tc

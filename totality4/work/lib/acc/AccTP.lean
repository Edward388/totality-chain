/-
  lib/acc/AccTP.lean — T46 shared library, P vs NP cell 5' (round 247, route (ii) for moduli 3^j): removing all MOD 3^j
  gates. e3 J m finds j ≤ J with 3^j = m (searching from the top; e3_spec), dl j L is the list of the j gates
  MOD 3 (AND-3^i-subsets of L), i < j, and tP J replaces every MOD m gate by OR (dl (e3 J m) (children)). For formulas
  whose moduli are powers 3^j, j ≤ J (ModPw J), tP keeps every value (ev_tP, via AccDigits.dgs_eq), leaves only MOD 3
  gates (modP3_tP), and keeps fan-in ≤ K when J ≤ K and 2 ≤ K (fanK_tP).
    e3, e3_spec, e3_le, dl, len_dl, any_dl, tP, tPL, tP_mod, ev_tP, evL_tP, ModPw, ModPwL, modL_dl, modP3_tP, modP3L_tP,
    fanL_dl, fanK_tP, fanKL_tP
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDigits
import lib.acc.AccSubsK

namespace LibAccTP
open Found.Pnp815 LibMod LibAccBinom LibAccMod9 LibAccT9 LibAccSubsK LibAccDigits LibAccF3Ap LibAccEwAF3

def e3 : Nat → Nat → Nat
  | 0, _ => 0
  | J + 1, m => cond (Nat.beq (3 ^ (J + 1)) m) (J + 1) (e3 J m)

theorem e3_spec : ∀ J m j, j ≤ J → 3 ^ j = m → 3 ^ (e3 J m) = m
  | 0, m, j, hj, hm => by
    match j, hj with
    | 0, _ => exact hm
    | j + 1, h => exact absurd h (Nat.not_succ_le_zero j)
  | J + 1, m, j, hj, hm => by
    show 3 ^ (cond (Nat.beq (3 ^ (J + 1)) m) (J + 1) (e3 J m)) = m
    cases hb : Nat.beq (3 ^ (J + 1)) m with
    | true => exact beq_true hb
    | false =>
      show 3 ^ (e3 J m) = m
      match Nat.le.dest hj with
      | ⟨0, hk⟩ =>
        have : j = J + 1 := hk
        rw [this] at hm
        rw [hm] at hb
        exact absurd (beq_self m) (by rw [hb]; exact fun e => Bool.noConfusion e)
      | ⟨k + 1, hk⟩ =>
        exact e3_spec J m j (Nat.le.intro (Nat.succ.inj (show j + k + 1 = J + 1 by rw [← hk]; lib_nat))) hm

theorem e3_le : ∀ J m, e3 J m ≤ J
  | 0, _ => Nat.le_refl 0
  | J + 1, m => by
    show cond (Nat.beq (3 ^ (J + 1)) m) (J + 1) (e3 J m) ≤ J + 1
    cases Nat.beq (3 ^ (J + 1)) m with
    | true => exact Nat.le_refl _
    | false => exact Nat.le_succ_of_le (e3_le J m)

def dl : Nat → AFL → AFL
  | 0, _ => .nil
  | j + 1, L => .cons (.modG 3 (subsK L (3 ^ j))) (dl j L)

theorem len_dl : ∀ j L, lenL (dl j L) = j
  | 0, _ => rfl
  | j + 1, L => congrArg (· + 1) (len_dl j L)

theorem any_dl (x : Nat → Bool) : ∀ j L, anyA x (dl j L) = dgs j (cntN x L)
  | 0, _ => rfl
  | j + 1, L => by
    show (nzN (cntM x 3 (subsK L (3 ^ j))) || anyA x (dl j L)) = (dgs j (cntN x L) || nzN (md 3 (ch (cntN x L) (3 ^ j))))
    rw [any_dl x j L, cntM_md x 3 LibAccMod9.h3, cnt_subsK]
    cases dgs j (cntN x L) <;> cases nzN (md 3 (ch (cntN x L) (3 ^ j))) <;> rfl

mutual
def tP (J : Nat) : AF → AF
  | .var i => .var i
  | .neg f => .neg (tP J f)
  | .andG l => .andG (tPL J l)
  | .orG l => .orG (tPL J l)
  | .modG m l => .orG (dl (e3 J m) (tPL J l))
def tPL (J : Nat) : AFL → AFL
  | .nil => .nil
  | .cons f l => .cons (tP J f) (tPL J l)
end

mutual
def ModPw (J : Nat) : AF → Prop
  | .var _ => True
  | .neg f => ModPw J f
  | .andG l => ModPwL J l
  | .orG l => ModPwL J l
  | .modG m l => (∃ j, j ≤ J ∧ 3 ^ j = m) ∧ ModPwL J l
def ModPwL (J : Nat) : AFL → Prop
  | .nil => True
  | .cons f l => ModPw J f ∧ ModPwL J l
end

mutual
/-- **tP keeps every value.** -/
theorem ev_tP (J : Nat) (x : Nat → Bool) : ∀ f : AF, ModPw J f → evA x (tP J f) = evA x f
  | .var _, _ => rfl
  | .neg f, h => by show (!evA x (tP J f)) = !evA x f; rw [ev_tP J x f h]
  | .andG l, h => (evL_tP J x l h).1
  | .orG l, h => (evL_tP J x l h).2.1
  | .modG m l, ⟨⟨j, hj, hm⟩, hl⟩ => by
    have hc := (evL_tP J x l hl).2.2
    have he := e3_spec J m j hj hm
    show anyA x (dl (e3 J m) (tPL J l)) = nzN (cntM x m l)
    rw [any_dl, ← hc m]
    have hpos : 0 < m := by rw [← he]; exact LibAccSurjCount.pow3_pos _
    rw [cntM_md x m hpos]
    generalize cntN x (tPL J l) = n
    have hd := dgs_eq (e3 J m) n
    rw [he] at hd
    exact hd.symm
theorem evL_tP (J : Nat) (x : Nat → Bool) : ∀ l : AFL, ModPwL J l →
    allA x (tPL J l) = allA x l ∧ anyA x (tPL J l) = anyA x l ∧ ∀ m, cntM x m (tPL J l) = cntM x m l
  | .nil, _ => ⟨rfl, rfl, fun _ => rfl⟩
  | .cons f l, h => by
    have ih := evL_tP J x l h.2
    have hf := ev_tP J x f h.1
    refine ⟨?_, ?_, fun m => ?_⟩
    · show (evA x (tP J f) && allA x (tPL J l)) = (evA x f && allA x l)
      rw [hf, ih.1]
    · show (evA x (tP J f) || anyA x (tPL J l)) = (evA x f || anyA x l)
      rw [hf, ih.2.1]
    · show (match evA x (tP J f) with | true => wrapM m (cntM x m (tPL J l) + 1) | false => cntM x m (tPL J l)) =
        (match evA x f with | true => wrapM m (cntM x m l + 1) | false => cntM x m l)
      rw [hf, ih.2.2 m]
end

theorem modL_dl : ∀ j L, ModP3L L → ModP3L (dl j L)
  | 0, _, _ => trivial
  | j + 1, L, h => ⟨⟨rfl, modL_subsK L _ h⟩, modL_dl j L h⟩

mutual
/-- **tP leaves only MOD 3 gates.** -/
theorem modP3_tP (J : Nat) : ∀ f : AF, ModP3 (tP J f)
  | .var _ => trivial
  | .neg f => modP3_tP J f
  | .andG l => modP3L_tP J l
  | .orG l => modP3L_tP J l
  | .modG _ l => modL_dl _ _ (modP3L_tP J l)
theorem modP3L_tP (J : Nat) : ∀ l : AFL, ModP3L (tPL J l)
  | .nil => trivial
  | .cons f l => ⟨modP3_tP J f, modP3L_tP J l⟩
end

theorem lenL_tPL (J : Nat) : ∀ l : AFL, lenL (tPL J l) = lenL l
  | .nil => rfl
  | .cons _ l => congrArg (· + 1) (lenL_tPL J l)

theorem fanL_dl (K : Nat) (hK : 2 ≤ K) : ∀ j L, FanKL K L → FanKL K (dl j L)
  | 0, _, _ => trivial
  | j + 1, L, h => ⟨fanL_subsK K hK L _ h, fanL_dl K hK j L h⟩

mutual
/-- **tP keeps fan-in ≤ K (J ≤ K, 2 ≤ K).** -/
theorem fanK_tP (J K : Nat) (hJ : J ≤ K) (hK : 2 ≤ K) : ∀ f : AF, FanK K f → FanK K (tP J f)
  | .var _, _ => trivial
  | .neg f, h => fanK_tP J K hJ hK f h
  | .andG l, h => ⟨by rw [lenL_tPL]; exact h.1, fanKL_tP J K hJ hK l h.2⟩
  | .orG l, h => ⟨by rw [lenL_tPL]; exact h.1, fanKL_tP J K hJ hK l h.2⟩
  | .modG m l, h => ⟨by rw [len_dl]; exact Nat.le_trans (e3_le J m) hJ, fanL_dl K hK _ _ (fanKL_tP J K hJ hK l h)⟩
theorem fanKL_tP (J K : Nat) (hJ : J ≤ K) (hK : 2 ≤ K) : ∀ l : AFL, FanKL K l → FanKL K (tPL J l)
  | .nil, _ => trivial
  | .cons f l, h => ⟨fanK_tP J K hJ hK f h.1, fanKL_tP J K hJ hK l h.2⟩
end

end LibAccTP

#print axioms LibAccTP.e3_spec
#print axioms LibAccTP.e3_le
#print axioms LibAccTP.len_dl
#print axioms LibAccTP.any_dl
#print axioms LibAccTP.ev_tP
#print axioms LibAccTP.evL_tP
#print axioms LibAccTP.modL_dl
#print axioms LibAccTP.modP3_tP
#print axioms LibAccTP.modP3L_tP
#print axioms LibAccTP.lenL_tPL
#print axioms LibAccTP.fanL_dl
#print axioms LibAccTP.fanK_tP
#print axioms LibAccTP.fanKL_tP

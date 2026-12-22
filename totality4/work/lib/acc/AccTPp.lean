/-
  lib/acc/AccTPp.lean — T46 shared library, P vs NP cell 5' (round 265, route (ii) for prime powers p^j): removing all
  MOD p^j gates for a prime p = k + 1, the p-analogue of AccTP. eP J m finds j ≤ J with p^j = m (eP_spec), dlP j L is
  the list of the j gates MOD p (AND-p^i-subsets of L), i < j, and tPp J replaces every MOD m gate by
  OR (dlP (eP J m) (children)). For formulas whose moduli are powers p^j, j ≤ J (ModPpw J), tPp keeps every value
  (ev_tPp, via AccDigitsP.dgsP_eq), leaves only MOD p gates (modPp_tPp, so AccFpLower applies), and keeps fan-in ≤ K
  when J ≤ K and 2 ≤ K (fanK_tPp).
    modPL_app, modP_andP, modPL_mapA, modPL_subsK, eP_spec, eP_le, len_dlP, any_dlP, ev_tPp, evL_tPp, modL_dlP,
    modPp_tPp, modPpL_tPp, lenL_tPLp, fanL_dlP, fanK_tPp, fanKL_tPp
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDigitsP
import lib.acc.AccTP
import lib.acc.AccFpAp

namespace LibAccTPp
open Found.Pnp815 LibMod LibAccBinom LibAccMod9 LibAccT9 LibAccSubsK LibAccDigits LibAccF3Ap LibAccEwAF3 LibAccDigitsP
  LibAccFpAp

theorem modPL_app (P : Nat) : ∀ a b : AFL, ModPpL P a → ModPpL P b → ModPpL P (appL a b)
  | .nil, _, _, hb => hb
  | .cons _ a, b, ha, hb => ⟨ha.1, modPL_app P a b ha.2 hb⟩

theorem modP_andP (P : Nat) (f g : AF) (hf : ModPp P f) (hg : ModPp P g) : ModPp P (andP f g) := ⟨hf, hg, trivial⟩

theorem modPL_mapA (P : Nat) (f : AF) (hf : ModPp P f) : ∀ l, ModPpL P l → ModPpL P (mapA f l)
  | .nil, _ => trivial
  | .cons g l, h => ⟨modP_andP P f g hf h.1, modPL_mapA P f hf l h.2⟩

theorem modPL_subsK (P : Nat) : ∀ (l : AFL) (k : Nat), ModPpL P l → ModPpL P (subsK l k)
  | .nil, 0, _ => ⟨trivial, trivial⟩
  | .nil, _ + 1, _ => trivial
  | .cons _ _, 0, _ => ⟨trivial, trivial⟩
  | .cons f l, k + 1, h => modPL_app P _ _ (modPL_mapA P f h.1 _ (modPL_subsK P l k h.2)) (modPL_subsK P l (k + 1) h.2)

def eP (k : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | J + 1, m => cond (Nat.beq ((k + 1) ^ (J + 1)) m) (J + 1) (eP k J m)

theorem eP_spec (k : Nat) : ∀ J m j, j ≤ J → (k + 1) ^ j = m → (k + 1) ^ (eP k J m) = m
  | 0, m, j, hj, hm => by
    match j, hj with
    | 0, _ => exact hm
    | j + 1, h => exact absurd h (Nat.not_succ_le_zero j)
  | J + 1, m, j, hj, hm => by
    show (k + 1) ^ (cond (Nat.beq ((k + 1) ^ (J + 1)) m) (J + 1) (eP k J m)) = m
    cases hb : Nat.beq ((k + 1) ^ (J + 1)) m with
    | true => exact beq_true hb
    | false =>
      show (k + 1) ^ (eP k J m) = m
      match Nat.le.dest hj with
      | ⟨0, hk⟩ =>
        have : j = J + 1 := hk
        rw [this] at hm
        rw [hm] at hb
        exact absurd (beq_self m) (by rw [hb]; exact fun e => Bool.noConfusion e)
      | ⟨i + 1, hk⟩ =>
        exact eP_spec k J m j (Nat.le.intro (Nat.succ.inj (show j + i + 1 = J + 1 by rw [← hk]; lib_nat))) hm

theorem eP_le (k : Nat) : ∀ J m, eP k J m ≤ J
  | 0, _ => Nat.le_refl 0
  | J + 1, m => by
    show cond (Nat.beq ((k + 1) ^ (J + 1)) m) (J + 1) (eP k J m) ≤ J + 1
    cases Nat.beq ((k + 1) ^ (J + 1)) m with
    | true => exact Nat.le_refl _
    | false => exact Nat.le_succ_of_le (eP_le k J m)

def dlP (k : Nat) : Nat → AFL → AFL
  | 0, _ => .nil
  | j + 1, L => .cons (.modG (k + 1) (subsK L ((k + 1) ^ j))) (dlP k j L)

theorem len_dlP (k : Nat) : ∀ j L, lenL (dlP k j L) = j
  | 0, _ => rfl
  | j + 1, L => congrArg (· + 1) (len_dlP k j L)

theorem any_dlP (k : Nat) (x : Nat → Bool) : ∀ j L, anyA x (dlP k j L) = dgsP k j (cntN x L)
  | 0, _ => rfl
  | j + 1, L => by
    show (nzN (cntM x (k + 1) (subsK L ((k + 1) ^ j))) || anyA x (dlP k j L)) = (dgsP k j (cntN x L) || nzN (md (k + 1) (ch (cntN x L) ((k + 1) ^ j))))
    rw [any_dlP k x j L, cntM_md x (k + 1) (Nat.zero_lt_succ k), cnt_subsK]
    cases dgsP k j (cntN x L) <;> cases nzN (md (k + 1) (ch (cntN x L) ((k + 1) ^ j))) <;> rfl

mutual
def tPp (k : Nat) (J : Nat) : AF → AF
  | .var i => .var i
  | .neg f => .neg (tPp k J f)
  | .andG l => .andG (tPLp k J l)
  | .orG l => .orG (tPLp k J l)
  | .modG m l => .orG (dlP k (eP k J m) (tPLp k J l))
def tPLp (k : Nat) (J : Nat) : AFL → AFL
  | .nil => .nil
  | .cons f l => .cons (tPp k J f) (tPLp k J l)
end

mutual
def ModPpw (k : Nat) (J : Nat) : AF → Prop
  | .var _ => True
  | .neg f => ModPpw k J f
  | .andG l => ModPpwL k J l
  | .orG l => ModPpwL k J l
  | .modG m l => (∃ j, j ≤ J ∧ (k + 1) ^ j = m) ∧ ModPpwL k J l
def ModPpwL (k : Nat) (J : Nat) : AFL → Prop
  | .nil => True
  | .cons f l => ModPpw k J f ∧ ModPpwL k J l
end

mutual
/-- **tPp k keeps every value.** -/
theorem ev_tPp (k : Nat) (hp : LibZp.Prime1 k) (J : Nat) (x : Nat → Bool) : ∀ f : AF, ModPpw k J f → evA x (tPp k J f) = evA x f
  | .var _, _ => rfl
  | .neg f, h => by show (!evA x (tPp k J f)) = !evA x f; rw [ev_tPp k hp J x f h]
  | .andG l, h => (evL_tPp k hp J x l h).1
  | .orG l, h => (evL_tPp k hp J x l h).2.1
  | .modG m l, ⟨⟨j, hj, hm⟩, hl⟩ => by
    have hc := (evL_tPp k hp J x l hl).2.2
    have he := eP_spec k J m j hj hm
    show anyA x (dlP k (eP k J m) (tPLp k J l)) = nzN (cntM x m l)
    rw [any_dlP k, ← hc m]
    have hpos : 0 < m := by rw [← he]; exact LibAccAllVp.powP_pos (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) _
    rw [cntM_md x m hpos]
    generalize cntN x (tPLp k J l) = n
    have hd := dgsP_eq k hp (eP k J m) n
    rw [he] at hd
    exact hd.symm
theorem evL_tPp (k : Nat) (hp : LibZp.Prime1 k) (J : Nat) (x : Nat → Bool) : ∀ l : AFL, ModPpwL k J l →
    allA x (tPLp k J l) = allA x l ∧ anyA x (tPLp k J l) = anyA x l ∧ ∀ m, cntM x m (tPLp k J l) = cntM x m l
  | .nil, _ => ⟨rfl, rfl, fun _ => rfl⟩
  | .cons f l, h => by
    have ih := evL_tPp k hp J x l h.2
    have hf := ev_tPp k hp J x f h.1
    refine ⟨?_, ?_, fun m => ?_⟩
    · show (evA x (tPp k J f) && allA x (tPLp k J l)) = (evA x f && allA x l)
      rw [hf, ih.1]
    · show (evA x (tPp k J f) || anyA x (tPLp k J l)) = (evA x f || anyA x l)
      rw [hf, ih.2.1]
    · show (match evA x (tPp k J f) with | true => wrapM m (cntM x m (tPLp k J l) + 1) | false => cntM x m (tPLp k J l)) =
        (match evA x f with | true => wrapM m (cntM x m l + 1) | false => cntM x m l)
      rw [hf, ih.2.2 m]
end

theorem modL_dlP (k : Nat) : ∀ j L, ModPpL (k + 1) L → ModPpL (k + 1) (dlP k j L)
  | 0, _, _ => trivial
  | j + 1, L, h => ⟨⟨rfl, modPL_subsK (k + 1) L _ h⟩, modL_dlP k j L h⟩

mutual
/-- **tPp k leaves only MOD p gates.** -/
theorem modPp_tPp (k : Nat) (J : Nat) : ∀ f : AF, ModPp (k + 1) (tPp k J f)
  | .var _ => trivial
  | .neg f => modPp_tPp k J f
  | .andG l => modPpL_tPp k J l
  | .orG l => modPpL_tPp k J l
  | .modG _ l => modL_dlP k _ _ (modPpL_tPp k J l)
theorem modPpL_tPp (k : Nat) (J : Nat) : ∀ l : AFL, ModPpL (k + 1) (tPLp k J l)
  | .nil => trivial
  | .cons f l => ⟨modPp_tPp k J f, modPpL_tPp k J l⟩
end

theorem lenL_tPLp (k : Nat) (J : Nat) : ∀ l : AFL, lenL (tPLp k J l) = lenL l
  | .nil => rfl
  | .cons _ l => congrArg (· + 1) (lenL_tPLp k J l)

theorem fanL_dlP (k : Nat) (K : Nat) (hK : 2 ≤ K) : ∀ j L, FanKL K L → FanKL K (dlP k j L)
  | 0, _, _ => trivial
  | j + 1, L, h => ⟨fanL_subsK K hK L _ h, fanL_dlP k K hK j L h⟩

mutual
/-- **tPp k keeps fan-in ≤ K (J ≤ K, 2 ≤ K).** -/
theorem fanK_tPp (k : Nat) (J K : Nat) (hJ : J ≤ K) (hK : 2 ≤ K) : ∀ f : AF, FanK K f → FanK K (tPp k J f)
  | .var _, _ => trivial
  | .neg f, h => fanK_tPp k J K hJ hK f h
  | .andG l, h => ⟨by rw [lenL_tPLp k]; exact h.1, fanKL_tPp k J K hJ hK l h.2⟩
  | .orG l, h => ⟨by rw [lenL_tPLp k]; exact h.1, fanKL_tPp k J K hJ hK l h.2⟩
  | .modG m l, h => ⟨by rw [len_dlP k]; exact Nat.le_trans (eP_le k J m) hJ, fanL_dlP k K hK _ _ (fanKL_tPp k J K hJ hK l h)⟩
theorem fanKL_tPp (k : Nat) (J K : Nat) (hJ : J ≤ K) (hK : 2 ≤ K) : ∀ l : AFL, FanKL K l → FanKL K (tPLp k J l)
  | .nil, _ => trivial
  | .cons f l, h => ⟨fanK_tPp k J K hJ hK f h.1, fanKL_tPp k J K hJ hK l h.2⟩
end

end LibAccTPp

#print axioms LibAccTPp.modPL_app
#print axioms LibAccTPp.modP_andP
#print axioms LibAccTPp.modPL_mapA
#print axioms LibAccTPp.modPL_subsK
#print axioms LibAccTPp.eP_spec
#print axioms LibAccTPp.eP_le
#print axioms LibAccTPp.len_dlP
#print axioms LibAccTPp.any_dlP
#print axioms LibAccTPp.ev_tPp
#print axioms LibAccTPp.evL_tPp
#print axioms LibAccTPp.modL_dlP
#print axioms LibAccTPp.modPp_tPp
#print axioms LibAccTPp.modPpL_tPp
#print axioms LibAccTPp.lenL_tPLp
#print axioms LibAccTPp.fanL_dlP
#print axioms LibAccTPp.fanK_tPp
#print axioms LibAccTPp.fanKL_tPp

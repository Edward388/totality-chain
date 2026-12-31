/-
  lib/AOddPerfectNo3.lean — T46 shared library (an odd perfect number prime to 3 has at least 7 prime factors):
    L = [(P_1, a_1), ...] with p_i = P_i + 1 primes, P_1 < P_2 < ... (chainP), n = prod p_i^(a_i)   (AOddPerfectList).
    allLe B L        entrywise lower bounds P_i ≥ b_i
    ppT, qqT         prod (b_i + 1), prod b_i over the positions of L
    mono             allLe B L, b_i ≥ 1, |L| ≤ |B|  ⇒  pp L · qqT B L ≤ ppT B L · qq L   (p/(p-1) decreases)
    gap46 ... gap1618   no prime strictly between consecutive entries of B6 = [4, 6, 10, 12, 16, 18] (p = 5, 7, 11, 13, 17, 19)
    bound_chain      increasing primes starting at ≥ b_1 dominate a gap-valid bound list
    no3_lt7          increasing odd primes all ≥ 5, at most 6 of them  ⇒  prod p_i^(a_i) is not perfect
                     (5/4 · 7/6 · 11/10 · 13/12 · 17/16 · 19/18 < 2)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AOddPerfectList
import lib.AOddPerfect3Class

namespace LibAOddPerfectNo3
open DetChain LibInt LibAOddPerfectList LibAOddPerfect3Class

def allLe : List Nat → List (Nat × Nat) → Prop
  | [], _ => True
  | _ :: _, [] => True
  | b :: B, x :: L => b ≤ x.1 ∧ allLe B L

def ppT : List Nat → List (Nat × Nat) → Nat
  | [], _ => 1
  | _ :: _, [] => 1
  | b :: B, _ :: L => (b + 1) * ppT B L

def qqT : List Nat → List (Nat × Nat) → Nat
  | [], _ => 1
  | _ :: _, [] => 1
  | b :: B, _ :: L => b * qqT B L

def lenLe : List Nat → List (Nat × Nat) → Prop
  | _, [] => True
  | [], _ :: _ => False
  | _ :: B, _ :: L => lenLe B L

theorem ratio (x y : Nat) (h : y ≤ x) : (x + 1) * y ≤ (y + 1) * x := by
  rw [show (x + 1) * y = x * y + y by lib_nat, show (y + 1) * x = x * y + x by lib_nat]
  exact Nat.add_le_add_left h _

/-- **Monotonicity of prod p/(p-1).** -/
theorem mono : ∀ (B : List Nat) (L : List (Nat × Nat)), lenLe B L → allLe B L → allL (fun b => 1 ≤ b) B →
    pp L * qqT B L ≤ ppT B L * qq L
  | [], [], _, _, _ => Nat.le_refl _
  | [], _ :: _, hl, _, _ => hl.elim
  | _ :: _, [], _, _, _ => Nat.le_refl _
  | b :: B, x :: L, hl, ha, hb => by
    have ih := mono B L hl ha.2 hb.2
    show (x.1 + 1) * pp L * (b * qqT B L) ≤ (b + 1) * ppT B L * (x.1 * qq L)
    have r := ratio x.1 b ha.1
    have e1 : (x.1 + 1) * pp L * (b * qqT B L) = ((x.1 + 1) * b) * (pp L * qqT B L) := by
      generalize x.1 + 1 = u; generalize pp L = v; generalize qqT B L = w; lib_nat
    have e2 : (b + 1) * ppT B L * (x.1 * qq L) = ((b + 1) * x.1) * (ppT B L * qq L) := by
      generalize x.1 = u; generalize ppT B L = v; generalize qq L = w; lib_nat
    rw [e1, e2]
    exact Nat.mul_le_mul r ih

theorem qqT_pos : ∀ (B : List Nat) (L : List (Nat × Nat)), allL (fun b => 1 ≤ b) B → 0 < qqT B L
  | [], _, _ => Nat.zero_lt_one
  | _ :: _, [], _ => Nat.zero_lt_one
  | _ :: B, _ :: L, hb => Nat.mul_pos hb.1 (qqT_pos B L hb.2)

/-! ### Prime gaps -/

def gap (b b' : Nat) : Prop := ∀ Q, LibPrimePow.Prime (Q + 1) → b < Q → b' ≤ Q

theorem gap46 : gap 4 6 := fun Q hq h => by
  cases peel (show 5 ≤ Q from h) with
  | inl e => rw [e] at hq; exact absurd hq (comp 2 3 rfl (by decide) (by decide))
  | inr h => exact h

theorem gap610 : gap 6 10 := fun Q hq h => by
  cases peel (show 7 ≤ Q from h) with
  | inl e => rw [e] at hq; exact absurd hq (comp 2 4 rfl (by decide) (by decide))
  | inr h => cases peel h with
    | inl e => rw [e] at hq; exact absurd hq (comp 3 3 rfl (by decide) (by decide))
    | inr h => cases peel h with
      | inl e => rw [e] at hq; exact absurd hq (comp 2 5 rfl (by decide) (by decide))
      | inr h => exact h

theorem gap1012 : gap 10 12 := fun Q hq h => by
  cases peel (show 11 ≤ Q from h) with
  | inl e => rw [e] at hq; exact absurd hq (comp 2 6 rfl (by decide) (by decide))
  | inr h => exact h

theorem gap1216 : gap 12 16 := fun Q hq h => by
  cases peel (show 13 ≤ Q from h) with
  | inl e => rw [e] at hq; exact absurd hq (comp 2 7 rfl (by decide) (by decide))
  | inr h => cases peel h with
    | inl e => rw [e] at hq; exact absurd hq (comp 3 5 rfl (by decide) (by decide))
    | inr h => cases peel h with
      | inl e => rw [e] at hq; exact absurd hq (comp 2 8 rfl (by decide) (by decide))
      | inr h => exact h

theorem gap1618 : gap 16 18 := fun Q hq h => by
  cases peel (show 17 ≤ Q from h) with
  | inl e => rw [e] at hq; exact absurd hq (comp 2 9 rfl (by decide) (by decide))
  | inr h => exact h

def validB : List Nat → Prop
  | [] => True
  | [_] => True
  | b :: b' :: B => gap b b' ∧ validB (b' :: B)

def chainP : List (Nat × Nat) → Prop
  | [] => True
  | [_] => True
  | x :: y :: L => x.1 < y.1 ∧ chainP (y :: L)

def headGe (b : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | x :: _ => b ≤ x.1

/-- **Increasing primes dominate a gap-valid bound list.** -/
theorem bound_chain : ∀ (b : Nat) (B : List Nat) (L : List (Nat × Nat)), validB (b :: B) → primesP L → chainP L →
    headGe b L → lenLe (b :: B) L → allLe (b :: B) L
  | _, _, [], _, _, _, _, _ => trivial
  | _, [], [_], _, _, _, hh, _ => ⟨hh, trivial⟩
  | _, [], _ :: _ :: _, _, _, _, _, hl => hl.elim
  | _, _ :: _, [_], _, _, _, hh, _ => ⟨hh, trivial⟩
  | _, b' :: B, _ :: y :: L, hv, hp, hc, hh, hl =>
    ⟨hh, bound_chain b' B (y :: L) hv.2 hp.2 hc.2
      (hv.1 y.1 hp.2.1 (Nat.lt_of_le_of_lt hh hc.1)) hl⟩

theorem chain_gt : ∀ (x : Nat × Nat) (L : List (Nat × Nat)), chainP (x :: L) → allL (fun y => x.1 < y.1) L
  | _, [], _ => trivial
  | x, y :: L, h => ⟨h.1, by
      have ih := chain_gt y L h.2
      exact allL_mono (fun z hz => Nat.lt_trans h.1 hz) L ih⟩
where
  allL_mono {f g : Nat × Nat → Prop} (hfg : ∀ z, f z → g z) : ∀ L : List (Nat × Nat), allL f L → allL g L
    | [], _ => trivial
    | z :: L, h => ⟨hfg z h.1, allL_mono hfg L h.2⟩

theorem chain_distinct : ∀ L : List (Nat × Nat), chainP L → distinctP L
  | [], _ => trivial
  | x :: L, h => ⟨chain_gt.allL_mono (fun z hz => Nat.ne_of_gt hz) L (chain_gt x L h),
      chain_distinct L (by cases L with
        | nil => trivial
        | cons y L => exact h.2)⟩

def B6 : List Nat := [4, 6, 10, 12, 16, 18]

theorem valid6 : validB B6 := ⟨gap46, gap610, gap1012, gap1216, gap1618, trivial⟩

theorem pos6 : allL (fun b => 1 ≤ b) B6 := ⟨by decide, by decide, by decide, by decide, by decide, by decide, trivial⟩

/-- the bound products for every length up to 6: prod (b+1) ≤ 2 prod b -/
theorem ppT_le : ∀ L : List (Nat × Nat), lenLe B6 L → ppT B6 L ≤ 2 * qqT B6 L
  | [], _ => Nat.le_of_ble_eq_true rfl
  | [_], _ => Nat.le_of_ble_eq_true rfl
  | [_, _], _ => Nat.le_of_ble_eq_true rfl
  | [_, _, _], _ => Nat.le_of_ble_eq_true rfl
  | [_, _, _, _], _ => Nat.le_of_ble_eq_true rfl
  | [_, _, _, _, _], _ => Nat.le_of_ble_eq_true rfl
  | [_, _, _, _, _, _], _ => Nat.le_of_ble_eq_true rfl
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, h => h.elim

/-- **An odd perfect number prime to 3 has at least seven prime factors.** -/
theorem no3_lt7 (x : Nat × Nat) (L : List (Nat × Nat)) (hp : primesP (x :: L)) (hc : chainP (x :: L))
    (h5 : 4 ≤ x.1) (hlen : lenLe B6 (x :: L)) :
    LibDivFun.sig intR 1 (nval (x :: L)) ≠ 2 * ((nval (x :: L) : Nat) : Int) := by
  apply not_perfect_list x L hp (chain_distinct _ hc)
  have ha := bound_chain 4 [6, 10, 12, 16, 18] (x :: L) valid6 hp hc h5 hlen
  have hm := mono B6 (x :: L) hlen ha pos6
  have hb := ppT_le (x :: L) hlen
  have hq := qqT_pos B6 (x :: L) pos6
  apply Nat.le_of_mul_le_mul_right (c := qqT B6 (x :: L)) _ hq
  have h2 : ppT B6 (x :: L) * qq (x :: L) ≤ 2 * qqT B6 (x :: L) * qq (x :: L) := Nat.mul_le_mul_right _ hb
  have e : 2 * qqT B6 (x :: L) * qq (x :: L) = 2 * qq (x :: L) * qqT B6 (x :: L) := by
    generalize qqT B6 (x :: L) = u; generalize qq (x :: L) = v; lib_nat
  exact Nat.le_trans hm (e ▸ h2)

end LibAOddPerfectNo3

#print axioms LibAOddPerfectNo3.mono
#print axioms LibAOddPerfectNo3.gap610
#print axioms LibAOddPerfectNo3.gap1216
#print axioms LibAOddPerfectNo3.bound_chain
#print axioms LibAOddPerfectNo3.chain_distinct
#print axioms LibAOddPerfectNo3.ppT_le
#print axioms LibAOddPerfectNo3.no3_lt7

#print axioms LibAOddPerfectNo3.ratio
#print axioms LibAOddPerfectNo3.qqT_pos
#print axioms LibAOddPerfectNo3.gap46
#print axioms LibAOddPerfectNo3.gap1012
#print axioms LibAOddPerfectNo3.gap1618
#print axioms LibAOddPerfectNo3.chain_gt
#print axioms LibAOddPerfectNo3.valid6
#print axioms LibAOddPerfectNo3.pos6

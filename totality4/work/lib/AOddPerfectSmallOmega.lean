/-
  lib/AOddPerfectSmallOmega.lean — T46 shared library (odd perfect numbers with 4 or 5 prime factors):
    not_perfect_of_allLe   increasing primes dominating a bound list B with prod (b+1) ≤ 2 prod b  ⇒  not perfect
    gap1822                no prime among 20, 21, 22 (p = 19 → 23)
    four_q_le7             increasing odd primes p < q < ... with p = 3, q ≥ 11, at most 4 of them  ⇒  not perfect
                           (3/2 · 11/10 · 13/12 · 17/16 < 2): a 4-factor odd perfect number has q ∈ {5, 7}
    five_q_le11            same with q ≥ 13, at most 5 primes (3/2 · 13/12 · 17/16 · 19/18 · 23/22 < 2):
                           a 5-factor odd perfect number has q ∈ {5, 7, 11}
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AOddPerfectNo3

namespace LibAOddPerfectSmallOmega
open DetChain LibInt LibAOddPerfectList LibAOddPerfect3Class LibAOddPerfectNo3

/-- **Abundancy bound from a dominated list.** -/
theorem not_perfect_of_allLe (B : List Nat) (x : Nat × Nat) (L : List (Nat × Nat)) (hp : primesP (x :: L))
    (hc : chainP (x :: L)) (hpos : allL (fun b => 1 ≤ b) B) (ha : allLe B (x :: L)) (hlen : lenLe B (x :: L))
    (hb : ppT B (x :: L) ≤ 2 * qqT B (x :: L)) :
    LibDivFun.sig intR 1 (nval (x :: L)) ≠ 2 * ((nval (x :: L) : Nat) : Int) := by
  apply not_perfect_list x L hp (chain_distinct _ hc)
  have hm := mono B (x :: L) hlen ha hpos
  have hq := qqT_pos B (x :: L) hpos
  apply Nat.le_of_mul_le_mul_right (c := qqT B (x :: L)) _ hq
  have h2 : ppT B (x :: L) * qq (x :: L) ≤ 2 * qqT B (x :: L) * qq (x :: L) := Nat.mul_le_mul_right _ hb
  have e : 2 * qqT B (x :: L) * qq (x :: L) = 2 * qq (x :: L) * qqT B (x :: L) := by
    generalize qqT B (x :: L) = u; generalize qq (x :: L) = v; lib_nat
  exact Nat.le_trans hm (e ▸ h2)

theorem gap1822 : gap 18 22 := fun Q hq h => by
  cases peel (show 19 ≤ Q from h) with
  | inl e => rw [e] at hq; exact absurd hq (comp 2 10 rfl (by decide) (by decide))
  | inr h => cases peel h with
    | inl e => rw [e] at hq; exact absurd hq (comp 3 7 rfl (by decide) (by decide))
    | inr h => cases peel h with
      | inl e => rw [e] at hq; exact absurd hq (comp 2 11 rfl (by decide) (by decide))
      | inr h => exact h

/-- **A 4-factor odd perfect number p < q < r < s has p = 3 ⇒ q ≤ 7.** -/
theorem four_q_le7 (x y : Nat × Nat) (L : List (Nat × Nat)) (hp : primesP (x :: y :: L)) (hc : chainP (x :: y :: L))
    (hx : x.1 = 2) (hy : 10 ≤ y.1) (hlen : lenLe [2, 10, 12, 16] (x :: y :: L)) :
    LibDivFun.sig intR 1 (nval (x :: y :: L)) ≠ 2 * ((nval (x :: y :: L) : Nat) : Int) := by
  have hv : validB [10, 12, 16] := ⟨gap1012, gap1216, trivial⟩
  have ha : allLe [2, 10, 12, 16] (x :: y :: L) :=
    ⟨Nat.le_of_eq hx.symm, bound_chain 10 [12, 16] (y :: L) hv hp.2 hc.2 hy hlen⟩
  apply not_perfect_of_allLe [2, 10, 12, 16] x (y :: L) hp hc
    ⟨by decide, by decide, by decide, by decide, trivial⟩ ha hlen
  match L, hlen with
  | [], _ => exact Nat.le_of_ble_eq_true rfl
  | [_], _ => exact Nat.le_of_ble_eq_true rfl
  | [_, _], _ => exact Nat.le_of_ble_eq_true rfl
  | _ :: _ :: _ :: _, h => exact h.elim

/-- **A 5-factor odd perfect number p < q < ... has p = 3 ⇒ q ≤ 11.** -/
theorem five_q_le11 (x y : Nat × Nat) (L : List (Nat × Nat)) (hp : primesP (x :: y :: L)) (hc : chainP (x :: y :: L))
    (hx : x.1 = 2) (hy : 12 ≤ y.1) (hlen : lenLe [2, 12, 16, 18, 22] (x :: y :: L)) :
    LibDivFun.sig intR 1 (nval (x :: y :: L)) ≠ 2 * ((nval (x :: y :: L) : Nat) : Int) := by
  have hv : validB [12, 16, 18, 22] := ⟨gap1216, gap1618, gap1822, trivial⟩
  have ha : allLe [2, 12, 16, 18, 22] (x :: y :: L) :=
    ⟨Nat.le_of_eq hx.symm, bound_chain 12 [16, 18, 22] (y :: L) hv hp.2 hc.2 hy hlen⟩
  apply not_perfect_of_allLe [2, 12, 16, 18, 22] x (y :: L) hp hc
    ⟨by decide, by decide, by decide, by decide, by decide, trivial⟩ ha hlen
  match L, hlen with
  | [], _ => exact Nat.le_of_ble_eq_true rfl
  | [_], _ => exact Nat.le_of_ble_eq_true rfl
  | [_, _], _ => exact Nat.le_of_ble_eq_true rfl
  | [_, _, _], _ => exact Nat.le_of_ble_eq_true rfl
  | _ :: _ :: _ :: _ :: _, h => exact h.elim

end LibAOddPerfectSmallOmega

#print axioms LibAOddPerfectSmallOmega.not_perfect_of_allLe
#print axioms LibAOddPerfectSmallOmega.gap1822
#print axioms LibAOddPerfectSmallOmega.four_q_le7
#print axioms LibAOddPerfectSmallOmega.five_q_le11

/-
  T330 piece 2638. found/Pnp2638 -- H67 path (i), piece K6b: the rounds of OPS Theorem 4.
  One round appends to the point list ps the candidate y = amin A cands with the least approximate count. If some
  candidate y* is good, D E(ps ++ [y*]) <= (D - 1) E(ps) (Lemma 23 of OPS, Pnp2605), and the counts are q-approximate,
  then (q - 1) D E(ps ++ [y]) <= (q + 1)(D - 1) E(ps) (round_step, from approx_choice of Pnp2636). Iterating a step
  with a E(ps ++ [step ps]) <= b E(ps) for t rounds gives a^t E(after t rounds) <= b^t E(ps) (rounds). With
  q - 1 >= 2D the factor (q + 1)(D - 1) is below (q - 1) D (factor_lt), so the consistent count falls geometrically.
    * iterP, rounds, round_step, factor_lt.
  CIC dependence: none.
-/
import found.Pnp2636
namespace Found.Pnp2638
set_option autoImplicit false

/-- t rounds of appending the chosen point. -/
def iterP {X : Type} (step : List X -> X) : Nat -> List X -> List X
  | 0, ps => ps
  | t + 1, ps => iterP step t (ps ++ [step ps])

/-- **t rounds: a^t E(after) <= b^t E(before).** -/
theorem rounds {X : Type} (E : List X -> Nat) (step : List X -> X) (a b : Nat)
    (hstep : forall ps, a * E (ps ++ [step ps]) ≤ b * E ps) : forall (t : Nat) (ps : List X),
    a ^ t * E (iterP step t ps) ≤ b ^ t * E ps
  | 0, ps => by show 1 * E ps ≤ 1 * E ps; exact Nat.le_refl _
  | t + 1, ps => by
    have ih := rounds E step a b hstep t (ps ++ [step ps])
    show a ^ (t + 1) * E (iterP step t (ps ++ [step ps])) ≤ b ^ (t + 1) * E ps
    have e1 : a ^ (t + 1) * E (iterP step t (ps ++ [step ps])) = a * (a ^ t * E (iterP step t (ps ++ [step ps]))) := by
      rw [Nat.pow_succ]; lib_nat
    have e2 : b ^ (t + 1) * E ps = b ^ t * (b * E ps) := by rw [Nat.pow_succ]; lib_nat
    rw [e1, e2]
    refine Nat.le_trans (Nat.mul_le_mul_left a ih) ?_
    have e3 : a * (b ^ t * E (ps ++ [step ps])) = b ^ t * (a * E (ps ++ [step ps])) := by lib_nat
    rw [e3]
    exact Nat.mul_le_mul_left _ (hstep ps)

/-- **One round with approximate counts and a good candidate.** -/
theorem round_step {X : Type} (A E : List X -> Nat) (q D : Nat) (y0 : X) (ps cands : List X) (hne : cands ≠ [])
    (hlo : forall y, List.Mem y cands -> (q - 1) * E (ps ++ [y]) ≤ q * A (ps ++ [y]))
    (hhi : forall y, List.Mem y cands -> q * A (ps ++ [y]) ≤ (q + 1) * E (ps ++ [y]))
    (ystar : X) (hs : List.Mem ystar cands) (hg : D * E (ps ++ [ystar]) ≤ (D - 1) * E ps) :
    (q - 1) * D * E (ps ++ [Found.Pnp2636.amin (fun y => A (ps ++ [y])) y0 cands]) ≤ (q + 1) * (D - 1) * E ps := by
  have h := (Found.Pnp2636.approx_choice (fun y => A (ps ++ [y])) (fun y => E (ps ++ [y])) q y0 cands hne hlo hhi ystar hs).2
  have e1 : (q - 1) * D * E (ps ++ [Found.Pnp2636.amin (fun y => A (ps ++ [y])) y0 cands]) =
      D * ((q - 1) * E (ps ++ [Found.Pnp2636.amin (fun y => A (ps ++ [y])) y0 cands])) := by lib_nat
  have e2 : (q + 1) * (D - 1) * E ps = (q + 1) * ((D - 1) * E ps) := by lib_nat
  rw [e1, e2]
  refine Nat.le_trans (Nat.mul_le_mul_left D h) ?_
  have e3 : D * ((q + 1) * E (ps ++ [ystar])) = (q + 1) * (D * E (ps ++ [ystar])) := by lib_nat
  rw [e3]
  exact Nat.mul_le_mul_left _ hg

/-- **With q - 1 = 2D' + r and D' = D + 1, the round factor (q + 1)(D' - 1) is below (q - 1) D'.** -/
theorem factor_lt (D r : Nat) : (2 * (D + 1) + r + 2) * D < (2 * (D + 1) + r) * (D + 1) := by
  have e1 : (2 * (D + 1) + r) * (D + 1) = (2 * (D + 1) + r + 2) * D + ((r + 1) + 1) := by lib_nat
  rw [e1]
  exact Nat.lt_add_of_pos_right (Nat.succ_pos (r + 1))

end Found.Pnp2638

#print axioms Found.Pnp2638.rounds
#print axioms Found.Pnp2638.round_step
#print axioms Found.Pnp2638.factor_lt

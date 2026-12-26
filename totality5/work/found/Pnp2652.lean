/-
  T330 piece 2652. found/Pnp2652 -- H67 path (i), piece K6d-6: the rounds with an additive slack.
  A constant-factor counter cannot tell 0 from 1, so it is run on the count plus one (one extra dummy string):
  A lies between Ec^l and beta (Ec^l + 1). Then one round gives (round_stepS)
      (D+1)^l Ec(ps ++ [amin])^l <= beta D^l Ec(ps)^l + beta (D+1)^l,
  and when 2 beta D^l <= (D+1)^l the value X = Ec^l halves up to an additive 2 beta each round (slack_rounds):
      2^t X(after t rounds) + 2 beta <= X(start) + 2 beta 2^t.
  So after t rounds at most |R|^l / 2^t + 2 beta tuples of consistent circuits remain; the rest is listed (Lemma 21).
    * one_pow', round_stepS, half_step, slack_rounds, mag_roundsS.
  CIC dependence: none.
-/
import found.Pnp2651
namespace Found.Pnp2652
set_option autoImplicit false
open Found.Pnp679 (rdW)
open Found.Pnp2512 (NG runN WFC)
open Found.Pnp2603 (GoodR)
open Found.Pnp2641 (Ec good_round)
open Found.Pnp2648 (pow_le_l mul_pow')

theorem one_pow' : forall l : Nat, 1 ^ l = 1
  | 0 => rfl
  | l + 1 => by show 1 ^ l * 1 = 1; rw [one_pow' l]

/-- **One round with a slack: A between E^l and beta (E^l + 1).** -/
theorem round_stepS {X : Type} (A E : List X -> Nat) (beta D l : Nat) (y0 : X) (ps cands : List X) (hne : cands ≠ [])
    (hlo : forall y, List.Mem y cands -> E (ps ++ [y]) ^ l ≤ A (ps ++ [y]))
    (hhi : forall y, List.Mem y cands -> A (ps ++ [y]) ≤ beta * (E (ps ++ [y]) ^ l + 1))
    (ystar : X) (hs : List.Mem ystar cands) (hg : (D + 1) * E (ps ++ [ystar]) ≤ D * E ps) :
    (D + 1) ^ l * E (ps ++ [Found.Pnp2636.amin (fun y => A (ps ++ [y])) y0 cands]) ^ l ≤
      beta * D ^ l * E ps ^ l + beta * (D + 1) ^ l := by
  have hm := Found.Pnp2636.amin_mem (fun y => A (ps ++ [y])) y0 cands hne
  have h1 : E (ps ++ [Found.Pnp2636.amin (fun y => A (ps ++ [y])) y0 cands]) ^ l ≤ beta * (E (ps ++ [ystar]) ^ l + 1) :=
    Nat.le_trans (hlo _ hm) (Nat.le_trans (Found.Pnp2636.amin_le (fun y => A (ps ++ [y])) y0 cands ystar hs) (hhi ystar hs))
  have h2 : ((D + 1) * E (ps ++ [ystar])) ^ l ≤ (D * E ps) ^ l := pow_le_l _ _ hg l
  rw [mul_pow', mul_pow'] at h2
  refine Nat.le_trans (Nat.mul_le_mul_left _ h1) ?_
  have e2 : (D + 1) ^ l * (beta * (E (ps ++ [ystar]) ^ l + 1)) =
      beta * ((D + 1) ^ l * E (ps ++ [ystar]) ^ l) + beta * (D + 1) ^ l := by lib_nat
  have e3 : beta * D ^ l * E ps ^ l = beta * (D ^ l * E ps ^ l) := by lib_nat
  rw [e2, e3]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h2) _

/-- With 2 beta D^l <= (D+1)^l a round halves X up to 2 beta. -/
theorem half_step (P Xn X beta Dl : Nat) (hP : 1 ≤ P) (h : P * Xn ≤ beta * Dl * X + beta * P)
    (hb : 2 * beta * Dl ≤ P) : 2 * Xn ≤ X + 2 * beta := by
  apply Found.Pnp101.cancel_r hP
  have e1 : 2 * Xn * P = 2 * (P * Xn) := by lib_nat
  have e2 : (X + 2 * beta) * P = P * X + 2 * (beta * P) := by lib_nat
  rw [e1, e2]
  refine Nat.le_trans (Nat.mul_le_mul_left 2 h) ?_
  have e3 : 2 * (beta * Dl * X + beta * P) = 2 * beta * Dl * X + 2 * (beta * P) := by lib_nat
  rw [e3]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right X hb) _

/-- **Halving with slack over t rounds.** -/
theorem slack_rounds {X : Type} (E : List X -> Nat) (step : List X -> X) (beta : Nat)
    (hstep : forall ps, 2 * E (ps ++ [step ps]) ≤ E ps + 2 * beta) : forall (t : Nat) (ps : List X),
    2 ^ t * E (Found.Pnp2638.iterP step t ps) + 2 * beta ≤ E ps + 2 * beta * 2 ^ t
  | 0, ps => by
    show 1 * E ps + 2 * beta ≤ E ps + 2 * beta * 1
    rw [Nat.one_mul, Nat.mul_one]; exact Nat.le_refl _
  | t + 1, ps => by
    have ih := slack_rounds E step beta hstep t (ps ++ [step ps])
    show 2 ^ (t + 1) * E (Found.Pnp2638.iterP step t (ps ++ [step ps])) + 2 * beta ≤ E ps + 2 * beta * 2 ^ (t + 1)
    apply Found.Owf117.cancel_r _ _ (2 * beta)
    have e1 : 2 ^ (t + 1) * E (Found.Pnp2638.iterP step t (ps ++ [step ps])) + 2 * beta + 2 * beta =
        2 * (2 ^ t * E (Found.Pnp2638.iterP step t (ps ++ [step ps])) + 2 * beta) := by rw [Nat.pow_succ]; lib_nat
    have e2 : E ps + 2 * beta * 2 ^ (t + 1) + 2 * beta = E ps + 2 * beta + 2 * (2 * beta * 2 ^ t) := by
      rw [Nat.pow_succ]; lib_nat
    rw [e1, e2]
    refine Nat.le_trans (Nat.mul_le_mul_left 2 ih) ?_
    have e3 : 2 * (E (ps ++ [step ps]) + 2 * beta * 2 ^ t) = 2 * E (ps ++ [step ps]) + 2 * (2 * beta * 2 ^ t) := by lib_nat
    rw [e3]
    exact Nat.add_le_add_right (hstep ps) _

/-- **The rounds on circuits with a counter of Ec^l + 1.** -/
theorem mag_roundsS (n s k h E beta l : Nat) (R : List (Prod (List NG) Nat)) (hR : forall V, List.Mem V R -> GoodR (n + 1) s V)
    (f : List Bool -> Bool) (pts : List (List Bool)) (hpts : forall y, List.Mem y pts -> y.length = n + 1)
    (hkh : k + 1 = (h + 1) + (h + 1)) (hN : pts.length * 2 ^ k < (E + 1) ^ (h + 1))
    (hno : forall (C : List NG) (o : Nat), WFC (n + 1) 0 C -> o < n + 1 + C.length -> C.length ≤ 3 + k * s + 3 * (h + 1) * k ->
      Exists fun y => List.Mem y pts /\ rdW (runN y C) o ≠ f y)
    (A : List (List Bool) -> Nat) (y0 : List Bool)
    (hlo : forall ps y, List.Mem y pts -> Ec f R (ps ++ [y]) ^ l ≤ A (ps ++ [y]))
    (hhi : forall ps y, List.Mem y pts -> A (ps ++ [y]) ≤ beta * (Ec f R (ps ++ [y]) ^ l + 1))
    (hb : 2 * beta * E ^ l ≤ (E + 1) ^ l) (t : Nat) :
    2 ^ t * Ec f R (Found.Pnp2638.iterP (fun ps => Found.Pnp2636.amin (fun y => A (ps ++ [y])) y0 pts) t []) ^ l + 2 * beta ≤
      R.length ^ l + 2 * beta * 2 ^ t := by
  have hne : pts ≠ [] := by
    obtain ⟨y, hy, _⟩ := hno [] 0 True.intro (Nat.succ_pos _) (Nat.zero_le _)
    intro e; rw [e] at hy; cases hy
  have hstep : forall ps, 2 * (Ec f R (ps ++ [Found.Pnp2636.amin (fun y => A (ps ++ [y])) y0 pts])) ^ l ≤
      Ec f R ps ^ l + 2 * beta := fun ps => by
    obtain ⟨ys, hys, hg⟩ := good_round n s k h E R hR f pts hpts hkh hN hno ps
    have r1 := round_stepS A (Ec f R) beta E l y0 ps pts hne (hlo ps) (hhi ps) ys hys hg
    exact half_step ((E + 1) ^ l) _ _ beta (E ^ l) (Nat.le_trans (Nat.le_of_eq (one_pow' l).symm) (Found.Pnp2648.pow_le_l 1 (E + 1) (Nat.succ_le_succ (Nat.zero_le E)) l)) r1 hb
  have r := slack_rounds (fun ps => Ec f R ps ^ l) (fun ps => Found.Pnp2636.amin (fun y => A (ps ++ [y])) y0 pts) beta hstep t []
  have e0 : Ec f R [] = R.length := by
    show (Found.Pnp2607.filt (Found.Pnp2607.rightAll f []) R).length = R.length
    rw [Found.Pnp2641.filt_congr (Found.Pnp2607.rightAll f []) (fun _ => true) (fun _ => rfl) R, Found.Pnp2641.filt_true]
  have r' : 2 ^ t * Ec f R (Found.Pnp2638.iterP (fun ps => Found.Pnp2636.amin (fun y => A (ps ++ [y])) y0 pts) t []) ^ l + 2 * beta ≤
      Ec f R [] ^ l + 2 * beta * 2 ^ t := r
  rw [e0] at r'
  exact r'

end Found.Pnp2652

#print axioms Found.Pnp2652.one_pow'
#print axioms Found.Pnp2652.round_stepS
#print axioms Found.Pnp2652.half_step
#print axioms Found.Pnp2652.slack_rounds
#print axioms Found.Pnp2652.mag_roundsS

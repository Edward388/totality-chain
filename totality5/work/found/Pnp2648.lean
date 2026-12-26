/-
  T330 piece 2648. found/Pnp2648 -- H67 path (i), piece K6d-4: the rounds driven by a constant-factor count of powers.
  Pnp2646 gives a constant-factor approximation A of a count; applied to the l-fold tensor power of the consistent
  circuits it approximates Ec^l (A between Ec^l and beta Ec^l). Choosing the point of least A then loses only the
  factor beta per round, while a good point shrinks Ec^l by (E/(E+1))^l:
    * round_stepP: (E+1)^l Ec(ps ++ [amin])^l <= beta E^l Ec(ps)^l;
    * mag_roundsP: after t rounds, ((E+1)^l)^t Ec(after)^l <= (beta E^l)^t |R|^l.
  For (E+1)^l > beta E^l the count of consistent circuits falls geometrically, as with exact counts (Pnp2641).
    * pow_le_l, mul_pow', round_stepP, mag_roundsP.
  CIC dependence: none.
-/
import found.Pnp2647
namespace Found.Pnp2648
set_option autoImplicit false
open Found.Pnp679 (rdW)
open Found.Pnp2512 (NG runN WFC)
open Found.Pnp2603 (GoodR)
open Found.Pnp2641 (Ec good_round)

theorem pow_le_l (a b : Nat) (h : a ≤ b) : forall l : Nat, a ^ l ≤ b ^ l
  | 0 => Nat.le_refl 1
  | l + 1 => by
    show a ^ l * a ≤ b ^ l * b
    exact Nat.mul_le_mul (pow_le_l a b h l) h

theorem mul_pow' (a b : Nat) : forall l : Nat, (a * b) ^ l = a ^ l * b ^ l
  | 0 => rfl
  | l + 1 => by
    show (a * b) ^ l * (a * b) = a ^ l * a * (b ^ l * b)
    rw [mul_pow' a b l]; lib_nat

/-- **One round with a constant-factor approximation of the l-th power.** -/
theorem round_stepP {X : Type} (A E : List X -> Nat) (beta D l : Nat) (y0 : X) (ps cands : List X) (hne : cands ≠ [])
    (hlo : forall y, List.Mem y cands -> E (ps ++ [y]) ^ l ≤ A (ps ++ [y]))
    (hhi : forall y, List.Mem y cands -> A (ps ++ [y]) ≤ beta * E (ps ++ [y]) ^ l)
    (ystar : X) (hs : List.Mem ystar cands) (hg : (D + 1) * E (ps ++ [ystar]) ≤ D * E ps) :
    (D + 1) ^ l * E (ps ++ [Found.Pnp2636.amin (fun y => A (ps ++ [y])) y0 cands]) ^ l ≤ beta * D ^ l * E ps ^ l := by
  have hm := Found.Pnp2636.amin_mem (fun y => A (ps ++ [y])) y0 cands hne
  have h1 : E (ps ++ [Found.Pnp2636.amin (fun y => A (ps ++ [y])) y0 cands]) ^ l ≤ beta * E (ps ++ [ystar]) ^ l :=
    Nat.le_trans (hlo _ hm) (Nat.le_trans (Found.Pnp2636.amin_le (fun y => A (ps ++ [y])) y0 cands ystar hs) (hhi ystar hs))
  have h2 : ((D + 1) * E (ps ++ [ystar])) ^ l ≤ (D * E ps) ^ l := pow_le_l _ _ hg l
  rw [mul_pow', mul_pow'] at h2
  have e1 : beta * D ^ l * E ps ^ l = beta * (D ^ l * E ps ^ l) := by lib_nat
  rw [e1]
  refine Nat.le_trans (Nat.mul_le_mul_left _ h1) ?_
  have e2 : (D + 1) ^ l * (beta * E (ps ++ [ystar]) ^ l) = beta * ((D + 1) ^ l * E (ps ++ [ystar]) ^ l) := by lib_nat
  rw [e2]
  exact Nat.mul_le_mul_left _ h2

/-- **The rounds on circuits with a constant-factor approximation of Ec^l.** -/
theorem mag_roundsP (n s k h E beta l : Nat) (R : List (Prod (List NG) Nat)) (hR : forall V, List.Mem V R -> GoodR (n + 1) s V)
    (f : List Bool -> Bool) (pts : List (List Bool)) (hpts : forall y, List.Mem y pts -> y.length = n + 1)
    (hkh : k + 1 = (h + 1) + (h + 1)) (hN : pts.length * 2 ^ k < (E + 1) ^ (h + 1))
    (hno : forall (C : List NG) (o : Nat), WFC (n + 1) 0 C -> o < n + 1 + C.length -> C.length ≤ 3 + k * s + 3 * (h + 1) * k ->
      Exists fun y => List.Mem y pts /\ rdW (runN y C) o ≠ f y)
    (A : List (List Bool) -> Nat) (y0 : List Bool)
    (hlo : forall ps y, List.Mem y pts -> Ec f R (ps ++ [y]) ^ l ≤ A (ps ++ [y]))
    (hhi : forall ps y, List.Mem y pts -> A (ps ++ [y]) ≤ beta * Ec f R (ps ++ [y]) ^ l) (t : Nat) :
    ((E + 1) ^ l) ^ t * Ec f R (Found.Pnp2638.iterP (fun ps => Found.Pnp2636.amin (fun y => A (ps ++ [y])) y0 pts) t []) ^ l ≤
      (beta * E ^ l) ^ t * R.length ^ l := by
  have hne : pts ≠ [] := by
    obtain ⟨y, hy, _⟩ := hno [] 0 True.intro (Nat.succ_pos _) (Nat.zero_le _)
    intro e; rw [e] at hy; cases hy
  have hstep : forall ps, (E + 1) ^ l * (Ec f R (ps ++ [Found.Pnp2636.amin (fun y => A (ps ++ [y])) y0 pts])) ^ l ≤
      beta * E ^ l * (Ec f R ps) ^ l := fun ps => by
    obtain ⟨ys, hys, hg⟩ := good_round n s k h E R hR f pts hpts hkh hN hno ps
    exact round_stepP A (Ec f R) beta E l y0 ps pts hne (hlo ps) (hhi ps) ys hys hg
  have r := Found.Pnp2638.rounds (fun ps => Ec f R ps ^ l) (fun ps => Found.Pnp2636.amin (fun y => A (ps ++ [y])) y0 pts)
    ((E + 1) ^ l) (beta * E ^ l) hstep t []
  have e0 : Ec f R [] = R.length := by
    show (Found.Pnp2607.filt (Found.Pnp2607.rightAll f []) R).length = R.length
    rw [Found.Pnp2641.filt_congr (Found.Pnp2607.rightAll f []) (fun _ => true) (fun _ => rfl) R, Found.Pnp2641.filt_true]
  have r' : ((E + 1) ^ l) ^ t * Ec f R (Found.Pnp2638.iterP (fun ps => Found.Pnp2636.amin (fun y => A (ps ++ [y])) y0 pts) t []) ^ l ≤
      (beta * E ^ l) ^ t * Ec f R [] ^ l := r
  rw [e0] at r'
  exact r'

end Found.Pnp2648

#print axioms Found.Pnp2648.pow_le_l
#print axioms Found.Pnp2648.mul_pow'
#print axioms Found.Pnp2648.round_stepP
#print axioms Found.Pnp2648.mag_roundsP

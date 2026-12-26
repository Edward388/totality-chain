/-
  T330 piece 2641. found/Pnp2641 -- H67 path (i), piece K6e: the rounds with approximate counts, on circuits.
  Let R be all well-formed circuits of size s on n + 1 inputs (allR, Pnp2621) and Ec ps the number of them right on f at
  every point of ps. When f has no small circuit on pts, every round has a good point (good_round, from good_point of
  Pnp2605 and step_bound of Pnp2607): (E + 1) Ec(ps ++ [y]) <= E Ec(ps). The circuit keeps instead the point of least
  approximate count; with q-approximate counts A, t rounds from the empty list give
  ((q - 1)(E + 1))^t Ec(after t rounds) <= ((q + 1) E)^t |R| (mag_rounds, via round_step and rounds of Pnp2638).
    * rightAll_app, filt_congr, filt_true, bool_comm, ec_snoc, good_round, mag_rounds.
  CIC dependence: none.
-/
import found.Pnp2640
namespace Found.Pnp2641
set_option autoImplicit false
open Found.Pnp679 (rdW)
open Found.Pnp2512 (NG runN WFC)
open Found.Pnp2600 (votes)
open Found.Pnp2603 (GoodR)
open Found.Pnp2607 (filt rightAll mem_filt filt_and step_bound)

theorem rightAll_app (f : List Bool -> Bool) (V : Prod (List NG) Nat) : forall l r : List (List Bool),
    rightAll f (l ++ r) V = (rightAll f l V && rightAll f r V)
  | [], _ => rfl
  | y :: l, r => by
    show (!(xor (votes y V) (f y)) && rightAll f (l ++ r) V) = ((!(xor (votes y V) (f y)) && rightAll f l V) && rightAll f r V)
    rw [rightAll_app f V l r]
    cases (!(xor (votes y V) (f y))) <;> rfl

theorem filt_congr {A : Type} (p q : A -> Bool) (h : forall a, p a = q a) : forall l : List A, filt p l = filt q l
  | [] => rfl
  | a :: l => by
    show cond (p a) (a :: filt p l) (filt p l) = cond (q a) (a :: filt q l) (filt q l)
    rw [h a, filt_congr p q h l]

theorem filt_true {A : Type} : forall l : List A, filt (fun _ => true) l = l
  | [] => rfl
  | a :: l => by show a :: filt _ l = a :: l; rw [filt_true l]

theorem bool_comm (a b : Bool) : (a && (b && true)) = (b && a) := by cases a <;> cases b <;> rfl

/-- The circuits of R right at every point of ps. -/
def Ec (f : List Bool -> Bool) (R : List (Prod (List NG) Nat)) (ps : List (List Bool)) : Nat := (filt (rightAll f ps) R).length

theorem ec_snoc (f : List Bool -> Bool) (R : List (Prod (List NG) Nat)) (ps : List (List Bool)) (y : List Bool) :
    Ec f R (ps ++ [y]) = (filt (fun V => !(xor (votes y V) (f y))) (filt (rightAll f ps) R)).length := by
  unfold Ec
  rw [<- filt_and]
  rw [filt_congr (rightAll f (ps ++ [y])) (fun V => !(xor (votes y V) (f y)) && rightAll f ps V)
    (fun V => by rw [rightAll_app]; exact bool_comm _ _) R]

/-- **Every round has a good point.** -/
theorem good_round (n s k h E : Nat) (R : List (Prod (List NG) Nat)) (hR : forall V, List.Mem V R -> GoodR (n + 1) s V)
    (f : List Bool -> Bool) (pts : List (List Bool)) (hpts : forall y, List.Mem y pts -> y.length = n + 1)
    (hkh : k + 1 = (h + 1) + (h + 1)) (hN : pts.length * 2 ^ k < (E + 1) ^ (h + 1))
    (hno : forall (C : List NG) (o : Nat), WFC (n + 1) 0 C -> o < n + 1 + C.length -> C.length ≤ 3 + k * s + 3 * (h + 1) * k ->
      Exists fun y => List.Mem y pts /\ rdW (runN y C) o ≠ f y) (ps : List (List Bool)) :
    Exists fun y => List.Mem y pts /\ (E + 1) * Ec f R (ps ++ [y]) ≤ E * Ec f R ps := by
  let Rt := filt (rightAll f ps) R
  cases Nat.eq_zero_or_pos Rt.length with
  | inl h0 =>
    obtain ⟨y, hy, _⟩ := hno [] 0 True.intro (Nat.succ_pos _) (Nat.zero_le _)
    refine ⟨y, hy, ?_⟩
    rw [ec_snoc]
    have h0' : (filt (rightAll f ps) R).length = 0 := h0
    have hz : (filt (fun V => !(xor (votes y V) (f y))) (filt (rightAll f ps) R)).length = 0 := by
      have hl := Found.Pnp2607.len_filt (fun V => !(xor (votes y V) (f y))) (filt (rightAll f ps) R)
      rw [h0'] at hl
      exact Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hl))
    rw [hz, Nat.mul_zero]; exact Nat.zero_le _
  | inr hpos =>
    have hRt : forall V, List.Mem V Rt -> GoodR (n + 1) s V := fun V hV => hR V (mem_filt _ R V hV).1
    obtain ⟨y, hy, hg⟩ := Found.Pnp2605.good_point n s k h (E + 1) Rt hRt hpos f pts hpts hkh hN hno
    refine ⟨y, hy, ?_⟩
    rw [ec_snoc]
    exact step_bound E Rt y f hg

/-- **The rounds with q-approximate counts: ((q-1)(E+1))^t Ec(after) <= ((q+1)E)^t |R|.** -/
theorem mag_rounds (n s k h E q : Nat) (R : List (Prod (List NG) Nat)) (hR : forall V, List.Mem V R -> GoodR (n + 1) s V)
    (f : List Bool -> Bool) (pts : List (List Bool)) (hpts : forall y, List.Mem y pts -> y.length = n + 1)
    (hkh : k + 1 = (h + 1) + (h + 1)) (hN : pts.length * 2 ^ k < (E + 1) ^ (h + 1))
    (hno : forall (C : List NG) (o : Nat), WFC (n + 1) 0 C -> o < n + 1 + C.length -> C.length ≤ 3 + k * s + 3 * (h + 1) * k ->
      Exists fun y => List.Mem y pts /\ rdW (runN y C) o ≠ f y)
    (A : List (List Bool) -> Nat) (y0 : List Bool)
    (hlo : forall ps y, List.Mem y pts -> (q - 1) * Ec f R (ps ++ [y]) ≤ q * A (ps ++ [y]))
    (hhi : forall ps y, List.Mem y pts -> q * A (ps ++ [y]) ≤ (q + 1) * Ec f R (ps ++ [y])) (t : Nat) :
    ((q - 1) * (E + 1)) ^ t * Ec f R (Found.Pnp2638.iterP (fun ps => Found.Pnp2636.amin (fun y => A (ps ++ [y])) y0 pts) t []) ≤
      ((q + 1) * E) ^ t * R.length := by
  have hne : pts ≠ [] := by
    obtain ⟨y, hy, _⟩ := hno [] 0 True.intro (Nat.succ_pos _) (Nat.zero_le _)
    intro e; rw [e] at hy; cases hy
  have hstep : forall ps, (q - 1) * (E + 1) * Ec f R (ps ++ [Found.Pnp2636.amin (fun y => A (ps ++ [y])) y0 pts]) ≤
      (q + 1) * E * Ec f R ps := fun ps => by
    obtain ⟨ys, hys, hg⟩ := good_round n s k h E R hR f pts hpts hkh hN hno ps
    exact Found.Pnp2638.round_step A (Ec f R) q (E + 1) y0 ps pts hne (hlo ps) (hhi ps) ys hys hg
  have r := Found.Pnp2638.rounds (Ec f R) (fun ps => Found.Pnp2636.amin (fun y => A (ps ++ [y])) y0 pts)
    ((q - 1) * (E + 1)) ((q + 1) * E) hstep t []
  have e0 : Ec f R [] = R.length := by
    show (filt (rightAll f []) R).length = R.length
    rw [filt_congr (rightAll f []) (fun _ => true) (fun _ => rfl) R, filt_true]
  rw [e0] at r
  exact r

end Found.Pnp2641

#print axioms Found.Pnp2641.rightAll_app
#print axioms Found.Pnp2641.filt_congr
#print axioms Found.Pnp2641.filt_true
#print axioms Found.Pnp2641.bool_comm
#print axioms Found.Pnp2641.ec_snoc
#print axioms Found.Pnp2641.good_round
#print axioms Found.Pnp2641.mag_rounds

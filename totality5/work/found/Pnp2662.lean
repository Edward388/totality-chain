/-
  T330 piece 2662. found/Pnp2662 -- H67 path (i), piece K6d-12: a small set of points that defeats every small circuit.
  If R lists every well-formed circuit of size s and f has no such circuit, then after the t0 counter-driven rounds of
  Pnp2660 at most one circuit of R is consistent with the chosen points ps; adding its first disagreeing point
  (Pnp2640.complete_good, OPS Lemmas 21-22) gives a point list Q with |Q| <= t0 + 1 on which every well-formed circuit
  of size s is wrong somewhere (good_set). The points are produced by the fixed-advice procedure of Pnp2658; no
  randomness and no choice principle is used.
    * len_iterP, len_fill, xor_self', rightAll_of, mem_filt, good_set.
  CIC dependence: none.
-/
import found.Pnp2661
namespace Found.Pnp2662
set_option autoImplicit false
open Found.Pnp9 (pow2)
open Found.Pnp679 (rdW)
open Found.Pnp2512 (NG runN WFC)
open Found.Pnp2600 (votes)
open Found.Pnp2603 (GoodR)
open Found.Pnp2607 (filt rightAll)
open Found.Pnp2641 (Ec)
open Found.Pnp2655 (pairsW)
open Found.Pnp2640 (fill)

theorem len_iterP {X : Type} (step : List X -> X) : forall (t : Nat) (ps : List X),
    (Found.Pnp2638.iterP step t ps).length = ps.length + t
  | 0, _ => rfl
  | t + 1, ps => by
    show (Found.Pnp2638.iterP step t (ps ++ [step ps])).length = ps.length + (t + 1)
    rw [len_iterP step t, Found.Pnp2655.len_snoc, Nat.add_assoc, Nat.add_comm 1 t]

theorem len_fill (f : List Bool -> Bool) (d : List Bool) (pts : List (List Bool)) :
    forall Vs : List (Prod (List NG) Nat), (fill f d pts Vs).length = Vs.length
  | [] => rfl
  | _ :: Vs => congrArg (fun q => q + 1) (len_fill f d pts Vs)

theorem xor_self' (b : Bool) : (!(xor b b)) = true := by cases b <;> rfl

theorem rightAll_of (f : List Bool -> Bool) (V : Prod (List NG) Nat) : forall ps : List (List Bool),
    (forall y, List.Mem y ps -> votes y V = f y) -> rightAll f ps V = true
  | [], _ => rfl
  | y :: ys, h => by
    show (!(xor (votes y V) (f y)) && rightAll f ys V) = true
    rw [h y (.head _), xor_self', rightAll_of f V ys (fun z hz => h z (.tail _ hz))]
    rfl

theorem mem_filt {A : Type} (p : A -> Bool) (a : A) : forall l : List A, p a = true -> List.Mem a l -> List.Mem a (filt p l)
  | _ :: l, hp, .head _ => by
    show List.Mem a (cond (p a) (a :: filt p l) (filt p l))
    rw [hp]; exact .head _
  | b :: l, hp, .tail _ h => by
    show List.Mem a (cond (p b) (b :: filt p l) (filt p l))
    cases p b
    · exact mem_filt p a l hp h
    · exact .tail _ (mem_filt p a l hp h)

/-- **A small point list on which every well-formed circuit of size s is wrong.** -/
theorem good_set (n s k h E : Nat) (R : List (Prod (List NG) Nat)) (hR : forall V, List.Mem V R -> GoodR (n + 1) s V)
    (f : List Bool -> Bool) (pts : List (List Bool)) (hpts : forall y, List.Mem y pts -> y.length = n + 1)
    (hkh : k + 1 = (h + 1) + (h + 1)) (hN : pts.length * 2 ^ k < (E + 1) ^ (h + 1))
    (hno : forall (C : List NG) (o : Nat), WFC (n + 1) 0 C -> o < n + 1 + C.length -> C.length ≤ 3 + k * s + 3 * (h + 1) * k ->
      Exists fun y => List.Mem y pts /\ rdW (runN y C) o ≠ f y)
    (l w c M kk hh t0 : Nat) (hc : 1 ≤ c) (hw : R.length ≤ pow2 w)
    (hkk : kk + 1 = hh + hh) (hNN : (pairsW pts t0).length * 2 ^ kk < pow2 c ^ hh)
    (hM : (R.length ^ l + 1) * pow2 c ≤ pow2 M)
    (hb : 2 * (pow2 c * pow2 c * 2) * E ^ l ≤ (E + 1) ^ l) (y0 d : List Bool)
    (hRl : R.length ^ l ≤ 2 ^ t0) (hl : 2 * (pow2 c * pow2 c * 2) + 1 ≤ 2 ^ l)
    (hall : forall V, GoodR (n + 1) s V -> List.Mem V R)
    (hno2 : forall V, GoodR (n + 1) s V -> Exists fun y => List.Mem y pts /\ votes y V ≠ f y) :
    Exists fun Q : List (List Bool) => Q.length ≤ t0 + 1 /\
      forall V, GoodR (n + 1) s V -> Exists fun y => List.Mem y Q /\ votes y V ≠ f y := by
  obtain ⟨g, hg⟩ := Found.Pnp2660.approx_one n s k h E R hR f pts hpts hkh hN hno l w c M kk hh t0 hc hw hkk hNN hM hb y0 hRl hl
  generalize hps : Found.Pnp2638.iterP _ t0 [] = ps at hg
  have hlen : ps.length = t0 := by
    rw [<- hps, len_iterP]
    exact Nat.zero_add t0
  refine ⟨ps ++ fill f d pts (filt (rightAll f ps) R), ?_, ?_⟩
  · rw [Found.Pnp2557.len_app, len_fill, hlen]
    exact Nat.add_le_add_left hg t0
  · exact Found.Pnp2640.complete_good n s f d pts ps (filt (rightAll f ps) R)
      (fun V hV hc' => mem_filt _ V R (rightAll_of f V ps hc') (hall V hV)) hno2

end Found.Pnp2662

#print axioms Found.Pnp2662.len_iterP
#print axioms Found.Pnp2662.len_fill
#print axioms Found.Pnp2662.xor_self'
#print axioms Found.Pnp2662.rightAll_of
#print axioms Found.Pnp2662.mem_filt
#print axioms Found.Pnp2662.good_set

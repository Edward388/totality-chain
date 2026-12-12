/-
  T330 piece 683. found/Pnp683 -- r rounds of Valiant's depth reduction (route (a)-2, step (v-b)).

  Starting from edges E whose labels of length l + r increase along every edge, r rounds give a
  choice keep of edges to keep and a relabelling f such that every kept edge increases from f of its
  tail to f of its head, with labels of length l (iter_rounds); the number of edges dropped is the
  sum of the round counts cs, and the round that shortened the labels from L + 1 to L dropped at most
  a 1/(L + 1) share of the edges (Bnd). With Pnp676.chain_len every path of kept edges then has at
  most 2^l nodes.
    * Bnd, sumL, drops; ex3, drops_rnd, drops_true, bnd_mono, mem_rnd, rnd_le, iter_rounds.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp681
import lib.Semi

namespace Found.Pnp683

open Found.Pnp675 (ltL del)
open Found.Pnp678 (cntE)
open Found.Pnp680 (Inc)
open Found.Pnp681 (isM rnd round)

/-- The round counts: the round from labels of length l + 1 + |cs| drops at most 1/(l + 1 + |cs|) of N. -/
def Bnd (N l : Nat) : List Nat -> Prop
  | [] => True
  | c :: cs => (l + 1 + cs.length) * c <= N /\ Bnd N l cs

def sumL : List Nat -> Nat
  | [] => 0
  | c :: cs => c + sumL cs

/-- The number of edges not kept. -/
def drops (keep : List Bool × List Bool -> Bool) : List (List Bool × List Bool) -> Nat
  | [] => 0
  | e :: E => (match keep e with
    | true => 0
    | false => 1) + drops keep E

theorem ex3 (a c d : Nat) : a + (c + d) = 0 + c + (a + d) := by lib_nat

/-- Edges dropped over E = class m in E + dropped later among the rest. -/
theorem drops_rnd (m : Nat) (keep1 : List Bool × List Bool -> Bool) : forall E : List (List Bool × List Bool),
    drops (fun e => match isM m e with
      | true => false
      | false => keep1 (del m e.1, del m e.2)) E = cntE m E + drops keep1 (rnd m E)
  | [] => rfl
  | e :: E => by
    have ih := drops_rnd m keep1 E
    show (match (match isM m e with
      | true => false
      | false => keep1 (del m e.1, del m e.2)) with
      | true => 0
      | false => 1) + drops (fun e => match isM m e with
        | true => false
        | false => keep1 (del m e.1, del m e.2)) E =
      Found.Pnp678.isC m e + cntE m E + drops keep1 (match isM m e with
        | true => rnd m E
        | false => (del m e.1, del m e.2) :: rnd m E)
    rw [Found.Pnp681.isC_of, ih]
    cases isM m e with
    | true =>
      show 1 + (cntE m E + drops keep1 (rnd m E)) = 1 + cntE m E + drops keep1 (rnd m E)
      rw [Nat.add_assoc]
    | false =>
      show (match keep1 (del m e.1, del m e.2) with
          | true => 0
          | false => 1) + (cntE m E + drops keep1 (rnd m E)) =
        0 + cntE m E + ((match keep1 (del m e.1, del m e.2) with
          | true => 0
          | false => 1) + drops keep1 (rnd m E))
      exact ex3 _ _ _

theorem drops_true : forall E : List (List Bool × List Bool), drops (fun _ => true) E = sumL []
  | [] => rfl
  | _ :: E => by
    show 0 + drops (fun _ => true) E = 0
    rw [drops_true E]
    rfl

theorem bnd_mono (N N' l : Nat) (h : N' <= N) : forall cs, Bnd N' l cs -> Bnd N l cs
  | [], _ => True.intro
  | _ :: cs, hb => And.intro (Nat.le_trans hb.1 h) (bnd_mono N N' l h cs hb.2)

theorem mem_rnd (m : Nat) (e : List Bool × List Bool) (hm : isM m e = false) :
    forall E : List (List Bool × List Bool), e ∈ E -> (del m e.1, del m e.2) ∈ rnd m E
  | [], h => nomatch h
  | e0 :: E, h => by
    show (del m e.1, del m e.2) ∈ (match isM m e0 with
      | true => rnd m E
      | false => (del m e0.1, del m e0.2) :: rnd m E)
    cases h with
    | head => rw [hm]; exact List.Mem.head _
    | tail _ h' =>
      cases isM m e0 with
      | true => exact mem_rnd m e hm E h'
      | false => exact List.Mem.tail _ (mem_rnd m e hm E h')

theorem rnd_le (m : Nat) : forall E : List (List Bool × List Bool), (rnd m E).length <= E.length := fun E =>
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (Found.Pnp681.rnd_len m E))

/-- r rounds: a set of kept edges increasing under a relabelling to length l, few edges dropped. -/
theorem iter_rounds (l : Nat) : forall (r : Nat) (E : List (List Bool × List Bool)), Inc (l + r) E ->
    Exists fun keep : List Bool × List Bool -> Bool => Exists fun f : List Bool -> List Bool =>
    Exists fun cs : List Nat =>
      cs.length = r /\ Bnd E.length l cs /\ drops keep E = sumL cs /\
      forall e, e ∈ E -> keep e = true -> (f e.1).length = l /\ (f e.2).length = l /\ ltL (f e.1) (f e.2)
  | 0, E, h => ⟨fun _ => true, fun u => u, [], rfl, True.intro, drops_true E, fun e he _ => h e he⟩
  | r + 1, E, h => by
    obtain ⟨m, hc, hlen, hinc⟩ := round (l + r) E h
    obtain ⟨keep1, f1, cs, hcs, hb, hd, hk⟩ := iter_rounds l r (rnd m E) hinc
    refine ⟨fun e => match isM m e with
      | true => false
      | false => keep1 (del m e.1, del m e.2), fun u => f1 (del m u), cntE m E :: cs,
      congrArg Nat.succ hcs, ⟨?_, bnd_mono E.length (rnd m E).length l (rnd_le m E) cs hb⟩, ?_, ?_⟩
    · rw [hcs, Nat.add_assoc, Nat.add_comm 1 r, <- Nat.add_assoc]; exact hc
    · exact (drops_rnd m keep1 E).trans (congrArg (fun z => cntE m E + z) hd)
    · intro e he hke0
      have hke' : (match isM m e with
        | true => false
        | false => keep1 (del m e.1, del m e.2)) = true := hke0
      revert hke'
      cases hm : isM m e with
      | true => exact fun q => Bool.noConfusion q
      | false =>
        intro hke
        have hmem : (del m e.1, del m e.2) ∈ rnd m E := mem_rnd m e hm E he
        exact hk _ hmem hke

end Found.Pnp683

#print axioms Found.Pnp683.ex3
#print axioms Found.Pnp683.drops_rnd
#print axioms Found.Pnp683.drops_true
#print axioms Found.Pnp683.bnd_mono
#print axioms Found.Pnp683.mem_rnd
#print axioms Found.Pnp683.rnd_le
#print axioms Found.Pnp683.iter_rounds

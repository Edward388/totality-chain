/-
  T330 piece 3596. found/Pnp3596 -- H67 route (i), step 8f-7b (path P6): Lautemann's two directions.
  For a predicate G on strings of length l and shifts ss, anyS G ss g says that some shift g xor s lies in G.
  If G is large, namely 2^l |not G|^r < (2^l)^r, then some r shifts make anyS true at every string (lau_big, from
  cover0 of Pnp3595). If G is small, namely r |G| < 2^l, then for any r shifts of length l some string has anyS false
  (lau_small, by the union bound and count_shift). So "there are r shifts with anyS true everywhere" separates large G
  from small G; it is an exists-forall statement over strings of polynomial length, which NPinP collapses.
    * anyS, unc_anyS, count_anyS (union bound with Owf2.bv_or), exists_false, lau_big, lau_small.
  CIC dependence: none.
-/
import found.Pnp3595
import found.Owf2
namespace Found.Pnp3596
set_option autoImplicit false
open Found.Owf1 (count)
open Found.Owf19 (xorL)
open Found.Pnp8 (allBits)
open Found.Owf2 (bv)
open Found.Pnp3595 (unc count_shift)

/-- some shift of g by an element of ss lies in G. -/
def anyS (G : List Bool -> Bool) : List (List Bool) -> List Bool -> Bool
  | [], _ => false
  | s :: ss, g => anyS G ss g || G (xorL g s)

theorem unc_anyS (G : List Bool -> Bool) : forall (ss : List (List Bool)) (g : List Bool),
    unc (fun x => !(G x)) ss g = !(anyS G ss g)
  | [], _ => rfl
  | s :: ss, g => by
    show (unc (fun x => !(G x)) ss g && !(G (xorL g s))) = !(anyS G ss g || G (xorL g s))
    rw [unc_anyS G ss g]
    cases anyS G ss g <;> cases G (xorL g s) <;> rfl

/-- **the union bound: at most |ss| |G| strings have a shift in G.** -/
theorem count_anyS (l : Nat) (G : List Bool -> Bool) : forall ss : List (List Bool), (forall s, List.Mem s ss -> s.length = l) ->
    count (anyS G ss) (allBits l) <= ss.length * count G (allBits l)
  | [], _ => Nat.le_of_eq ((Found.Pnp3595.sum_unc.cnt0 (allBits l)).trans (Nat.zero_mul _).symm)
  | s :: ss, h => by
    have ih := count_anyS l G ss (fun s' hs => h s' (List.Mem.tail _ hs))
    have hs : count (fun g => G (xorL g s)) (allBits l) = count G (allBits l) :=
      count_shift l s G (h s (List.Mem.head _))
    refine Nat.le_trans (Found.Owf2.count_le_add _ (anyS G ss) (fun g => G (xorL g s)) (fun u => Found.Owf2.bv_or _ _) (allBits l)) ?_
    rw [hs]
    show _ <= (ss.length + 1) * count G (allBits l)
    rw [Nat.succ_mul]
    exact Nat.add_le_add_right ih _

/-- **a count below the length leaves a string where the test is false.** -/
theorem exists_false (f : List Bool -> Bool) : forall A : List (List Bool), count f A < A.length ->
    Exists fun x => List.Mem x A /\ f x = false
  | [], h => absurd h (Nat.not_lt_zero _)
  | x :: A, h => by
    cases hx : f x with
    | false => exact ⟨x, List.Mem.head _, hx⟩
    | true =>
      have h' : count f A + 1 < A.length + 1 := by
        have e : count f (x :: A) = count f A + 1 := by
          show count f A + (match f x with | true => 1 | false => 0) = count f A + 1
          rw [hx]
        rw [← e]; exact h
      match exists_false f A (Nat.lt_of_succ_lt_succ h') with
      | ⟨y, hy, hf⟩ => exact ⟨y, List.Mem.tail _ hy, hf⟩

/-- **large G: r shifts put every string into G after some shift.** -/
theorem lau_big (l r : Nat) (G : List Bool -> Bool)
    (h : 2 ^ l * (count (fun x => !(G x)) (allBits l)) ^ r < (2 ^ l) ^ r) :
    Exists fun ss : List (List Bool) => ss.length = r /\ (forall s, List.Mem s ss -> s.length = l) /\
      forall g, List.Mem g (allBits l) -> anyS G ss g = true :=
  match Found.Pnp3595.cover0 l r (fun x => !(G x)) h with
  | ⟨ss, hlen, hss, h0⟩ => ⟨ss, hlen, hss, fun g hg => by
      have hz : count (fun x => !(anyS G ss x)) (allBits l) = 0 :=
        (Found.Owf3.count_ext _ _ (fun x => (unc_anyS G ss x).symm) _).trans h0
      cases ha : anyS G ss g with
      | true => rfl
      | false =>
        exact absurd (Nat.le_trans (pos_count _ (allBits l) g hg (by rw [ha]; rfl)) (Nat.le_of_eq hz)) (Nat.lt_irrefl 0)⟩
where pos_count (f : List Bool -> Bool) : forall (A : List (List Bool)) (x : List Bool), List.Mem x A -> f x = true ->
    0 < count f A
  | _ :: A, _, List.Mem.head _, hx => by
    show 0 < count f A + (match f _ with | true => 1 | false => 0)
    rw [hx]; exact Nat.succ_pos _
  | y :: A, x, List.Mem.tail _ hm, hx => by
    show 0 < count f A + (match f y with | true => 1 | false => 0)
    exact Nat.lt_of_lt_of_le (pos_count f A x hm hx) (Nat.le_add_right _ _)

/-- **small G: for any r shifts some string has no shift into G.** -/
theorem lau_small (l : Nat) (G : List Bool -> Bool) (ss : List (List Bool))
    (hss : forall s, List.Mem s ss -> s.length = l) (h : ss.length * count G (allBits l) < 2 ^ l) :
    Exists fun g => List.Mem g (allBits l) /\ anyS G ss g = false :=
  exists_false _ (allBits l)
    (Nat.lt_of_le_of_lt (count_anyS l G ss hss) (by rw [Found.Pnp2269.len_allB]; exact h))

end Found.Pnp3596

#print axioms Found.Pnp3596.unc_anyS
#print axioms Found.Pnp3596.count_anyS
#print axioms Found.Pnp3596.exists_false
#print axioms Found.Pnp3596.lau_big
#print axioms Found.Pnp3596.lau_small

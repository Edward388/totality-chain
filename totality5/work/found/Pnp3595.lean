/-
  T330 piece 3595. found/Pnp3595 -- H67 route (i), step 8f-7a (path P6): covering by shifts (Lautemann).
  For a predicate b on the strings of length l, unc b ss g says that every shift g xor s (s in ss) satisfies b. Choosing
  the shifts one at a time, each new shift can be taken so that it cuts the uncovered strings by the factor |b|/2^l
  (an average over all shifts, since shifting by s permutes the strings of length l: count_shift). So there are r shifts
  with |uncovered| (2^l)^r <= 2^l |b|^r (cover), and if 2^l |b|^r < (2^l)^r every string has a shift leaving b (cover0).
  This is the combinatorial core of Lautemann's theorem, used to write an approximate count as a Sigma_3 predicate.
    * sumC, sumC_add, sumC_zero, sumC_ind, sum_swap, avg, count_shift, count_le_len, rdist, unc, sum_unc, ar1, cover, cover0.
  CIC dependence: none.
-/
import found.Owf1
import found.Owf3
import found.Owf20
import found.Owf10
import found.Pnp2581
import found.Pnp2269
import found.Pnp2668
import lib.Semi
namespace Found.Pnp3595
set_option autoImplicit false
open Found.Owf1 (count count_app count_mapC)
open Found.Owf19 (xorL)
open Found.Pnp8 (allBits mapC)

theorem add_cg (a b c d : Nat) (h1 : a = b) (h2 : c = d) : a + c = b + d := by rw [h1, h2]

/-- the sum of F over a list. -/
def sumC (F : List Bool -> Nat) : List (List Bool) -> Nat
  | [] => 0
  | x :: xs => sumC F xs + F x

theorem sumC_add (F G : List Bool -> Nat) : forall C, sumC (fun s => F s + G s) C = sumC F C + sumC G C
  | [] => rfl
  | x :: xs => by
    show sumC (fun s => F s + G s) xs + (F x + G x) = (sumC F xs + F x) + (sumC G xs + G x)
    rw [sumC_add F G xs]
    exact ad4 _ _ _ _
where ad4 (a b c d : Nat) : a + b + (c + d) = a + c + (b + d) := by lib_nat

theorem sumC_zero : forall C, sumC (fun _ => 0) C = 0
  | [] => rfl
  | _ :: xs => by show sumC (fun _ => 0) xs + 0 = 0; rw [sumC_zero xs]

theorem sumC_ind (P : List Bool -> Bool) : forall C, sumC (fun s => match P s with | true => 1 | false => 0) C = count P C
  | [] => rfl
  | x :: xs => by
    show sumC (fun s => match P s with | true => 1 | false => 0) xs + (match P x with | true => 1 | false => 0) =
      count P xs + (match P x with | true => 1 | false => 0)
    rw [sumC_ind P xs]

/-- **the two orders of summing a count agree.** -/
theorem sum_swap (P : List Bool -> List Bool -> Bool) (C : List (List Bool)) :
    forall A, sumC (fun s => count (fun g => P g s) A) C = sumC (fun g => count (fun s => P g s) C) A
  | [] => sumC_zero C
  | g :: A => by
    show sumC (fun s => count (fun g' => P g' s) A + (match P g s with | true => 1 | false => 0)) C =
      sumC (fun g => count (fun s => P g s) C) A + count (fun s => P g s) C
    rw [sumC_add, sum_swap P C A, sumC_ind]

/-- **some element is at most the average.** -/
theorem avg (F : List Bool -> Nat) : forall (a : List Bool) (C : List (List Bool)),
    Exists fun s => List.Mem s (a :: C) /\ F s * (a :: C).length <= sumC F (a :: C)
  | a, [] => ⟨a, List.Mem.head _, by show F a * 1 <= 0 + F a; rw [Nat.mul_one, Nat.zero_add]; exact Nat.le_refl _⟩
  | a, b :: C => match avg F b C with
    | ⟨s, hm, hle⟩ => by
      show Exists fun s' => List.Mem s' (a :: b :: C) /\ F s' * ((b :: C).length + 1) <= sumC F (b :: C) + F a
      cases Nat.lt_or_ge (F a) (F s) with
      | inl h =>
        refine ⟨a, List.Mem.head _, ?_⟩
        rw [Nat.mul_succ]
        exact Nat.add_le_add_right (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt h)) hle) _
      | inr h =>
        refine ⟨s, List.Mem.tail _ hm, ?_⟩
        rw [Nat.mul_succ]
        exact Nat.add_le_add hle h

/-- **shifting by a string of length l permutes the strings of length l.** -/
theorem count_shift : forall (l : Nat) (s : List Bool) (b : List Bool -> Bool), s.length = l ->
    count (fun g => b (xorL g s)) (allBits l) = count b (allBits l)
  | 0, [], _, _ => rfl
  | 0, _ :: _, _, h => Nat.noConfusion h
  | _ + 1, [], _, h => Nat.noConfusion h
  | l + 1, c :: s, b, h => by
    have hs : s.length = l := Nat.succ.inj h
    show count (fun g => b (xorL g (c :: s))) (mapC false (allBits l) ++ mapC true (allBits l)) =
      count b (mapC false (allBits l) ++ mapC true (allBits l))
    rw [count_app, count_app, count_mapC, count_mapC, count_mapC, count_mapC]
    cases c with
    | false =>
      exact add_cg _ _ _ _ (count_shift l s (fun y => b (false :: y)) hs)
        (count_shift l s (fun y => b (true :: y)) hs)
    | true =>
      exact (add_cg _ _ _ _ (count_shift l s (fun y => b (true :: y)) hs)
        (count_shift l s (fun y => b (false :: y)) hs)).trans (Nat.add_comm _ _)

theorem count_le_len (g : List Bool -> Bool) : forall A : List (List Bool), count g A <= A.length
  | [] => Nat.le_refl _
  | x :: xs => by
    show count g xs + (match g x with | true => 1 | false => 0) <= xs.length + 1
    cases g x with
    | true => exact Nat.succ_le_succ (count_le_len g xs)
    | false => exact Nat.le_trans (count_le_len g xs) (Nat.le_succ _)

theorem rdist (a b c : Nat) : (a + b) * c = a * c + b * c := by lib_nat

/-- every shift in ss leaves g inside b. -/
def unc (b : List Bool -> Bool) : List (List Bool) -> List Bool -> Bool
  | [], _ => true
  | s :: ss, g => unc b ss g && b (xorL g s)

/-- **summing over the shifts counts the uncovered strings times |b|.** -/
theorem sum_unc (l : Nat) (b : List Bool -> Bool) (u : List Bool -> Bool) :
    forall A : List (List Bool), (forall g, List.Mem g A -> g.length = l) ->
      sumC (fun g => count (fun s => u g && b (xorL g s)) (allBits l)) A = count u A * count b (allBits l)
  | [], _ => (Nat.zero_mul _).symm
  | g :: A, hA => by
    have ih := sum_unc l b u A (fun g' h => hA g' (List.Mem.tail _ h))
    have hc : count (fun s => b (xorL g s)) (allBits l) = count b (allBits l) :=
      (Found.Owf3.count_ext _ _ (fun s => congrArg b (Found.Owf20.xorL_comm g s)) _).trans
        (count_shift l g b (hA g (List.Mem.head _)))
    show sumC (fun g => count (fun s => u g && b (xorL g s)) (allBits l)) A + count (fun s => u g && b (xorL g s)) (allBits l) =
      (count u A + (match u g with | true => 1 | false => 0)) * count b (allBits l)
    rw [ih, rdist]
    cases hu : u g with
    | true =>
      have e : count (fun s => true && b (xorL g s)) (allBits l) = count (fun s => b (xorL g s)) (allBits l) :=
        Found.Owf3.count_ext _ _ (fun _ => rfl) _
      rw [e, hc]
      exact congrArg _ (Nat.one_mul _).symm
    | false =>
      have e : count (fun s => false && b (xorL g s)) (allBits l) = count (fun _ => false) (allBits l) :=
        Found.Owf3.count_ext _ _ (fun _ => rfl) _
      rw [e, cnt0]
      exact congrArg _ (Nat.zero_mul _).symm
where cnt0 : forall A : List (List Bool), count (fun _ => false) A = 0
  | [] => rfl
  | _ :: A => by show count (fun _ => false) A + 0 = 0; rw [cnt0 A]

theorem ar1 (F W P : Nat) : F * (P * W) = (F * W) * P := by lib_nat

/-- **r shifts cut the uncovered strings to 2^l (|b|/2^l)^r.** -/
theorem cover (l : Nat) (b : List Bool -> Bool) : forall r : Nat,
    Exists fun ss : List (List Bool) => ss.length = r /\ (forall s, List.Mem s ss -> s.length = l) /\
      count (unc b ss) (allBits l) * (2 ^ l) ^ r <= 2 ^ l * (count b (allBits l)) ^ r
  | 0 => ⟨[], rfl, (fun s h => by cases h), by
      show count (unc b []) (allBits l) * 1 <= 2 ^ l * 1
      rw [Nat.mul_one, Nat.mul_one, ← Found.Pnp2269.len_allB l]
      exact count_le_len _ _⟩
  | r + 1 => match cover l b r with
    | ⟨ss, hlen, hss, hle⟩ => by
      obtain ⟨a0, C0, hA⟩ := hd l
      have hmem : forall g, List.Mem g (allBits l) -> g.length = l := fun g h =>
        Found.Pnp8.allBits_len l g (Found.Pnp193.inL_of_mem g _ h)
      match avg (fun s => count (fun g => unc b ss g && b (xorL g s)) (allBits l)) a0 C0 with
      | ⟨s, hm, hav⟩ =>
        rw [← hA, Found.Pnp2269.len_allB] at hav
        rw [← hA] at hm
        have hsum := (sum_swap (fun g s => unc b ss g && b (xorL g s)) (allBits l) (allBits l)).trans
          (sum_unc l b (unc b ss) (allBits l) hmem)
        refine ⟨s :: ss, congrArg Nat.succ hlen, fun s' h => ?_, ?_⟩
        · cases h with
          | head => exact hmem s hm
          | tail _ h => exact hss s' h
        · show count (fun g => unc b ss g && b (xorL g s)) (allBits l) * ((2 ^ l) ^ r * 2 ^ l) <=
            2 ^ l * ((count b (allBits l)) ^ r * count b (allBits l))
          rw [ar1]
          refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans hav (Nat.le_of_eq hsum))) ?_
          rw [Found.Pnp2581.idM, ← Found.Owf10.mul_assoc']
          exact Nat.mul_le_mul_right _ hle
where hd : forall l : Nat, Exists fun a : List Bool => Exists fun C : List (List Bool) => allBits l = a :: C
  | 0 => ⟨[], [], rfl⟩
  | l + 1 => match hd l with
    | ⟨a, C, e⟩ => ⟨false :: a, mapC false C ++ mapC true (a :: C), by
        show mapC false (allBits l) ++ mapC true (allBits l) = _
        rw [e]
        rfl⟩

/-- **if 2^l |b|^r < (2^l)^r, r shifts leave b from every string of length l.** -/
theorem cover0 (l r : Nat) (b : List Bool -> Bool) (h : 2 ^ l * (count b (allBits l)) ^ r < (2 ^ l) ^ r) :
    Exists fun ss : List (List Bool) => ss.length = r /\ (forall s, List.Mem s ss -> s.length = l) /\
      count (unc b ss) (allBits l) = 0 :=
  match cover l b r with
  | ⟨ss, hlen, hss, hle⟩ => ⟨ss, hlen, hss, by
      cases hc : count (unc b ss) (allBits l) with
      | zero => rfl
      | succ k =>
        rw [hc, Nat.succ_mul] at hle
        exact absurd (Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.le_add_left _ _) hle)) (Nat.lt_irrefl _)⟩

end Found.Pnp3595

#print axioms Found.Pnp3595.add_cg
#print axioms Found.Pnp3595.sumC_add
#print axioms Found.Pnp3595.sumC_zero
#print axioms Found.Pnp3595.sumC_ind
#print axioms Found.Pnp3595.sum_swap
#print axioms Found.Pnp3595.avg
#print axioms Found.Pnp3595.count_shift
#print axioms Found.Pnp3595.count_le_len
#print axioms Found.Pnp3595.rdist
#print axioms Found.Pnp3595.sum_unc
#print axioms Found.Pnp3595.ar1
#print axioms Found.Pnp3595.cover
#print axioms Found.Pnp3595.cover0

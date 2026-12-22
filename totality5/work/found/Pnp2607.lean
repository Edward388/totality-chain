/-
  T330 piece 2607. found/Pnp2607 -- H67 path (i), piece K4a: OPS Lemma 17, the shrinking of the remaining circuits.
  OPS 2018 Lemma 17 (hm.pdf, original checked) picks, t times, a good point y (Lemma 23) and keeps only the circuits
  that are right at y; each step removes more than a 1/(E+1) fraction. Here, if f has no circuit of size at most
  3 + k s + 3 (h+1) k on pts, then for every t some list ys of at most t points of pts leaves at most a (E/(E+1))^t
  fraction of R right on all of ys (shrink); when E^t |R| < (E+1)^t every circuit of R is wrong at some point of ys
  (all_wrong). The choice of points is the constructive existential of Pnp2605.good_point.
    * filt, len_filt, mem_filt, filt_and, rightAll, step_bound, shrink, all_wrong.
  CIC dependence: none.
-/
import found.Pnp2605
namespace Found.Pnp2607
set_option autoImplicit false
open Found.Pnp679 (rdW)
open Found.Pnp2512 (NG runN WFC)
open Found.Pnp2591 (wcnt)
open Found.Pnp2600 (votes)
open Found.Pnp2603 (GoodR)
open Found.Pnp2605 (good_point)

def filt {A : Type} (p : A -> Bool) : List A -> List A
  | [] => []
  | a :: l => cond (p a) (a :: filt p l) (filt p l)

theorem len_filt {A : Type} (p : A -> Bool) : forall l : List A, (filt p l).length + wcnt (fun a => !(p a)) l = l.length
  | [] => rfl
  | a :: l => by
    have ih := len_filt p l
    show (cond (p a) (a :: filt p l) (filt p l)).length + (cond (!(p a)) 1 0 + wcnt _ l) = l.length + 1
    cases p a with
    | true => show (filt p l).length + 1 + (0 + wcnt _ l) = l.length + 1; rw [<- ih]; lib_nat
    | false => show (filt p l).length + (1 + wcnt _ l) = l.length + 1; rw [<- ih]; lib_nat

theorem mem_filt {A : Type} (p : A -> Bool) : forall (l : List A) (a : A), List.Mem a (filt p l) -> List.Mem a l /\ p a = true
  | [], _, h => nomatch h
  | b :: l, a, h => by
    cases hb : p b with
    | true =>
      have h' : List.Mem a (b :: filt p l) := by rw [show filt p (b :: l) = b :: filt p l by show cond (p b) _ _ = _; rw [hb]; rfl] at h; exact h
      cases h' with
      | head => exact ⟨List.Mem.head _, hb⟩
      | tail _ h2 => obtain ⟨m, e⟩ := mem_filt p l a h2; exact ⟨List.Mem.tail _ m, e⟩
    | false =>
      have h' : List.Mem a (filt p l) := by rw [show filt p (b :: l) = filt p l by show cond (p b) _ _ = _; rw [hb]; rfl] at h; exact h
      obtain ⟨m, e⟩ := mem_filt p l a h'; exact ⟨List.Mem.tail _ m, e⟩

theorem filt_mem {A : Type} (p : A -> Bool) : forall (l : List A) (a : A), List.Mem a l -> p a = true -> List.Mem a (filt p l)
  | [], _, h, _ => nomatch h
  | b :: l, a, h, ha => by
    show List.Mem a (cond (p b) (b :: filt p l) (filt p l))
    cases h with
    | head => rw [ha]; exact List.Mem.head _
    | tail _ h2 =>
      cases p b with
      | true => exact List.Mem.tail _ (filt_mem p l a h2 ha)
      | false => exact filt_mem p l a h2 ha

theorem filt_and {A : Type} (p q : A -> Bool) : forall l : List A, filt (fun a => q a && p a) l = filt q (filt p l)
  | [] => rfl
  | a :: l => by
    show cond (q a && p a) (a :: filt _ l) (filt _ l) = filt q (cond (p a) (a :: filt p l) (filt p l))
    rw [filt_and p q l]
    cases p a with
    | true =>
      show cond (q a && true) _ _ = cond (q a) (a :: filt q (filt p l)) (filt q (filt p l))
      cases q a <;> rfl
    | false =>
      show cond (q a && false) _ _ = filt q (filt p l)
      cases q a <;> rfl

/-- A circuit is right on all points of ys. -/
def rightAll (f : List Bool -> Bool) (ys : List (List Bool)) (V : Prod (List NG) Nat) : Bool :=
  match ys with
  | [] => true
  | y :: ys' => !(xor (votes y V) (f y)) && rightAll f ys' V

/-- **One step: keeping the circuits right at a good point leaves at most E/(E+1) of them.** -/
theorem step_bound (E : Nat) (R : List (Prod (List NG) Nat)) (y : List Bool) (f : List Bool -> Bool)
    (hg : R.length < (E + 1) * wcnt (fun V => xor (votes y V) (f y)) R) :
    (E + 1) * (filt (fun V => !(xor (votes y V) (f y))) R).length ≤ E * R.length := by
  have l := len_filt (fun V => !(xor (votes y V) (f y))) R
  have l' : (filt (fun V => !(xor (votes y V) (f y))) R).length + wcnt (fun V => xor (votes y V) (f y)) R = R.length := by
    have e := Found.Pnp2594.wcnt_congr (fun a => !(!(xor (votes y a) (f y)))) (fun V => xor (votes y V) (f y))
      (fun a => by cases xor (votes y a) (f y) <;> rfl) R
    rw [e] at l; exact l
  generalize (filt (fun V => !(xor (votes y V) (f y))) R).length = F at l' ⊢
  generalize wcnt (fun V => xor (votes y V) (f y)) R = W at l' hg
  rw [<- l'] at hg ⊢
  apply Found.Owf117.cancel_r _ _ (F + W)
  have e2 : E * (F + W) + (F + W) = (E + 1) * F + (E + 1) * W := by lib_nat
  rw [e2]
  exact Nat.add_le_add_left (Nat.le_of_lt hg) _

theorem rightAll_cons (f : List Bool -> Bool) (y : List Bool) (ys : List (List Bool)) (R : List (Prod (List NG) Nat)) :
    filt (rightAll f (y :: ys)) R = filt (fun V => !(xor (votes y V) (f y))) (filt (rightAll f ys) R) :=
  filt_and (rightAll f ys) (fun V => !(xor (votes y V) (f y))) R

theorem pow_succ' (a t : Nat) : a ^ (t + 1) = a * a ^ t := by rw [Nat.pow_succ, Nat.mul_comm]

/-- **OPS Lemma 17, shrinking: after t good points at most an (E/(E+1))^t fraction of R remains.** -/
theorem shrink (n s k h E : Nat) (R : List (Prod (List NG) Nat)) (hR : forall V, List.Mem V R -> GoodR (n + 1) s V)
    (f : List Bool -> Bool) (pts : List (List Bool)) (hpts : forall y, List.Mem y pts -> y.length = n + 1)
    (hkh : k + 1 = (h + 1) + (h + 1)) (hN : pts.length * 2 ^ k < (E + 1) ^ (h + 1))
    (hno : forall (C : List NG) (o : Nat), WFC (n + 1) 0 C -> o < n + 1 + C.length -> C.length ≤ 3 + k * s + 3 * (h + 1) * k ->
      Exists fun y => List.Mem y pts /\ rdW (runN y C) o ≠ f y) :
    forall t, Exists fun ys : List (List Bool) => ys.length ≤ t /\ (forall y, List.Mem y ys -> List.Mem y pts) /\
      (E + 1) ^ t * (filt (rightAll f ys) R).length ≤ E ^ t * R.length
  | 0 => by
    refine ⟨[], Nat.le_refl 0, fun y h => ?_, ?_⟩
    · cases h
    · show 1 * (filt (fun _ => true) R).length ≤ 1 * R.length
      have e : forall l : List (Prod (List NG) Nat), filt (fun _ => true) l = l := fun l => by
        induction l with
        | nil => rfl
        | cons a l ih => show a :: filt _ l = a :: l; rw [ih]
      rw [e]; exact Nat.le_refl _
  | t + 1 => by
    obtain ⟨ys, hl, hm, hb⟩ := shrink n s k h E R hR f pts hpts hkh hN hno t
    let Rt := filt (rightAll f ys) R
    cases Nat.eq_zero_or_pos Rt.length with
    | inl h0 =>
      refine ⟨ys, Nat.le_succ_of_le hl, hm, ?_⟩
      have sub : (filt (rightAll f ys) R).length = 0 := h0
      rw [sub, Nat.mul_zero]; exact Nat.zero_le _
    | inr hpos =>
      have hRt : forall V, List.Mem V Rt -> GoodR (n + 1) s V := fun V hV => hR V (mem_filt _ R V hV).1
      obtain ⟨y, hy, hg⟩ := good_point n s k h (E + 1) Rt hRt hpos f pts hpts hkh hN hno
      refine ⟨y :: ys, Nat.succ_le_succ hl, fun y' h' => ?_, ?_⟩
      · cases h' with
        | head => exact hy
        | tail _ h2 => exact hm y' h2
      · rw [rightAll_cons]
        have st := step_bound E Rt y f hg
        rw [pow_succ', pow_succ']
        calc (E + 1) * (E + 1) ^ t * (filt _ Rt).length = (E + 1) ^ t * ((E + 1) * (filt (fun V => !(xor (votes y V) (f y))) Rt).length) := by lib_nat
          _ ≤ (E + 1) ^ t * (E * Rt.length) := Nat.mul_le_mul_left _ st
          _ = E * ((E + 1) ^ t * Rt.length) := by lib_nat
          _ ≤ E * (E ^ t * R.length) := Nat.mul_le_mul_left _ hb
          _ = E * E ^ t * R.length := by lib_nat

/-- **When E^t |R| < (E+1)^t, every circuit of R is wrong at one of at most t points of pts.** -/
theorem all_wrong (n s k h E t : Nat) (R : List (Prod (List NG) Nat)) (hR : forall V, List.Mem V R -> GoodR (n + 1) s V)
    (f : List Bool -> Bool) (pts : List (List Bool)) (hpts : forall y, List.Mem y pts -> y.length = n + 1)
    (hkh : k + 1 = (h + 1) + (h + 1)) (hN : pts.length * 2 ^ k < (E + 1) ^ (h + 1))
    (hno : forall (C : List NG) (o : Nat), WFC (n + 1) 0 C -> o < n + 1 + C.length -> C.length ≤ 3 + k * s + 3 * (h + 1) * k ->
      Exists fun y => List.Mem y pts /\ rdW (runN y C) o ≠ f y)
    (ht : E ^ t * R.length < (E + 1) ^ t) :
    Exists fun ys : List (List Bool) => ys.length ≤ t /\ (forall y, List.Mem y ys -> List.Mem y pts) /\
      forall V, List.Mem V R -> rightAll f ys V = false := by
  obtain ⟨ys, hl, hm, hb⟩ := shrink n s k h E R hR f pts hpts hkh hN hno t
  refine ⟨ys, hl, hm, fun V hV => ?_⟩
  cases hr : rightAll f ys V with
  | false => rfl
  | true =>
    apply False.elim
    have hin := filt_mem (rightAll f ys) R V hV hr
    have hpos : 1 ≤ (filt (rightAll f ys) R).length := by
      cases e : filt (rightAll f ys) R with
      | nil => rw [e] at hin; exact nomatch hin
      | cons _ l => exact Nat.succ_le_succ (Nat.zero_le _)
    have c := Nat.le_trans (Nat.mul_le_mul_left ((E + 1) ^ t) hpos) hb
    rw [Nat.mul_one] at c
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le ht c)

end Found.Pnp2607

#print axioms Found.Pnp2607.len_filt
#print axioms Found.Pnp2607.mem_filt
#print axioms Found.Pnp2607.filt_mem
#print axioms Found.Pnp2607.filt_and
#print axioms Found.Pnp2607.step_bound
#print axioms Found.Pnp2607.rightAll_cons
#print axioms Found.Pnp2607.pow_succ'
#print axioms Found.Pnp2607.shrink
#print axioms Found.Pnp2607.all_wrong

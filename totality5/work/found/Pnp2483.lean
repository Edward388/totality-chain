/-
  T330 piece 2483. found/Pnp2483 -- W37 tool (z), step 2: counting pair restrictions; few restrictions keep few pairs.
  Walls avoided: W46 (counting, no approximation); this is the averaging part of tool (z).
  allR m lists all 5^m pair restrictions (len_allR, len_mem). With the weight 2^(fixN rho), where fixN counts the fixed
  pairs, the total weight is 9^m (sum_w), since every pair contributes 1 (alive) + 4 * 2 (fixed). A restriction with at
  most a alive pairs has at least b fixed pairs when a + b = m, so (low_alive)
    #{rho in allR m : alive rho <= a} * 2^b <= 9^m.
  With a = m/10 and b = 9m/10 the count is at most 9^m / 2^(9m/10), a vanishing fraction of the 5^m restrictions
  (9 * 2^(1/10) < 10), so almost all restrictions keep more than m/10 pairs alive.
    * opts, conses, allR, sumN, cntB, len_app, len_allR, mem_app, mem_map_inv, mem_conses, len_mem, fixN, fix_alive,
      sumN_app, sumN_map, sumN_mul2, sum_w, cnt_le, pow_mono2, low_alive.
  CIC dependence: none.
-/
import found.Pnp2482
import found.Owf117
import lib.Semi
namespace Found.Pnp2483
set_option autoImplicit false
open Found.Pnp2482 (alive)
open LibAccMcsp (Mem mapB)

abbrev RR := List (Option (Prod Bool Bool))

def opts : List (Option (Prod Bool Bool)) :=
  [none, some (false, false), some (false, true), some (true, false), some (true, true)]

def conses : List (Option (Prod Bool Bool)) -> List RR -> List RR
  | [], _ => []
  | o :: os, L => mapB (fun r => o :: r) L ++ conses os L

def allR : Nat -> List RR
  | 0 => [[]]
  | m + 1 => conses opts (allR m)

def sumN {α : Type} (f : α -> Nat) : List α -> Nat
  | [] => 0
  | x :: L => f x + sumN f L

def cntB {α : Type} (p : α -> Bool) : List α -> Nat
  | [] => 0
  | x :: L => cond (p x) 1 0 + cntB p L

theorem len_app {α : Type} : forall a b : List α, (a ++ b).length = a.length + b.length :=
  LibAccNechED.lenApp

theorem len_allR : forall m : Nat, (allR m).length = 5 ^ m
  | 0 => rfl
  | m + 1 => by
    show (mapB _ (allR m) ++ (mapB _ (allR m) ++ (mapB _ (allR m) ++ (mapB _ (allR m) ++ (mapB _ (allR m) ++ []))))).length
      = 5 ^ m * 5
    rw [len_app, len_app, len_app, len_app, len_app, LibAccNechCount.len_map, LibAccNechCount.len_map,
      LibAccNechCount.len_map, LibAccNechCount.len_map, LibAccNechCount.len_map, len_allR m]
    have z : ([] : List RR).length = 0 := rfl
    rw [z]; generalize 5 ^ m = a; lib_nat

theorem mem_app {α : Type} (x : α) : forall a b : List α, Mem x (a ++ b) -> Mem x a \/ Mem x b
  | [], _, h => Or.inr h
  | _ :: a, b, h => match h with
    | Or.inl e => Or.inl (Or.inl e)
    | Or.inr h' => match mem_app x a b h' with
      | Or.inl h2 => Or.inl (Or.inr h2)
      | Or.inr h2 => Or.inr h2

theorem mem_map_inv {α β : Type} (g : α -> β) (y : β) : forall L : List α, Mem y (mapB g L) -> Exists fun x => Mem x L /\ y = g x
  | [], h => nomatch h
  | x :: L, h => match h with
    | Or.inl e => ⟨x, Or.inl rfl, e⟩
    | Or.inr h' => match mem_map_inv g y L h' with
      | ⟨z, hz, ez⟩ => ⟨z, Or.inr hz, ez⟩

theorem mem_conses (r : RR) (n : Nat) : forall (os : List (Option (Prod Bool Bool))) (L : List RR),
    (forall s, Mem s L -> s.length = n) -> Mem r (conses os L) -> r.length = n + 1
  | [], _, _, h => nomatch h
  | o :: os, L, hL, h => match mem_app r _ _ h with
    | Or.inl h1 => match mem_map_inv _ r L h1 with
      | ⟨s, hs, e⟩ => by rw [e]; exact congrArg Nat.succ (hL s hs)
    | Or.inr h2 => mem_conses r n os L hL h2

theorem len_mem : forall (m : Nat) (r : RR), Mem r (allR m) -> r.length = m
  | 0, r, h => match h with
    | Or.inl e => by rw [e]; rfl
    | Or.inr hh => nomatch hh
  | m + 1, r, h => mem_conses r m opts (allR m) (len_mem m) h

def fixN : RR -> Nat
  | [] => 0
  | none :: rs => fixN rs
  | some _ :: rs => fixN rs + 1

theorem fix_alive : forall rs : RR, fixN rs + alive rs = rs.length
  | [] => rfl
  | none :: rs => by
    show fixN rs + (alive rs + 1) = rs.length + 1
    rw [← fix_alive rs]; lib_nat
  | some _ :: rs => by
    show fixN rs + 1 + alive rs = rs.length + 1
    rw [← fix_alive rs]; lib_nat

theorem sumN_app {α : Type} (f : α -> Nat) : forall a b : List α, sumN f (a ++ b) = sumN f a + sumN f b
  | [], b => by show sumN f b = 0 + sumN f b; rw [Nat.zero_add]
  | x :: a, b => by
    show f x + sumN f (a ++ b) = f x + sumN f a + sumN f b
    rw [sumN_app f a b]; lib_nat

theorem sumN_map {α β : Type} (f : β -> Nat) (g : α -> β) : forall L : List α, sumN f (mapB g L) = sumN (fun x => f (g x)) L
  | [] => rfl
  | x :: L => by
    show f (g x) + sumN f (mapB g L) = f (g x) + sumN (fun x => f (g x)) L
    rw [sumN_map f g L]

theorem sumN_mul2 {α : Type} (f : α -> Nat) : forall L : List α, sumN (fun x => f x * 2) L = sumN f L * 2
  | [] => rfl
  | x :: L => by
    show f x * 2 + sumN (fun x => f x * 2) L = (f x + sumN f L) * 2
    rw [sumN_mul2 f L]; generalize f x = a; generalize sumN f L = b; lib_nat

/-- **Total weight of all restrictions.** -/
theorem sum_w : forall m : Nat, sumN (fun r => 2 ^ fixN r) (allR m) = 9 ^ m
  | 0 => rfl
  | m + 1 => by
    show sumN (fun r => 2 ^ fixN r) (mapB _ (allR m) ++ (mapB _ (allR m) ++ (mapB _ (allR m) ++
      (mapB _ (allR m) ++ (mapB _ (allR m) ++ []))))) = 9 ^ m * 9
    rw [sumN_app, sumN_app, sumN_app, sumN_app, sumN_app, sumN_map, sumN_map, sumN_map, sumN_map, sumN_map]
    have e1 : sumN (fun r : RR => 2 ^ fixN (none :: r)) (allR m) = 9 ^ m := sum_w m
    have e2 : forall p : Prod Bool Bool, sumN (fun r : RR => 2 ^ fixN (some p :: r)) (allR m) = 9 ^ m * 2 := by
      intro p
      rw [← sum_w m, ← sumN_mul2]; rfl
    rw [e1, e2, e2, e2, e2]
    generalize 9 ^ m = a; show a + (a * 2 + (a * 2 + (a * 2 + (a * 2 + 0)))) = a * 9; lib_nat

theorem cnt_le {α : Type} (p : α -> Bool) (f : α -> Nat) (c : Nat) :
    forall L : List α, (forall x, Mem x L -> p x = true -> c <= f x) -> cntB p L * c <= sumN f L
  | [], _ => by show 0 * c <= 0; rw [Nat.zero_mul]; exact Nat.le_refl 0
  | x :: L, h => by
    show (cond (p x) 1 0 + cntB p L) * c <= f x + sumN f L
    have ih := cnt_le p f c L (fun y hy => h y (Or.inr hy))
    have dm : forall u v : Nat, (u + v) * c = u * c + v * c := fun u v => by lib_nat
    rw [dm]
    cases e : p x with
    | false =>
      show 0 * c + cntB p L * c <= _
      rw [Nat.zero_mul, Nat.zero_add]; exact Nat.le_trans ih (Nat.le_add_left _ _)
    | true =>
      show 1 * c + cntB p L * c <= _
      rw [Nat.one_mul]; exact Nat.add_le_add (h x (Or.inl rfl) e) ih

theorem pow_mono2 (a b : Nat) (h : a <= b) : 2 ^ a <= 2 ^ b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (by show 2 ^ _ <= 2 ^ _ * 2; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos 1))

/-- **Few restrictions keep few pairs alive.** -/
theorem low_alive (m a b : Nat) (hab : a + b = m) :
    cntB (fun r => Nat.ble (alive r) a) (allR m) * 2 ^ b <= 9 ^ m := by
  rw [← sum_w m]
  apply cnt_le
  intro r hr hp
  apply pow_mono2
  have hl := len_mem m r hr
  have ha : alive r <= a := Nat.le_of_ble_eq_true hp
  have e := fix_alive r
  rw [hl, ← hab] at e
  apply Found.Owf117.cancel_r b (fixN r) (alive r)
  have s1 : b + alive r <= b + a := Nat.add_le_add_left ha b
  have s2 : b + a = fixN r + alive r := by rw [e]; exact Nat.add_comm b a
  rw [s2] at s1; exact s1

end Found.Pnp2483

#print axioms Found.Pnp2483.len_app
#print axioms Found.Pnp2483.len_allR
#print axioms Found.Pnp2483.mem_app
#print axioms Found.Pnp2483.mem_map_inv
#print axioms Found.Pnp2483.mem_conses
#print axioms Found.Pnp2483.len_mem
#print axioms Found.Pnp2483.fix_alive
#print axioms Found.Pnp2483.sumN_app
#print axioms Found.Pnp2483.sumN_map
#print axioms Found.Pnp2483.sumN_mul2
#print axioms Found.Pnp2483.sum_w
#print axioms Found.Pnp2483.cnt_le
#print axioms Found.Pnp2483.pow_mono2
#print axioms Found.Pnp2483.low_alive

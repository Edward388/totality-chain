/-
  T330 piece 2568. found/Pnp2568 -- W53 attack (d), step D4b: one restriction step shrinks the count of live long
  terms. A restriction rho is a list of fixed (variable, value) pairs; a term is alive if no fixed pair kills it, and
  long if alive with at least d+1 free variables. Fixing the pair chosen by Pnp2567.greedy_step and removing j from
  the free list gives 2f * #long' + (d+1) * #long <= 2f * #long with f = |Fr| (step_count).
    * kc, alive, longB, cntL, longs, ers_cnt, len_longs, kill_longs, long_next, per_term, cnt_next, step_count.
  CIC dependence: none.
-/
import found.Pnp2567
namespace Found.Pnp2568
set_option autoImplicit false
open Found.Pnp2567 (Tm mb cntF kill greedy_step)
open Found.Pnp2565 (ers ers_len ND)

/-- The pair (j, b) kills T. -/
def kc (j : Nat) (b : Bool) (T : Tm) : Bool := mb j T.1 && !(Bool.beq (T.2 j) b)

def alive : List (Nat × Bool) -> Tm -> Bool
  | [], _ => true
  | q :: rho, T => !(kc q.1 q.2 T) && alive rho T

def longB (d : Nat) (rho : List (Nat × Bool)) (Fr : List Nat) (T : Tm) : Bool :=
  alive rho T && Nat.ble (d + 1) (cntF T.1 Fr)

def cntL (d : Nat) (rho : List (Nat × Bool)) (Fr : List Nat) : List Tm -> Nat
  | [] => 0
  | T :: Ts => cond (longB d rho Fr T) 1 0 + cntL d rho Fr Ts

def longs (d : Nat) (rho : List (Nat × Bool)) (Fr : List Nat) : List Tm -> List Tm
  | [] => []
  | T :: Ts => cond (longB d rho Fr T) (T :: longs d rho Fr Ts) (longs d rho Fr Ts)

theorem ers_cnt (K : List Nat) (j : Nat) : forall Fr : List Nat, cntF K (ers j Fr) ≤ cntF K Fr
  | [] => Nat.le_refl _
  | k :: Fr => by
    show cntF K (cond (Nat.beq k j) Fr (k :: ers j Fr)) ≤ cond (mb k K) 1 0 + cntF K Fr
    cases Nat.beq k j with
    | true => exact Nat.le_add_left _ _
    | false => exact Nat.add_le_add_left (ers_cnt K j Fr) _

theorem len_longs (d : Nat) (rho : List (Nat × Bool)) (Fr : List Nat) : forall Ts : List Tm,
    (longs d rho Fr Ts).length = cntL d rho Fr Ts
  | [] => rfl
  | T :: Ts => by
    show (cond (longB d rho Fr T) (T :: longs d rho Fr Ts) (longs d rho Fr Ts)).length =
      cond (longB d rho Fr T) 1 0 + cntL d rho Fr Ts
    cases longB d rho Fr T with
    | true => show (longs d rho Fr Ts).length + 1 = 1 + cntL d rho Fr Ts; rw [len_longs d rho Fr Ts, Nat.add_comm]
    | false => show (longs d rho Fr Ts).length = 0 + cntL d rho Fr Ts; rw [len_longs d rho Fr Ts, Nat.zero_add]

theorem mem_longs (d : Nat) (rho : List (Nat × Bool)) (Fr : List Nat) : forall (Ts : List Tm) (T : Tm),
    List.Mem T (longs d rho Fr Ts) -> longB d rho Fr T = true
  | [], _, h => nomatch h
  | T0 :: Ts, T, h => by
    have h' : List.Mem T (cond (longB d rho Fr T0) (T0 :: longs d rho Fr Ts) (longs d rho Fr Ts)) := h
    cases hb : longB d rho Fr T0 with
    | true =>
      rw [hb] at h'
      cases h' with
      | head => exact hb
      | tail _ h2 => exact mem_longs d rho Fr Ts T h2
    | false => rw [hb] at h'; exact mem_longs d rho Fr Ts T h'

theorem kill_longs (d : Nat) (rho : List (Nat × Bool)) (Fr : List Nat) (j : Nat) (b : Bool) : forall Ts : List Tm,
    kill j b (longs d rho Fr Ts) = Found.Pnp2567.sumT (fun T => cond (longB d rho Fr T && kc j b T) 1 0) Ts
  | [] => rfl
  | T :: Ts => by
    show kill j b (cond (longB d rho Fr T) (T :: longs d rho Fr Ts) (longs d rho Fr Ts)) =
      cond (longB d rho Fr T && kc j b T) 1 0 + Found.Pnp2567.sumT (fun T => cond (longB d rho Fr T && kc j b T) 1 0) Ts
    rw [<- kill_longs d rho Fr j b Ts]
    cases longB d rho Fr T with
    | true => rfl
    | false => show kill j b (longs d rho Fr Ts) = 0 + kill j b (longs d rho Fr Ts); rw [Nat.zero_add]

theorem ble_mono {a b c : Nat} (h : Nat.ble a b = true) (hbc : b ≤ c) : Nat.ble a c = true :=
  Nat.ble_eq_true_of_le (Nat.le_trans (Nat.le_of_ble_eq_true h) hbc)

theorem long_next (d : Nat) (rho : List (Nat × Bool)) (Fr : List Nat) (j : Nat) (b : Bool) (T : Tm)
    (h : longB d ((j, b) :: rho) (ers j Fr) T = true) : longB d rho Fr T = true /\ kc j b T = false := by
  have h' : (!(kc j b T) && alive rho T) && Nat.ble (d + 1) (cntF T.1 (ers j Fr)) = true := h
  cases hk : kc j b T with
  | true => rw [hk] at h'; exact Bool.noConfusion h'
  | false =>
    rw [hk] at h'
    cases ha : alive rho T with
    | false => rw [ha] at h'; exact Bool.noConfusion h'
    | true =>
      rw [ha] at h'
      refine ⟨?_, rfl⟩
      show alive rho T && Nat.ble (d + 1) (cntF T.1 Fr) = true
      rw [ha, ble_mono h' (ers_cnt T.1 j Fr)]
      rfl

theorem per_term (d : Nat) (rho : List (Nat × Bool)) (Fr : List Nat) (j : Nat) (b : Bool) (T : Tm) :
    cond (longB d ((j, b) :: rho) (ers j Fr) T) 1 0 + cond (longB d rho Fr T && kc j b T) 1 0 ≤
      cond (longB d rho Fr T) 1 0 := by
  cases h1 : longB d ((j, b) :: rho) (ers j Fr) T with
  | true =>
    have q := long_next d rho Fr j b T h1
    rw [q.1, q.2]; exact Nat.le_refl _
  | false =>
    cases longB d rho Fr T with
    | true => cases kc j b T <;> exact Nat.le_of_ble_eq_true rfl
    | false => exact Nat.le_of_ble_eq_true rfl

theorem cnt_next (d : Nat) (rho : List (Nat × Bool)) (Fr : List Nat) (j : Nat) (b : Bool) : forall Ts : List Tm,
    cntL d ((j, b) :: rho) (ers j Fr) Ts + kill j b (longs d rho Fr Ts) ≤ cntL d rho Fr Ts
  | [] => Nat.le_refl 0
  | T :: Ts => by
    rw [kill_longs]
    show cond (longB d ((j, b) :: rho) (ers j Fr) T) 1 0 + cntL d ((j, b) :: rho) (ers j Fr) Ts +
      (cond (longB d rho Fr T && kc j b T) 1 0 +
        Found.Pnp2567.sumT (fun T => cond (longB d rho Fr T && kc j b T) 1 0) Ts) ≤
      cond (longB d rho Fr T) 1 0 + cntL d rho Fr Ts
    have ih := cnt_next d rho Fr j b Ts
    rw [kill_longs] at ih
    have hp := per_term d rho Fr j b T
    have e : cond (longB d ((j, b) :: rho) (ers j Fr) T) 1 0 + cntL d ((j, b) :: rho) (ers j Fr) Ts +
      (cond (longB d rho Fr T && kc j b T) 1 0 +
        Found.Pnp2567.sumT (fun T => cond (longB d rho Fr T && kc j b T) 1 0) Ts) =
      (cond (longB d ((j, b) :: rho) (ers j Fr) T) 1 0 + cond (longB d rho Fr T && kc j b T) 1 0) +
      (cntL d ((j, b) :: rho) (ers j Fr) Ts +
        Found.Pnp2567.sumT (fun T => cond (longB d rho Fr T && kc j b T) 1 0) Ts) := by lib_nat
    rw [e]
    exact Nat.add_le_add hp ih

/-- **Step count**: some free j and value b with 2f #long' + (d+1) #long <= 2f #long (f = |Fr|). -/
theorem step_count (d : Nat) (rho : List (Nat × Bool)) (j0 : Nat) (Fr : List Nat) (Ts : List Tm) :
    exists j b, List.Mem j (j0 :: Fr) /\
      2 * (Fr.length + 1) * cntL d ((j, b) :: rho) (ers j (j0 :: Fr)) Ts + (d + 1) * cntL d rho (j0 :: Fr) Ts ≤
        2 * (Fr.length + 1) * cntL d rho (j0 :: Fr) Ts := by
  obtain ⟨j, b, hj, hk⟩ := greedy_step d j0 Fr (longs d rho (j0 :: Fr) Ts) (fun T hT => by
    have q := mem_longs d rho (j0 :: Fr) Ts T hT
    have q' : alive rho T && Nat.ble (d + 1) (cntF T.1 (j0 :: Fr)) = true := q
    cases ha : alive rho T with
    | false => rw [ha] at q'; exact Bool.noConfusion q'
    | true => rw [ha] at q'; exact Nat.le_of_ble_eq_true q')
  refine ⟨j, b, hj, ?_⟩
  rw [len_longs] at hk
  have hc := cnt_next d rho (j0 :: Fr) j b Ts
  calc 2 * (Fr.length + 1) * cntL d ((j, b) :: rho) (ers j (j0 :: Fr)) Ts + (d + 1) * cntL d rho (j0 :: Fr) Ts
      ≤ 2 * (Fr.length + 1) * cntL d ((j, b) :: rho) (ers j (j0 :: Fr)) Ts +
        2 * (Fr.length + 1) * kill j b (longs d rho (j0 :: Fr) Ts) := Nat.add_le_add_left hk _
    _ = 2 * (Fr.length + 1) * (cntL d ((j, b) :: rho) (ers j (j0 :: Fr)) Ts + kill j b (longs d rho (j0 :: Fr) Ts)) :=
        (Nat.left_distrib _ _ _).symm
    _ ≤ 2 * (Fr.length + 1) * cntL d rho (j0 :: Fr) Ts := Nat.mul_le_mul_left _ hc

end Found.Pnp2568

#print axioms Found.Pnp2568.ers_cnt
#print axioms Found.Pnp2568.len_longs
#print axioms Found.Pnp2568.mem_longs
#print axioms Found.Pnp2568.kill_longs
#print axioms Found.Pnp2568.ble_mono
#print axioms Found.Pnp2568.long_next
#print axioms Found.Pnp2568.per_term
#print axioms Found.Pnp2568.cnt_next
#print axioms Found.Pnp2568.step_count

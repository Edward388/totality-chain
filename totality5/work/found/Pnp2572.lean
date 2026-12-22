/-
  T330 piece 2572. found/Pnp2572 -- W53 attack (d), step D6a: derivatives of single terms after the restriction.
  ind T s is the subcube indicator of the term T = (K, p). It depends only on K (dep_ind). Along directions L avoiding
  a variable j with s j = b fixed at the base point, a term killed by (j, b) has derivative 0 (cd_killed). A live
  short term -- fewer than |L| of the directions in K (cntF K L < |L|) -- also has derivative 0 (cd_short). A term
  that is not alive is killed by a pair of the restriction (dead_kill), and with no live long term every term is
  dead or short (no_long).
    * ind, dep_ind, mb_mem, mem_mb, ind_false, cd_pred, cd_killed, cnt_out, not_mem, cd_short, dead_kill, cntL_zero,
      no_long.
  CIC dependence: none.
-/
import found.Pnp2571
namespace Found.Pnp2572
set_option autoImplicit false
open Found.Pnp2567 (Tm mb cntF)
open Found.Pnp2565 (setT cd ND Dep set_ne beq_self cd_zero)
open Found.Pnp2568 (kc alive longB cntL)

def indK (p : Nat -> Bool) (s : Nat -> Bool) : List Nat -> Bool
  | [] => true
  | j :: K => Bool.beq (s j) (p j) && indK p s K

def ind (T : Tm) (s : Nat -> Bool) : Bool := indK T.2 s T.1

theorem dep_indK (p : Nat -> Bool) : forall (K : List Nat) (x y : Nat -> Bool),
    (forall i, List.Mem i K -> x i = y i) -> indK p x K = indK p y K
  | [], _, _, _ => rfl
  | j :: K, x, y, h => by
    show (Bool.beq (x j) (p j) && indK p x K) = (Bool.beq (y j) (p j) && indK p y K)
    rw [h j (List.Mem.head _), dep_indK p K x y (fun i hi => h i (List.Mem.tail _ hi))]

theorem dep_ind (T : Tm) : Dep T.1 (ind T) := fun x y h => dep_indK T.2 T.1 x y h

theorem mb_mem (j : Nat) : forall K : List Nat, mb j K = true -> List.Mem j K
  | [], h => Bool.noConfusion h
  | k :: K, h => by
    have h' : (Nat.beq j k || mb j K) = true := h
    cases hb : Nat.beq j k with
    | true => rw [LibMod.beq_true hb]; exact List.Mem.head _
    | false => rw [hb] at h'; exact List.Mem.tail _ (mb_mem j K h')

theorem mem_mb (j : Nat) : forall K : List Nat, List.Mem j K -> mb j K = true
  | [], h => nomatch h
  | k :: K, h => by
    show (Nat.beq j k || mb j K) = true
    cases h with
    | head => rw [beq_self]; rfl
    | tail _ h' => rw [mem_mb j K h']; cases Nat.beq j k <;> rfl

theorem not_mem (j : Nat) (K : List Nat) (h : mb j K = false) : Not (List.Mem j K) := fun hm => by
  rw [mem_mb j K hm] at h; exact Bool.noConfusion h

theorem ind_false (p : Nat -> Bool) (s : Nat -> Bool) (j : Nat) (hj : Bool.beq (s j) (p j) = false) :
    forall K : List Nat, List.Mem j K -> indK p s K = false
  | [], h => nomatch h
  | k :: K, h => by
    show (Bool.beq (s k) (p k) && indK p s K) = false
    cases h with
    | head => rw [hj]; rfl
    | tail _ h' => rw [ind_false p s j hj K h']; cases Bool.beq (s k) (p k) <;> rfl

theorem cd_pred (C : (Nat -> Bool) -> Bool) (j : Nat) (b : Bool) (hC : forall y, y j = b -> C y = false) :
    forall (L : List Nat) (x : Nat -> Bool), Not (List.Mem j L) -> x j = b -> cd L C x = false
  | [], x, _, hx => hC x hx
  | i :: L, x, hL, hx => by
    show xor (cd L C x) (cd L C (setT x i)) = false
    have hji : j ≠ i := fun e => hL (by rw [e]; exact List.Mem.head _)
    rw [cd_pred C j b hC L x (fun h => hL (List.Mem.tail _ h)) hx,
      cd_pred C j b hC L (setT x i) (fun h => hL (List.Mem.tail _ h)) (by rw [set_ne x i j hji]; exact hx)]
    rfl

theorem beq_ne_b (a b c : Bool) (h1 : Bool.beq c b = false) (h2 : a = b) : Bool.beq a c = false := by
  rw [h2]; cases b <;> cases c <;> first | rfl | exact Bool.noConfusion h1

/-- A term killed by (j, b), with x j = b and j not a direction, has derivative 0. -/
theorem cd_killed (T : Tm) (j : Nat) (b : Bool) (hk : kc j b T = true) (L : List Nat) (x : Nat -> Bool)
    (hL : Not (List.Mem j L)) (hx : x j = b) : cd L (ind T) x = false := by
  have hk' : (mb j T.1 && !(Bool.beq (T.2 j) b)) = true := hk
  cases hm : mb j T.1 with
  | false => rw [hm] at hk'; exact Bool.noConfusion hk'
  | true =>
    rw [hm] at hk'
    cases hb : Bool.beq (T.2 j) b with
    | true => rw [hb] at hk'; exact Bool.noConfusion hk'
    | false =>
      exact cd_pred (ind T) j b (fun y hy => ind_false T.2 y j (beq_ne_b (y j) b (T.2 j) hb hy) T.1 (mb_mem j T.1 hm))
        L x hL hx

theorem cnt_out (K : List Nat) : forall L : List Nat, cntF K L < L.length -> exists j, List.Mem j L /\ mb j K = false
  | [], h => absurd h (Nat.not_lt_zero _)
  | j :: L, h => by
    cases hb : mb j K with
    | false => exact ⟨j, List.Mem.head _, hb⟩
    | true =>
      have h' : 1 + cntF K L < L.length + 1 := by
        have q : cntF K (j :: L) = cond (mb j K) 1 0 + cntF K L := rfl
        rw [q, hb] at h; exact h
      obtain ⟨i, hi, hm⟩ := cnt_out K L (Nat.lt_of_succ_lt_succ (by rw [Nat.add_comm] at h'; exact h'))
      exact ⟨i, List.Mem.tail _ hi, hm⟩

/-- A term with fewer than |L| directions in its support has derivative 0 along distinct L. -/
theorem cd_short (T : Tm) (L : List Nat) (hnd : ND L) (h : cntF T.1 L < L.length) (x : Nat -> Bool) :
    cd L (ind T) x = false := by
  obtain ⟨j, hj, hm⟩ := cnt_out T.1 L h
  exact cd_zero T.1 (ind T) (dep_ind T) L hnd j hj (not_mem j T.1 hm) x

theorem dead_kill (T : Tm) : forall rho : List (Nat × Bool), alive rho T = false ->
    exists q, List.Mem q rho /\ kc q.1 q.2 T = true
  | [], h => Bool.noConfusion h
  | q :: rho, h => by
    have h' : (!(kc q.1 q.2 T) && alive rho T) = false := h
    cases hk : kc q.1 q.2 T with
    | true => exact ⟨q, List.Mem.head _, hk⟩
    | false =>
      rw [hk] at h'
      obtain ⟨q', hq, hq'⟩ := dead_kill T rho h'
      exact ⟨q', List.Mem.tail _ hq, hq'⟩

theorem cntL_zero (d : Nat) (rho : List (Nat × Bool)) (Fr : List Nat) : forall Ts : List Tm, cntL d rho Fr Ts = 0 ->
    forall T, List.Mem T Ts -> longB d rho Fr T = false
  | [], _, _, h => nomatch h
  | T0 :: Ts, h, T, hT => by
    have h' : cond (longB d rho Fr T0) 1 0 + cntL d rho Fr Ts = 0 := h
    cases hb : longB d rho Fr T0 with
    | true =>
      rw [hb] at h'
      have q : cntL d rho Fr Ts + 1 = 0 := by rw [Nat.add_comm]; exact h'
      exact Nat.noConfusion q
    | false =>
      rw [hb] at h'
      have h'' : cntL d rho Fr Ts = 0 := (Nat.zero_add _).symm.trans h'
      cases hT with
      | head => exact hb
      | tail _ h2 => exact cntL_zero d rho Fr Ts h'' T h2

/-- Not long: dead (killed by a restriction pair) or short (at most d free variables in K). -/
theorem no_long (d : Nat) (rho : List (Nat × Bool)) (Fr : List Nat) (T : Tm) (h : longB d rho Fr T = false) :
    (exists q, List.Mem q rho /\ kc q.1 q.2 T = true) \/ cntF T.1 Fr ≤ d := by
  have h' : (alive rho T && Nat.ble (d + 1) (cntF T.1 Fr)) = false := h
  cases ha : alive rho T with
  | false => exact Or.inl (dead_kill T rho ha)
  | true =>
    rw [ha] at h'
    refine Or.inr ?_
    cases Found.Pnp2567.le_tot (cntF T.1 Fr) d with
    | inl l => exact l
    | inr l =>
      cases Found.Pnp2566.le_cases d (cntF T.1 Fr) l with
      | inl e => rw [e]; exact Nat.le_refl _
      | inr l2 => rw [Nat.ble_eq_true_of_le l2] at h'; exact Bool.noConfusion h'

end Found.Pnp2572

#print axioms Found.Pnp2572.dep_indK
#print axioms Found.Pnp2572.dep_ind
#print axioms Found.Pnp2572.mb_mem
#print axioms Found.Pnp2572.mem_mb
#print axioms Found.Pnp2572.not_mem
#print axioms Found.Pnp2572.ind_false
#print axioms Found.Pnp2572.cd_pred
#print axioms Found.Pnp2572.beq_ne_b
#print axioms Found.Pnp2572.cd_killed
#print axioms Found.Pnp2572.cnt_out
#print axioms Found.Pnp2572.cd_short
#print axioms Found.Pnp2572.dead_kill
#print axioms Found.Pnp2572.cntL_zero
#print axioms Found.Pnp2572.no_long

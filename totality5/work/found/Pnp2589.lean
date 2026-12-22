/-
  T330 piece 2589. found/Pnp2589 -- W53 attack (f), step f3c: MOD_3 of MOD_6 gates needs exponentially many gates for AND.
  A list of fewer than 2^n masks misses some mask below n (exists_out: split the list by coordinate n - 1 and recurse
  into the shorter half). A circuit whose top is any period-3 function T of c + (number of true gates), over t gates
  that are period-6 functions of linear forms, and which computes AND_n, makes AND_n an F_3 combination of
  1 + K + K^2 characters with K = 1 + t * 4(1 + 2n + 4n^2) (and_poly). With no_sparse this gives
  2^n <= 1 + K + K^2 (w53g_and).
    * part, len_part, mem_part, pow2s, xor_ne, exists_out, cnt, gatesP, ofN_c1, ev_gates, len_gatesP, topP,
      and_poly, w53g_and.
  CIC dependence: none.
-/
import found.Pnp2588
namespace Found.Pnp2589
set_option autoImplicit false
open Found.Pnp2587 (F3 add mul bit chi evalL no_sparse)
open Found.Pnp2587.F3
open Found.Pnp2579 (Gate gval)
open Found.Pnp2588 (Poly zm chi_zm ofN ofN_add ofN_cond gateP gate3_id len_gateP gPoly ev_gPoly len_gPoly interp3 len_app ev_app)

def part (n : Nat) (b : Bool) : Poly -> Poly
  | [] => []
  | p :: M => cond (Bool.beq (p.2 n) b) (p :: part n b M) (part n b M)

theorem len_part (n : Nat) : forall M : Poly, (part n false M).length + (part n true M).length = M.length
  | [] => rfl
  | p :: M => by
    show (cond (Bool.beq (p.2 n) false) (p :: part n false M) (part n false M)).length +
      (cond (Bool.beq (p.2 n) true) (p :: part n true M) (part n true M)).length = M.length + 1
    cases p.2 n with
    | false =>
      show (part n false M).length + 1 + (part n true M).length = M.length + 1
      rw [<- len_part n M]; lib_nat
    | true =>
      show (part n false M).length + ((part n true M).length + 1) = M.length + 1
      rw [<- len_part n M]; lib_nat

theorem mem_part (n : Nat) (b : Bool) (p : F3 × (Nat -> Bool)) : forall M : Poly, List.Mem p M -> p.2 n = b -> List.Mem p (part n b M)
  | [], h, _ => nomatch h
  | q :: M, h, hb => by
    show List.Mem p (cond (Bool.beq (q.2 n) b) (q :: part n b M) (part n b M))
    cases h with
    | head =>
      have e : Bool.beq (p.2 n) b = true := by rw [hb]; cases b <;> rfl
      rw [e]; exact List.Mem.head _
    | tail _ h2 =>
      cases Bool.beq (q.2 n) b with
      | true => exact List.Mem.tail _ (mem_part n b p M h2 hb)
      | false => exact mem_part n b p M h2 hb

theorem pow2s (n : Nat) : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; lib_nat

theorem xor_ne (a b : Bool) (h : a = b -> False) : xor a b = true := by
  cases a <;> cases b
  · exact absurd rfl h
  · rfl
  · rfl
  · exact absurd rfl h

/-- **Fewer than 2^n masks miss some mask below n.** -/
theorem exists_out : forall (n : Nat) (M : Poly), M.length < 2 ^ n ->
    exists U : Nat -> Bool, forall p, List.Mem p M -> exists j, j < n /\ xor (p.2 j) (U j) = true
  | 0, [], _ => ⟨fun _ => false, fun _ h => nomatch h⟩
  | 0, _ :: M, h => absurd h (Nat.not_lt_of_le (Nat.succ_le_succ (Nat.zero_le M.length)))
  | n + 1, M, h => by
    have hsel : exists b, (part n b M).length < 2 ^ n := by
      cases Found.Pnp2581.lt_or_ge' (part n false M).length (2 ^ n) with
      | inl l => exact ⟨false, l⟩
      | inr g =>
        refine ⟨true, ?_⟩
        cases Found.Pnp2581.lt_or_ge' (part n true M).length (2 ^ n) with
        | inl l => exact l
        | inr g2 =>
          have h2 := Nat.add_le_add g g2
          rw [len_part, <- pow2s] at h2
          exact absurd h (Nat.not_lt_of_le h2)
    obtain ⟨b, hb⟩ := hsel
    obtain ⟨U, hU⟩ := exists_out n (part n b M) hb
    refine ⟨Found.Pnp2577.upd U n b, fun p hp => ?_⟩
    cases hpb : Bool.beq (p.2 n) b with
    | true =>
      have e : p.2 n = b := by
        cases h1 : p.2 n <;> cases b <;> rw [h1] at hpb <;> first | rfl | exact Bool.noConfusion hpb
      obtain ⟨j, hj, hx⟩ := hU p (mem_part n b p M hp e)
      have hjn : j ≠ n := fun e2 => Nat.lt_irrefl n (by rw [e2] at hj; exact hj)
      exact ⟨j, Nat.lt_succ_of_lt hj, by rw [Found.Pnp2587.upd_ne U n j b hjn]; exact hx⟩
    | false =>
      refine ⟨n, Nat.lt_succ_self n, ?_⟩
      rw [Found.Pnp2587.upd_at]
      exact xor_ne _ _ (fun e => by rw [e] at hpb; cases b <;> exact Bool.noConfusion hpb)

def cnt (n : Nat) (x : Nat -> Bool) : List Gate -> Nat
  | [] => 0
  | g :: gs => cond (gval n g x) 1 0 + cnt n x gs

def gatesP (n : Nat) : List Gate -> Poly
  | [] => []
  | g :: gs => gateP n g ++ gatesP n gs

theorem ofN_c1 (b : Bool) : ofN (cond b 1 0) = bit b := by cases b <;> rfl

theorem ev_gates (n : Nat) (x : Nat -> Bool) : forall gs : List Gate, (forall g, List.Mem g gs -> forall v, g.2 (v + 6) = g.2 v) ->
    evalL n (gatesP n gs) x = ofN (cnt n x gs)
  | [], _ => rfl
  | g :: gs, hp => by
    show evalL n (gateP n g ++ gatesP n gs) x = ofN (cond (gval n g x) 1 0 + cnt n x gs)
    rw [ev_app, ofN_add, ofN_c1, gate3_id n g (hp g (List.Mem.head _)) x,
      ev_gates n x gs (fun g' h' => hp g' (List.Mem.tail _ h'))]

theorem len_gatesP (n : Nat) : forall gs : List Gate, (gatesP n gs).length = gs.length * (4 * (1 + (2 * n + 2 * n * (2 * n))))
  | [] => (Nat.zero_mul _).symm
  | g :: gs => by
    show (gateP n g ++ gatesP n gs).length = (gs.length + 1) * _
    rw [len_app, len_gateP, len_gatesP n gs]; lib_nat

def topP (n c : Nat) (T : Nat -> Bool) (gs : List Gate) : Poly := gPoly (T 0) (T 1) (T 2) ((ofN c, zm) :: gatesP n gs)

theorem and_poly (n c : Nat) (T : Nat -> Bool) (hT : forall v, T (v + 3) = T v) (gs : List Gate)
    (hp : forall g, List.Mem g gs -> forall v, g.2 (v + 6) = g.2 v)
    (hC : forall x, T (c + cnt n x gs) = LibAccDagAnd.andB x n) (x : Nat -> Bool) :
    bit (LibAccDagAnd.andB x n) = evalL n (topP n c T gs) x := by
  rw [<- hC x, interp3 T hT, ofN_add]
  unfold topP
  rw [ev_gPoly]
  show _ = Found.Pnp2588.ip3 (T 0) (T 1) (T 2) (add (mul (ofN c) (chi zm x n)) (evalL n (gatesP n gs) x))
  rw [chi_zm, Found.Pnp2587.mul_one, ev_gates n x gs hp]

/-- **W53 attack (f3): MOD_3 of MOD_6 gates computing AND needs 2^n <= 1 + K + K^2.** -/
theorem w53g_and (n c : Nat) (T : Nat -> Bool) (hT : forall v, T (v + 3) = T v) (gs : List Gate)
    (hp : forall g, List.Mem g gs -> forall v, g.2 (v + 6) = g.2 v)
    (hC : forall x, T (c + cnt n x gs) = LibAccDagAnd.andB x n) :
    2 ^ n ≤ 1 + ((1 + gs.length * (4 * (1 + (2 * n + 2 * n * (2 * n))))) +
      (1 + gs.length * (4 * (1 + (2 * n + 2 * n * (2 * n))))) * (1 + gs.length * (4 * (1 + (2 * n + 2 * n * (2 * n)))))) := by
  have hl : (topP n c T gs).length = 1 + ((1 + gs.length * (4 * (1 + (2 * n + 2 * n * (2 * n))))) +
      (1 + gs.length * (4 * (1 + (2 * n + 2 * n * (2 * n))))) * (1 + gs.length * (4 * (1 + (2 * n + 2 * n * (2 * n)))))) := by
    unfold topP
    rw [len_gPoly]
    show 1 + ((gatesP n gs).length + 1 + ((gatesP n gs).length + 1) * ((gatesP n gs).length + 1)) = _
    rw [len_gatesP, Nat.add_comm _ 1]
  rw [<- hl]
  cases Found.Pnp2581.lt_or_ge' (topP n c T gs).length (2 ^ n) with
  | inr g => exact g
  | inl l =>
    obtain ⟨U, hU⟩ := exists_out n (topP n c T gs) l
    exact False.elim (no_sparse n (topP n c T gs) (and_poly n c T hT gs hp hC) U hU)

end Found.Pnp2589

#print axioms Found.Pnp2589.len_part
#print axioms Found.Pnp2589.mem_part
#print axioms Found.Pnp2589.pow2s
#print axioms Found.Pnp2589.xor_ne
#print axioms Found.Pnp2589.exists_out
#print axioms Found.Pnp2589.ofN_c1
#print axioms Found.Pnp2589.ev_gates
#print axioms Found.Pnp2589.len_gatesP
#print axioms Found.Pnp2589.and_poly
#print axioms Found.Pnp2589.w53g_and

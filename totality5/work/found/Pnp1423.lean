/-
  T330 piece 1423. found/Pnp1423 -- placing the record fields for the window check (route (a)-2,
  step (viii), PNP_MAP note 91 progress 83): the window record holds eight fields of width W in the
  order k0, n1, k1, n2, D0, D1, g, g3 (the four fields of the load record of Pnp1359 first, then the
  selector bits and gaps), read by FldsAt (Pnp1336) with the work group R + 63 .. R + 67 directly onto
  their places in the window check on B = R + 16: R + 21, 45, 35, 46, 17, 31, 47, 48. The targets are
  listed in wl, pairwise distinct (distB) and below 63 (allLtB), so they are distinct and outside the
  work group (nthN_ne, nthN_bd). fldpl_run:
  the eight targets get the fields at binV l + j W, the position moves by 8 W, and every register other
  than the work group and the targets is kept).

  nthN, sortB, notInB, distB, allLtB, wl; andT2, head_lt, nthN_lt, beq_of_bne, notIn_nth, nthN_ne, nthN_bd, fldpl_run.
    * wl; fldpl_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1422

namespace Found.Pnp1423

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns)
open Found.Pnp779 (onesL)
open Found.Pnp819 (ones)
open Found.Pnp1289 (rdL)
open Found.Pnp1336 (FldsAt flds_run)
open Found.Pnp1325 (nb)

def nthN : List Nat -> Nat -> Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, n + 1 => nthN l n

def sortB : List Nat -> Bool
  | [] => true
  | a :: l => match l with
    | [] => true
    | b :: _ => Nat.blt a b && sortB l

def notInB (c : Nat) : List Nat -> Bool
  | [] => true
  | a :: l => (Nat.beq c a == false) && notInB c l

def distB : List Nat -> Bool
  | [] => true
  | a :: l => notInB a l && distB l

def allLtB (c : Nat) : List Nat -> Bool
  | [] => true
  | a :: l => Nat.blt a c && allLtB c l

theorem andT2 : forall (a b : Bool), (a && b) = true -> a = true /\ b = true
  | true, true, _ => ⟨rfl, rfl⟩
  | true, false, h => nomatch h
  | false, _, h => nomatch h

theorem head_lt : forall (a : Nat) (l : List Nat) (j : Nat), sortB (a :: l) = true -> j < l.length -> a < nthN l j
  | _, [], _, _, hj => absurd hj (Nat.not_lt_zero _)
  | _, _ :: _, 0, h, _ => Nat.le_of_ble_eq_true (andT2 _ _ h).1
  | _, b :: l, j + 1, h, hj =>
    Nat.lt_trans (Nat.le_of_ble_eq_true (andT2 _ _ h).1) (head_lt b l j (andT2 _ _ h).2 (Nat.lt_of_succ_lt_succ hj))

theorem nthN_lt : forall (l : List Nat) (i j : Nat), sortB l = true -> i < j -> j < l.length -> nthN l i < nthN l j
  | [], _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | a :: l, 0, j + 1, h, _, hj => head_lt a l j h (Nat.lt_of_succ_lt_succ hj)
  | _ :: _, _, 0, _, hij, _ => absurd hij (Nat.not_lt_zero _)
  | a :: l, i + 1, j + 1, h, hij, hj => by
    have hl : sortB l = true := by
      cases l with
      | nil => exact rfl
      | cons b l' => exact (andT2 _ _ h).2
    exact nthN_lt l i j hl (Nat.lt_of_succ_lt_succ hij) (Nat.lt_of_succ_lt_succ hj)

theorem beq_of_bne : forall (b : Bool), (b == false) = true -> b = false
  | false, _ => rfl
  | true, h => nomatch h

theorem notIn_nth (c : Nat) : forall (l : List Nat) (j : Nat), notInB c l = true -> j < l.length -> Nat.beq c (nthN l j) = false
  | [], _, _, hj => absurd hj (Nat.not_lt_zero _)
  | _ :: _, 0, h, _ => beq_of_bne _ (andT2 _ _ h).1
  | _ :: l, j + 1, h, hj => notIn_nth c l j (andT2 _ _ h).2 (Nat.lt_of_succ_lt_succ hj)

theorem nthN_ne : forall (l : List Nat) (i j : Nat), distB l = true -> i < j -> j < l.length ->
    Nat.beq (nthN l i) (nthN l j) = false
  | [], _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | a :: l, 0, j + 1, h, _, hj => notIn_nth a l j (andT2 _ _ h).1 (Nat.lt_of_succ_lt_succ hj)
  | _ :: _, _, 0, _, hij, _ => absurd hij (Nat.not_lt_zero _)
  | _ :: l, i + 1, j + 1, h, hij, hj => nthN_ne l i j (andT2 _ _ h).2 (Nat.lt_of_succ_lt_succ hij) (Nat.lt_of_succ_lt_succ hj)

theorem nthN_bd (c : Nat) : forall (l : List Nat) (i : Nat), allLtB c l = true -> i < l.length -> nthN l i < c
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, h, _ => Nat.le_of_ble_eq_true (andT2 _ _ h).1
  | _ :: l, i + 1, h, hi => nthN_bd c l i (andT2 _ _ h).2 (Nat.lt_of_succ_lt_succ hi)

/-- The places of the eight record fields, relative to R. -/
def wl : List Nat := [21, 45, 35, 46, 17, 31, 47, 48]

theorem fldpl_run (xs : List (List Bool)) (q : List IIns) (o k R W : Nat)
    (he : FldsAt q o k (R + 63) (fun j => R + nthN wl j) 8) (l : List Bool) (x : Nat -> List Bool)
    (h0 : x (R + 63 + 0) = onesL W) (h1 : x (R + 63 + 1) = []) (h2 : x (R + 63 + 2) = []) (h3 : x (R + 63 + 3) = l)
    (h4 : x (R + 63 + 4) = []) (ht : forall j, j < 8 -> x (R + nthN wl j) = []) :
    Exists fun N => Exists fun y => N + 6 * ones (y (R + 63 + 3)) <= 8 * (21 * W + 3) + 6 * ones l /\
      IRuns xs q N o x (o + 25 * 8) y /\ y (R + 63 + 0) = onesL W /\ y (R + 63 + 1) = [] /\ y (R + 63 + 2) = [] /\
      binV (y (R + 63 + 3)) = binV l + 8 * W /\ y (R + 63 + 4) = [] /\
      (forall j, j < 8 -> y (R + nthN wl j) = rdL xs k (binV l + j * W) W []) /\
      forall i, (forall j, j <= 4 -> Nat.beq i (R + 63 + j) = false) -> (forall j, j < 8 -> Nat.beq i (R + nthN wl j) = false) ->
        y i = x i := by
  have hG : forall i j, i < 8 -> j <= 4 -> Nat.beq (R + nthN wl i) (R + 63 + j) = false := fun i j hi _ =>
    Found.Pnp1305.nb_lt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (nthN_bd 63 wl i rfl hi) R) (Nat.le_add_right _ j))
  have hD : forall i j, i < j -> j < 8 -> Nat.beq (R + nthN wl i) (R + nthN wl j) = false := fun i j hij hj =>
    nb R _ _ (nthN_ne wl i j rfl hij hj)
  obtain ⟨N, y, b, Rr, y0, y1, y2, y3, y4, yd, yk⟩ := flds_run xs q o k (R + 63) (fun j => R + nthN wl j) W 8 he hG hD l x
    h0 h1 h2 h3 h4
  exact ⟨N, y, b, Rr, y0, y1, y2, y3, y4, fun j hj => by rw [yd j hj, ht j hj], yk⟩

end Found.Pnp1423

#print axioms Found.Pnp1423.andT2
#print axioms Found.Pnp1423.head_lt
#print axioms Found.Pnp1423.nthN_lt
#print axioms Found.Pnp1423.beq_of_bne
#print axioms Found.Pnp1423.notIn_nth
#print axioms Found.Pnp1423.nthN_ne
#print axioms Found.Pnp1423.nthN_bd
#print axioms Found.Pnp1423.fldpl_run

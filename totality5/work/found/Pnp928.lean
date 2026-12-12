/-
  T330 piece 928. found/Pnp928 -- clearing a list of registers (route (a)-2, route R1: the end of the
  register-pass body empties a fixed list of work registers; with concrete register numbers the
  distinctness of the list is a Boolean computation).

  notIn a l: a is not in l; ndB l: the entries of l are pairwise distinct. If ndB l is true, the
  entries nthN l m are pairwise distinct (ndB_hd); if r avoids every entry of l, Fresh (nthN l) r
  |l| (avoid_fresh). With ClrsAt q o (nthN l) |l| and ndB l, the run from o reaches o + |l| with
  every entry of l empty and every register that avoids l kept (clrL_run).
    * notIn, ndB; and_tt, not_tt, notIn_nth, ndB_hd, avoid_nth, avoid_fresh, clrL_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp880
import found.Pnp879

namespace Found.Pnp928

open Found.Pnp774 (IIns)
open Found.Pnp799 (IRuns)
open Found.Pnp849 (Fresh nthN)
open Found.Pnp879 (Avoid)
open Found.Pnp880 (ClrsAt clrs_run)

def notIn (a : Nat) : List Nat -> Bool
  | [] => true
  | b :: l => !(Nat.beq b a) && notIn a l

def ndB : List Nat -> Bool
  | [] => true
  | a :: l => notIn a l && ndB l

theorem and_tt (a b : Bool) (h : (a && b) = true) : a = true /\ b = true := by
  cases a with
  | false => cases h
  | true => cases b with
    | false => cases h
    | true => exact ⟨rfl, rfl⟩

theorem not_tt (a : Bool) (h : (!a) = true) : a = false := by
  cases a with
  | false => rfl
  | true => cases h

theorem notIn_nth (a : Nat) : forall (l : List Nat) (m : Nat), notIn a l = true -> m < l.length ->
    Nat.beq (nthN l m) a = false
  | [], _, _, hm => absurd hm (Nat.not_lt_zero _)
  | _ :: _, 0, h, _ => not_tt _ (and_tt _ _ h).1
  | _ :: l, m + 1, h, hm => notIn_nth a l m (and_tt _ _ h).2 (Nat.lt_of_succ_lt_succ hm)

theorem ndB_hd : forall (l : List Nat) (m m' : Nat), ndB l = true -> m < l.length -> m' < l.length -> m' < m ->
    Nat.beq (nthN l m) (nthN l m') = false
  | [], _, _, _, hm, _, _ => absurd hm (Nat.not_lt_zero _)
  | _ :: _, 0, _, _, _, _, hl => absurd hl (Nat.not_lt_zero _)
  | a :: l, m + 1, 0, h, hm, _, _ => notIn_nth a l m (and_tt _ _ h).1 (Nat.lt_of_succ_lt_succ hm)
  | _ :: l, m + 1, m' + 1, h, hm, hm', hl =>
    ndB_hd l m m' (and_tt _ _ h).2 (Nat.lt_of_succ_lt_succ hm) (Nat.lt_of_succ_lt_succ hm') (Nat.lt_of_succ_lt_succ hl)

theorem avoid_nth (r : Nat) : forall (l : List Nat) (m : Nat), Avoid r l -> m < l.length -> Nat.beq r (nthN l m) = false
  | [], _, _, hm => absurd hm (Nat.not_lt_zero _)
  | _ :: _, 0, h, _ => h.1
  | _ :: l, m + 1, h, hm => avoid_nth r l m h.2 (Nat.lt_of_succ_lt_succ hm)

theorem avoid_fresh (r : Nat) (l : List Nat) (h : Avoid r l) : Fresh (nthN l) r l.length :=
  fun m hm => avoid_nth r l m h hm

theorem clrL_run (xs : List (List Bool)) (q : List IIns) (o : Nat) (l : List Nat) (hC : ClrsAt q o (nthN l) l.length)
    (hd : ndB l = true) (x : Nat -> List Bool) :
    Exists fun N => Exists fun y => IRuns xs q N o x (o + l.length) y /\ (forall m, m < l.length -> y (nthN l m) = []) /\
      forall r, Avoid r l -> y r = x r := by
  obtain ⟨N, y, R, c, k⟩ := clrs_run xs q l.length o (nthN l) x hC (fun m m' hm hm' hl => ndB_hd l m m' hd hm hm' hl)
  exact ⟨N, y, R, c, fun r hr => k r (avoid_fresh r l hr)⟩

end Found.Pnp928

#print axioms Found.Pnp928.and_tt
#print axioms Found.Pnp928.not_tt
#print axioms Found.Pnp928.notIn_nth
#print axioms Found.Pnp928.ndB_hd
#print axioms Found.Pnp928.avoid_nth
#print axioms Found.Pnp928.avoid_fresh
#print axioms Found.Pnp928.clrL_run

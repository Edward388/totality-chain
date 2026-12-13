/-
  T330 piece 1477. found/Pnp1477 -- where a claimed predecessor sits in the predecessor value list
  (route (a)-2, PNP_MAP note 91 progress 108): the claim entries of register r (segments d = 0, 1) of
  block j + 1 name the predecessors at positions r + r + d + 1 of the claim predecessor list
  prP k C (j + 1) (prP_nth, through prC_nth and prC_len), so in a value list read along that list
  position r + r + d + 1 holds the value of the claimed node (vals_at). This is the position the
  record soundness condition EntOk (Pnp1429) reads with nthA v0 vals (r + r + d + 1).

  len_app, prC_len, lt2, prC_nth, prP_nth, nthA_look, vals_at.
    * prC_nth, prP_nth, vals_at.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1476

namespace Found.Pnp1477

open Found.Pnp690 (look)
open Found.Pnp741 (nthN nthA dflt nthN_app_l nthN_app_r)
open Found.Pnp743 (Val v0)
open Found.Pnp752 (V2 mapFst)
open Found.Pnp1286 (clm)
open Found.Pnp1287 (prC prP)

theorem len_app : forall (A B : List Nat), (A ++ B).length = A.length + B.length
  | [], B => (Nat.zero_add B.length).symm
  | _ :: A, B => by
    show (A ++ B).length + 1 = A.length + 1 + B.length
    rw [len_app A B, Nat.add_assoc, Nat.add_comm B.length 1, ← Nat.add_assoc]

theorem prC_len (C : Nat -> Nat -> Prod Bool Nat) (j : Nat) : forall k, (prC C j k).length = k + k
  | 0 => rfl
  | k + 1 => by
    show (prC C j k ++ _).length = k + 1 + (k + 1)
    rw [len_app, prC_len C j k]
    show k + k + 2 = k + 1 + (k + 1)
    rw [Nat.succ_add k (k + 1)]
    rfl

theorem lt2 (r k d : Nat) (hr : r < k) (hd : d < 2) : r + r + d < k + k := by
  have a : r + r + d < r + r + 2 := Nat.add_lt_add_left hd (r + r)
  have b : r + 1 + (r + 1) <= k + k := Nat.add_le_add hr hr
  have e : r + r + 2 = r + 1 + (r + 1) := by rw [Nat.succ_add r (r + 1)]; rfl
  rw [e] at a
  exact Nat.lt_of_lt_of_le a b

theorem prC_nth (C : Nat -> Nat -> Prod Bool Nat) (j : Nat) :
    forall k r d, r < k -> d < 2 -> nthN (prC C j k) (r + r + d) = dflt (clm (C r d).1 (C r d).2) j
  | 0, r, _, hr, _ => absurd hr (Nat.not_lt_zero r)
  | k + 1, r, d, hr, hd => by
    show nthN (prC C j k ++ [dflt (clm (C k 0).1 (C k 0).2) j, dflt (clm (C k 1).1 (C k 1).2) j]) (r + r + d) = _
    cases Nat.lt_or_ge r k with
    | inl lt =>
      rw [nthN_app_l _ _ _ (by rw [prC_len C j k]; exact lt2 r k d lt hd)]
      exact prC_nth C j k r d lt hd
    | inr ge =>
      have rk : r = k := Nat.le_antisymm (Nat.le_of_lt_succ hr) ge
      rw [rk]
      have e : k + k + d = (prC C j k).length + d := by rw [prC_len C j k]
      rw [e, nthN_app_r]
      cases d with
      | zero => rfl
      | succ d =>
        cases d with
        | zero => rfl
        | succ d => exact absurd hd (Nat.not_lt_of_le (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le d))))

theorem prP_nth (k : Nat) (C : Nat -> Nat -> Nat -> Prod Bool Nat) (j r d : Nat) (hr : r < k) (hd : d < 2) :
    nthN (prP k C (j + 1)) (r + r + d + 1) = dflt (clm (C (j + 1) r d).1 (C (j + 1) r d).2) j :=
  prC_nth (C (j + 1)) j k r d hr hd

theorem nthA_look (f : Nat -> V2) : forall (l : List Nat) (i : Nat), i < l.length ->
    nthA v0 (mapFst (look f l)) i = (f (nthN l i)).1
  | [], i, h => absurd h (Nat.not_lt_zero i)
  | _ :: _, 0, _ => rfl
  | _ :: l, i + 1, h => nthA_look f l i (Nat.lt_of_succ_lt_succ h)

/-- Position r + r + d + 1 of a value list read along the claim predecessor list holds the claimed node. -/
theorem vals_at (f : Nat -> V2) (k : Nat) (C : Nat -> Nat -> Nat -> Prod Bool Nat) (j r d : Nat) (hr : r < k) (hd : d < 2) :
    nthA v0 (mapFst (look f (prP k C (j + 1)))) (r + r + d + 1) = (f (dflt (clm (C (j + 1) r d).1 (C (j + 1) r d).2) j)).1 := by
  rw [nthA_look f (prP k C (j + 1)) (r + r + d + 1) ?_, prP_nth k C j r d hr hd]
  show r + r + d + 1 < (prC (C (j + 1)) j k).length + 1
  rw [prC_len]
  exact Nat.succ_lt_succ (lt2 r k d hr hd)

end Found.Pnp1477

#print axioms Found.Pnp1477.len_app
#print axioms Found.Pnp1477.prC_len
#print axioms Found.Pnp1477.lt2
#print axioms Found.Pnp1477.prC_nth
#print axioms Found.Pnp1477.prP_nth
#print axioms Found.Pnp1477.nthA_look
#print axioms Found.Pnp1477.vals_at

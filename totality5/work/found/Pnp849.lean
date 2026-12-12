/-
  T330 piece 849. found/Pnp849 -- reading the fields of an instruction into registers (route
  (a)-2, route R1: after the fetch, field m of the instruction is copied in unary to its own
  register cs m).

  FieldsR q o k i t cs n puts n field-skip blocks of Pnp841 at o, o + 17, ..., block m pushing on
  register cs m. If the cs m are distinct from each other and from i and t, and string k is
  pre ++ unAs l rest with the position at |pre|, the chain reaches o + 17 |l| with the position at
  |pre| + lenF l, register cs m holding (nthN l m) ones on top of its old value for m < |l|, t
  empty and every register outside i, t and the cs m kept; steps plus 6 ones (y i) are at most
  costF l + 6 ones (x i) (fieldsR_run).
    * nthN, FieldsR, Fresh; fieldsR_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp843

namespace Found.Pnp849

open Found.Pnp774 (IIns binV)
open Found.Pnp760 (unA)
open Found.Pnp805 (nthS)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp810 (trs)
open Found.Pnp819 (ones)
open Found.Pnp841 (FieldAt field_run)
open Found.Pnp843 (unAs lenF costF unA_split)
open Found.Pnp831 (beq_symm)

def nthN : List Nat -> Nat -> Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, m + 1 => nthN l m

def FieldsR (q : List IIns) (o k i t : Nat) (cs : Nat -> Nat) (n : Nat) : Prop :=
  forall m, m < n -> FieldAt q (o + 17 * m) k i (cs m) t

/-- Register r is none of cs 0, ..., cs (n - 1). -/
def Fresh (cs : Nat -> Nat) (r n : Nat) : Prop := forall m, m < n -> Nat.beq r (cs m) = false

theorem fieldsR_run (xs : List (List Bool)) (q : List IIns) (k i t : Nat) (hit : Nat.beq i t = false)
    (rest : List Bool) :
    forall (l : List Nat) (cs : Nat -> Nat) (o : Nat) (pre : List Bool) (x : Nat -> List Bool),
      FieldsR q o k i t cs l.length -> Fresh cs i l.length -> Fresh cs t l.length ->
      (forall m m', m < l.length -> m' < l.length -> m' < m -> Nat.beq (cs m) (cs m') = false) ->
      nthS xs k = some (pre ++ unAs l rest) -> binV (x i) = pre.length -> x t = [] ->
      Exists fun N => Exists fun y => N + 6 * ones (y i) <= costF l + 6 * ones (x i) /\
        IRuns xs q N o x (o + 17 * l.length) y /\ binV (y i) = pre.length + lenF l /\ y t = [] /\
        (forall m, m < l.length -> y (cs m) = trs (nthN l m) ++ x (cs m)) /\
        forall r, Nat.beq r i = false -> Nat.beq r t = false -> Fresh cs r l.length -> y r = x r
  | [], _, o, pre, x, _, _, _, _, _, hx, ht => ⟨0, x, by rw [Nat.zero_add]; exact Nat.le_add_left _ _, ⟨rfl, fun _ => rfl⟩,
      hx, ht, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩
  | a :: l, cs, o, pre, x, hF, fi, ft, hd, hk, hx, ht => by
    have h0 : FieldAt q o k i (cs 0) t := hF 0 (Nat.succ_pos _)
    have hic : Nat.beq i (cs 0) = false := fi 0 (Nat.succ_pos _)
    have htc : Nat.beq t (cs 0) = false := ft 0 (Nat.succ_pos _)
    obtain ⟨N1, y1, b1, R1, i1, c1, t1, k1⟩ := field_run xs q o k i (cs 0) t h0 hic htc hit pre (unAs l rest) a hk x hx ht
    have sp := unA_split pre (unAs l rest) a
    let cs' : Nat -> Nat := fun m => cs (m + 1)
    have hF' : FieldsR q (o + 17) k i t cs' l.length := fun m hm => by
      have := hF (m + 1) (Nat.succ_lt_succ hm)
      rw [Nat.mul_succ, Nat.add_comm (17 * m) 17, ← Nat.add_assoc] at this
      exact this
    have fi' : Fresh cs' i l.length := fun m hm => fi (m + 1) (Nat.succ_lt_succ hm)
    have ft' : Fresh cs' t l.length := fun m hm => ft (m + 1) (Nat.succ_lt_succ hm)
    have hd' : forall m m', m < l.length -> m' < l.length -> m' < m -> Nat.beq (cs' m) (cs' m') = false :=
      fun m m' hm hm' hlt => hd (m + 1) (m' + 1) (Nat.succ_lt_succ hm) (Nat.succ_lt_succ hm') (Nat.succ_lt_succ hlt)
    have hk' : nthS xs k = some ((pre ++ unA a []) ++ unAs l rest) := by rw [← sp.1]; exact hk
    obtain ⟨N2, y, b2, R2, i2, t2, cy, ky⟩ :=
      fieldsR_run xs q k i t hit rest l cs' (o + 17) (pre ++ unA a []) y1 hF' fi' ft' hd' hk' (by rw [i1, sp.2]) t1
    have eo : o + 17 + 17 * l.length = o + 17 * (a :: l).length := by
      show o + 17 + 17 * l.length = o + 17 * (l.length + 1)
      rw [Nat.mul_succ, Nat.add_assoc, Nat.add_comm 17]
    rw [eo] at R2
    have fr0 : Fresh cs' (cs 0) l.length := fun m hm =>
      beq_symm _ _ (hd (m + 1) 0 (Nat.succ_lt_succ hm) (Nat.succ_pos _) (Nat.succ_pos m))
    refine ⟨N1 + N2, y, ?_, iruns_seq xs q _ _ o (o + 17) _ x y1 y R1 R2, ?_, t2, ?_, ?_⟩
    · have s := Nat.add_le_add b1 b2
      have e1 : N1 + 6 * ones (y1 i) + (N2 + 6 * ones (y i)) = N1 + N2 + 6 * ones (y i) + 6 * ones (y1 i) := by lib_nat
      have e2 : 12 * a + 10 + 6 * ones (x i) + (costF l + 6 * ones (y1 i)) =
          12 * a + 10 + costF l + 6 * ones (x i) + 6 * ones (y1 i) := by lib_nat
      rw [e1, e2] at s
      exact Found.Pnp834.le_cancel_r _ _ _ s
    · rw [i2, sp.2]
      show pre.length + a + 1 + lenF l = pre.length + (a + 1 + lenF l)
      rw [Nat.add_assoc, Nat.add_assoc, Nat.add_assoc a]
    · intro m hm
      cases m with
      | zero =>
        rw [ky (cs 0) (beq_symm i (cs 0) hic) (beq_symm t (cs 0) htc) fr0, c1]
        rfl
      | succ m =>
        rw [cy m (Nat.lt_of_succ_lt_succ hm)]
        show trs (nthN l m) ++ y1 (cs (m + 1)) = trs (nthN l m) ++ x (cs (m + 1))
        rw [k1 (cs (m + 1)) (beq_symm i _ (fi (m + 1) hm)) (hd (m + 1) 0 hm (Nat.succ_pos _) (Nat.succ_pos m))
          (beq_symm t _ (ft (m + 1) hm))]
    · intro r ri rt fr
      rw [ky r ri rt (fun m hm => fr (m + 1) (Nat.succ_lt_succ hm))]
      exact k1 r ri (fr 0 (Nat.succ_pos _)) rt

end Found.Pnp849

#print axioms Found.Pnp849.fieldsR_run

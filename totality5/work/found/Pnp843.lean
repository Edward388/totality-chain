/-
  T330 piece 843. found/Pnp843 -- skipping a run of unary fields (route (a)-2, route R1: an
  instruction of encP has a fixed number of unary fields for each tag, so skipping it is a chain
  of field skips).

  unAs l rest writes the unary fields of l in order in front of rest. FieldsAt q o k i c t n puts
  n field-skip blocks of Pnp841 at o, o + 17, ..., o + 17 (n - 1). If string k is
  pre ++ unAs l rest with |l| = n and the position register holds |pre|, the chain reaches
  o + 17 n with the position at |pre| + lenF l (lenF l = sum of a + 1 over l), the ones of the
  fields pushed on c, t empty and the other registers kept; steps plus 6 ones (y i) are at most
  costF l + 6 ones (x i) with costF l = sum of 12 a + 10 (fields_run).
    * unAs, lenF, costF, sumA, FieldsAt; len_unA, unA_split, fields_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp841
import found.Pnp835

namespace Found.Pnp843

open Found.Pnp774 (IIns binV)
open Found.Pnp760 (unA)
open Found.Pnp805 (nthS)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp810 (trs)
open Found.Pnp819 (ones)
open Found.Pnp835 (trs_app)
open Found.Pnp841 (FieldAt field_run)
open Found.Pnp763 (len_app')

def unAs : List Nat -> List Bool -> List Bool
  | [], rest => rest
  | a :: l, rest => unA a (unAs l rest)

def lenF : List Nat -> Nat
  | [] => 0
  | a :: l => a + 1 + lenF l

def costF : List Nat -> Nat
  | [] => 0
  | a :: l => 12 * a + 10 + costF l

def sumA : List Nat -> Nat
  | [] => 0
  | a :: l => sumA l + a

def FieldsAt (q : List IIns) (o k i c t n : Nat) : Prop := forall m, m < n -> FieldAt q (o + 17 * m) k i c t

theorem len_unA (rest : List Bool) : forall a : Nat, (unA a rest).length = rest.length + (a + 1)
  | 0 => rfl
  | a + 1 => by
    show (unA a rest).length + 1 = rest.length + (a + 1 + 1)
    rw [len_unA rest a]
    rfl

theorem unA_split (pre rest : List Bool) (a : Nat) :
    pre ++ unA a rest = (pre ++ unA a []) ++ rest /\ (pre ++ unA a []).length = pre.length + a + 1 := by
  constructor
  · rw [Found.Owf140.app_assoc']
    exact congrArg (fun z => pre ++ z) (unA_app a rest)
  · rw [len_app', len_unA [] a]
    show pre.length + (0 + (a + 1)) = pre.length + a + 1
    rw [Nat.zero_add, Nat.add_assoc]
where
  unA_app : forall (a : Nat) (rest : List Bool), unA a rest = unA a [] ++ rest
    | 0, _ => rfl
    | a + 1, rest => congrArg (List.cons true) (unA_app a rest)

theorem fields_run (xs : List (List Bool)) (q : List IIns) (k i c t : Nat)
    (hic : Nat.beq i c = false) (htc : Nat.beq t c = false) (hit : Nat.beq i t = false) (rest : List Bool) :
    forall (l : List Nat) (o : Nat) (pre : List Bool) (x : Nat -> List Bool), FieldsAt q o k i c t l.length ->
      nthS xs k = some (pre ++ unAs l rest) -> binV (x i) = pre.length -> x t = [] ->
      Exists fun N => Exists fun y => N + 6 * ones (y i) <= costF l + 6 * ones (x i) /\
        IRuns xs q N o x (o + 17 * l.length) y /\ binV (y i) = pre.length + lenF l /\
        y c = trs (sumA l) ++ x c /\ y t = [] /\
        forall r, Nat.beq r i = false -> Nat.beq r c = false -> Nat.beq r t = false -> y r = x r
  | [], o, pre, x, _, _, hx, ht => ⟨0, x, by rw [Nat.zero_add]; exact Nat.le_add_left _ _, ⟨rfl, fun _ => rfl⟩, hx, rfl, ht,
      fun _ _ _ _ => rfl⟩
  | a :: l, o, pre, x, hF, hk, hx, ht => by
    have h0 : FieldAt q o k i c t := hF 0 (Nat.succ_pos _)
    obtain ⟨N1, y1, b1, R1, i1, c1, t1, k1⟩ := field_run xs q o k i c t h0 hic htc hit pre (unAs l rest) a hk x hx ht
    have sp := unA_split pre (unAs l rest) a
    have hF' : FieldsAt q (o + 17) k i c t l.length := fun m hm => by
      have := hF (m + 1) (Nat.succ_lt_succ hm)
      rw [Nat.mul_succ, Nat.add_comm (17 * m) 17, ← Nat.add_assoc] at this
      exact this
    have hk' : nthS xs k = some ((pre ++ unA a []) ++ unAs l rest) := by rw [← sp.1]; exact hk
    obtain ⟨N2, y, b2, R2, i2, c2, t2, k2⟩ :=
      fields_run xs q k i c t hic htc hit rest l (o + 17) (pre ++ unA a []) y1 hF' hk' (by rw [i1, sp.2]) t1
    have eo : o + 17 + 17 * l.length = o + 17 * (a :: l).length := by
      show o + 17 + 17 * l.length = o + 17 * (l.length + 1)
      rw [Nat.mul_succ, Nat.add_assoc, Nat.add_comm 17]
    rw [eo] at R2
    refine ⟨N1 + N2, y, ?_, iruns_seq xs q _ _ o (o + 17) _ x y1 y R1 R2, ?_, ?_, t2, ?_⟩
    · have s := Nat.add_le_add b1 b2
      have e1 : N1 + 6 * ones (y1 i) + (N2 + 6 * ones (y i)) = N1 + N2 + 6 * ones (y i) + 6 * ones (y1 i) := by lib_nat
      have e2 : 12 * a + 10 + 6 * ones (x i) + (costF l + 6 * ones (y1 i)) =
          12 * a + 10 + costF l + 6 * ones (x i) + 6 * ones (y1 i) := by lib_nat
      rw [e1, e2] at s
      exact Found.Pnp834.le_cancel_r _ _ _ s
    · rw [i2, sp.2]
      show pre.length + a + 1 + lenF l = pre.length + (a + 1 + lenF l)
      rw [Nat.add_assoc, Nat.add_assoc, Nat.add_assoc a]
    · rw [c2, c1, ← Found.Owf140.app_assoc', trs_app]
      rfl
    · intro r ri rc rt
      rw [k2 r ri rc rt]
      exact k1 r ri rc rt

end Found.Pnp843

#print axioms Found.Pnp843.len_unA
#print axioms Found.Pnp843.unA_split
#print axioms Found.Pnp843.fields_run

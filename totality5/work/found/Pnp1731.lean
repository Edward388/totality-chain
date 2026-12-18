/-
  T330 piece 1731. found/Pnp1731 -- the cone list is increasing (route (a)-2, PNP_MAP note 91 progress
  380, completeness step H6x-2): coneF runs down the candidates rng (j + 1) = j, j - 1, ..., 0 and puts
  included blocks in front, so from an increasing list whose entries are at least n it gives an
  increasing list over rng n (coneF_inc), and the cone list is increasing (cone_inc). The item node list
  of the honest refutation is the cone list shifted down by one, predL (the entries are at least 1 when
  block 0 is on J): it has the same length, entry i plus one is entry i of the cone list (nth_predL),
  and it is increasing (inc_predL), the hypotheses IncL and nthN l i + 1 of the honest value pass.

  AllGe, coneF_inc, cone_inc, predL, len_predL, nth_predL, inc_predL.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1730
import found.Pnp1726

namespace Found.Pnp1731

set_option autoImplicit false

open Found.Pnp1223 (rng)
open Found.Pnp1281 (coneF coneL incl)
open Found.Pnp1726 (nthN IncL)

/-- Every entry is at least n. -/
def AllGe (n : Nat) : List Nat -> Prop
  | [] => True
  | a :: l => n <= a /\ AllGe n l

theorem inc_cons (n : Nat) : forall acc : List Nat, IncL acc -> AllGe (n + 1) acc -> IncL (n :: acc)
  | [], _, _ => trivial
  | _ :: _, hi, hg => ⟨hg.1, hi⟩

theorem ge_le (n : Nat) : forall acc : List Nat, AllGe (n + 1) acc -> AllGe n acc
  | [], _ => trivial
  | _ :: l, h => ⟨Nat.le_of_succ_le h.1, ge_le n l h.2⟩

theorem coneF_inc (pr : Nat -> List Nat) (J : Nat -> Bool) (j : Nat) :
    forall (n : Nat) (acc : List Nat), IncL acc -> AllGe n acc -> IncL (coneF pr J j acc (rng n))
  | 0, _, hi, _ => hi
  | n + 1, acc, hi, hg => by
    show IncL (coneF pr J j (match incl pr J j n acc with | true => n :: acc | false => acc) (rng n))
    cases incl pr J j n acc with
    | true => exact coneF_inc pr J j n (n :: acc) (inc_cons n acc hi hg) ⟨Nat.le_refl n, ge_le n acc hg⟩
    | false => exact coneF_inc pr J j n acc hi (ge_le n acc hg)

theorem cone_inc (pr : Nat -> List Nat) (J : Nat -> Bool) (j : Nat) : IncL (coneL pr J j) :=
  coneF_inc pr J j (j + 1) [] trivial trivial

/-- Every entry shifted down by one. -/
def predL : List Nat -> List Nat
  | [] => []
  | 0 :: l => 0 :: predL l
  | (w + 1) :: l => w :: predL l

/-- Every entry is positive. -/
def AllPos : List Nat -> Prop
  | [] => True
  | a :: l => 0 < a /\ AllPos l

theorem len_predL : forall l : List Nat, (predL l).length = l.length
  | [] => rfl
  | 0 :: l => congrArg Nat.succ (len_predL l)
  | (_ + 1) :: l => congrArg Nat.succ (len_predL l)

theorem nth_predL : forall (l : List Nat) (i : Nat), AllPos l -> i < l.length -> nthN (predL l) i + 1 = nthN l i
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | 0 :: _, _, hp, _ => absurd hp.1 (Nat.lt_irrefl 0)
  | (_ + 1) :: _, 0, _, _ => rfl
  | (_ + 1) :: l, i + 1, hp, h => nth_predL l i hp.2 (Nat.lt_of_succ_lt_succ h)

theorem inc_predL : forall l : List Nat, AllPos l -> IncL l -> IncL (predL l)
  | [], _, _ => trivial
  | 0 :: _, hp, _ => absurd hp.1 (Nat.lt_irrefl 0)
  | (_ + 1) :: [], _, _ => trivial
  | (_ + 1) :: 0 :: _, hp, _ => absurd hp.2.1 (Nat.lt_irrefl 0)
  | (_ + 1) :: (b + 1) :: l, hp, hi => ⟨Nat.lt_of_succ_lt_succ hi.1, inc_predL ((b + 1) :: l) hp.2 hi.2⟩

end Found.Pnp1731

#print axioms Found.Pnp1731.inc_cons
#print axioms Found.Pnp1731.ge_le
#print axioms Found.Pnp1731.coneF_inc
#print axioms Found.Pnp1731.cone_inc
#print axioms Found.Pnp1731.len_predL
#print axioms Found.Pnp1731.nth_predL
#print axioms Found.Pnp1731.inc_predL

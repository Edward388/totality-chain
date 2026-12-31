/-
  T330 piece 252. found/Pnp252 -- the initial coded state of the universal interpreter
  (route W, W3 step U3 (a)).

  The register machine convention (Pnp59.inpR) puts the input in register 13 and every other
  register empty. The list rs0 x m = 13 empty registers, x, m empty registers stands for it
  (nth_rs0), and its code is 1^26 ++ enc x (1^(2m)) (encR_rs0). A program whose jump targets
  are at most its length satisfies Pnp245.WF with R = |encP P|, since every register it names
  is shorter than its code; with m = |encP P| + 3 the initial state satisfies Pnp250.Inv.
    * emp, rs0, nth_rs0, encR_emp, encR_rs0;
    * TgtJ, WFJ, reg_lt, wf_of_wfj, inv0.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp251
import found.Pnp59
import lib.Semi

namespace Found.Pnp252

open Found.Pnp20 (Ins nthI selR)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Pnp238 (encI encP unC len_app')
open Found.Pnp239 (St nthR)
open Found.Pnp243 (encR)
open Found.Pnp245 (Tgt WF)
open Found.Pnp250 (Inv)

def emp : Nat -> List (List Bool)
  | 0 => []
  | n + 1 => [] :: emp n

def rs0 (x : List Bool) (m : Nat) : List (List Bool) := emp 13 ++ (x :: emp m)

theorem nth_emp : forall (m j : Nat), nthR (emp m) j = []
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | m + 1, j + 1 => nth_emp m j

theorem nth_gen (x : List Bool) (m : Nat) : forall (n i : Nat),
    nthR (emp n ++ (x :: emp m)) i = selR (Nat.beq i n) x []
  | 0, 0 => rfl
  | 0, j + 1 => nth_emp m j
  | _ + 1, 0 => rfl
  | n + 1, j + 1 => nth_gen x m n j

theorem nth_rs0 (x : List Bool) (m i : Nat) : nthR (rs0 x m) i = Found.Pnp59.inpR x i :=
  nth_gen x m 13 i

def twoT : Nat -> List Bool
  | 0 => []
  | n + 1 => true :: true :: twoT n

theorem encR_emp : forall (n : Nat) (rs : List (List Bool)), encR (emp n ++ rs) = twoT n ++ encR rs
  | 0, _ => rfl
  | n + 1, rs => congrArg (fun l => true :: true :: l) (encR_emp n rs)

theorem encR_emp0 : forall n : Nat, encR (emp n) = twoT n
  | 0 => rfl
  | n + 1 => congrArg (fun l => true :: true :: l) (encR_emp0 n)

theorem encR_rs0 (x : List Bool) (m : Nat) : encR (rs0 x m) = twoT 13 ++ enc x (twoT m) := by
  show encR (emp 13 ++ (x :: emp m)) = _
  rw [encR_emp]
  show twoT 13 ++ enc x (encR (emp m)) = _
  rw [encR_emp0]

theorem len_emp : forall n : Nat, (emp n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (len_emp n)

theorem lenA : forall (a b : List (List Bool)), (a ++ b).length = a.length + b.length
  | [], b => (Nat.zero_add _).symm
  | v :: a, b => by
    show (a ++ b).length + 1 = (a.length + 1) + b.length
    rw [lenA a b, Nat.succ_add]

theorem len_rs0 (x : List Bool) (m : Nat) : (rs0 x m).length = 13 + (m + 1) := by
  show (emp 13 ++ (x :: emp m)).length = _
  rw [lenA, len_emp]
  show 13 + ((emp m).length + 1) = _
  rw [len_emp]

theorem lt17 (a : Nat) : a < 13 + (a + 3 + 1) := by
  have e : 13 + (a + 3 + 1) = (a + 1) + 16 := by lib_nat
  rw [e]
  exact Nat.le_add_right _ _

/-- Jump targets at most B. -/
def TgtJ (B : Nat) : Ins -> Prop
  | .push _ _ => True
  | .pop _ e z o => e <= B /\ z <= B /\ o <= B
  | .jmp l => l <= B

def WFJ (P : List Ins) : Prop := forall pc i, nthI P pc = some i -> TgtJ P.length i

theorem unC_len (r : Nat) : r < (unC r).length := by
  show r < (tr r ++ [false]).length
  rw [len_app', Found.Pnp23.tr_len]
  exact Nat.lt_succ_self r

theorem nth_code : forall (P : List Ins) (pc : Nat) (i : Ins), nthI P pc = some i -> (encI i).length <= (encP P).length
  | [], _, _, h => by cases h
  | j :: P, 0, i, h => by
    cases h
    show (encI j).length <= (encI j ++ encP P).length
    rw [len_app']
    exact Nat.le_add_right _ _
  | j :: P, pc + 1, i, h => by
    refine Nat.le_trans (nth_code P pc i h) ?_
    show (encP P).length <= (encI j ++ encP P).length
    rw [len_app']
    exact Nat.le_add_left _ _

theorem le_app_l (a b : List Bool) : a.length <= (a ++ b).length := by
  rw [len_app']; exact Nat.le_add_right _ _

theorem le_app_r (a b : List Bool) : b.length <= (a ++ b).length := by
  rw [len_app']; exact Nat.le_add_left _ _

theorem wf_of_wfj (P : List Ins) (h : WFJ P) : WF P (encP P).length := by
  intro pc i hn
  have hc := nth_code P pc i hn
  have ht := h pc i hn
  cases i with
  | push r b =>
    show r < (encP P).length
    refine Nat.lt_of_lt_of_le (unC_len r) (Nat.le_trans ?_ hc)
    show (unC r).length <= (false :: false :: (unC r ++ [b])).length
    exact Nat.le_trans (le_app_l _ _) (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _))
  | pop r e z o =>
    refine And.intro ?_ ht
    refine Nat.lt_of_lt_of_le (unC_len r) (Nat.le_trans ?_ hc)
    show (unC r).length <= (false :: true :: (unC r ++ (unC e ++ (unC z ++ unC o)))).length
    exact Nat.le_trans (le_app_l _ _) (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _))
  | jmp l => exact ht

theorem inv0 (P : List Ins) (h : WFJ P) (x : List Bool) :
    Inv P (encP P).length (0, rs0 x ((encP P).length + 3)) := by
  have hl : (rs0 x ((encP P).length + 3)).length = 13 + ((encP P).length + 3 + 1) := len_rs0 x _
  have hlt : (encP P).length < (rs0 x ((encP P).length + 3)).length := by
    rw [hl]
    exact lt17 _
  exact And.intro (wf_of_wfj P h) (And.intro (Nat.le_of_lt hlt) (And.intro (Nat.zero_le _) hlt))

end Found.Pnp252

#print axioms Found.Pnp252.nth_emp
#print axioms Found.Pnp252.nth_gen
#print axioms Found.Pnp252.nth_rs0
#print axioms Found.Pnp252.encR_emp
#print axioms Found.Pnp252.encR_rs0
#print axioms Found.Pnp252.len_emp
#print axioms Found.Pnp252.encR_emp0
#print axioms Found.Pnp252.lenA
#print axioms Found.Pnp252.lt17
#print axioms Found.Pnp252.len_rs0
#print axioms Found.Pnp252.unC_len
#print axioms Found.Pnp252.nth_code
#print axioms Found.Pnp252.wf_of_wfj
#print axioms Found.Pnp252.inv0
#print axioms Found.Pnp252.le_app_l
#print axioms Found.Pnp252.le_app_r

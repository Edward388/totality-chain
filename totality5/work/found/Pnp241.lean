/-
  T330 piece 241. found/Pnp241 -- skipping one instruction code is computed (route W, W3 step
  U2 (b): the universal interpreter walks the program code to the instruction at pc).

    * selE, sel_le, sel_gt: the selection of Owf283.cf_selS gives X when x <= k and Y when k < x;
    * skipI, skip_enc: skipI (encI i ++ rest) = rest for every instruction i (Pnp238);
    * Code: the strings that begin with an instruction code;
    * cf_skip: skipI is computed on Code (Owf219.CompF), from the tag bits, Pnp240.cf_ru2,
      Owf275.cf_dp2/cf_tk2 and two selections.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp240

namespace Found.Pnp241

open Found.Pnp20 (Ins)
open Found.Pnp23 (tr)
open Found.Owf37 (tk dp)
open Found.Owf219 (CompF cf_ext cf_id cf_comp)
open Found.Owf222 (cf_nil)
open Found.Owf275 (cf_dp2 cf_tk2)
open Found.Owf274 (cf_one)
open Found.Owf283 (cf_selS)
open Found.Owf308 (lead cf_lead)
open Found.Pnp238 (readUn unC read_un encI app_assoc')
open Found.Pnp240 (dp0 cf_ru2)

theorem tk0 : forall l : List Bool, tk 0 l = []
  | [] => rfl
  | _ :: _ => rfl

theorem tk_self : forall l : List Bool, tk l.length l = l
  | [] => rfl
  | b :: l => congrArg (b :: ·) (tk_self l)

theorem dp_nil : forall n : Nat, dp n [] = []
  | 0 => rfl
  | _ + 1 => rfl

def selE (X Y : List Bool) (x k : Nat) : List Bool :=
  tk (X.length * (tk 1 (dp x (true :: tr k))).length) X ++ tk (Y.length * (tk 1 (dp k (tr x))).length) Y

theorem l1 : forall (x k : Nat), x <= k -> (tk 1 (dp x (true :: tr k))).length = 1
  | 0, k, _ => by show (true :: tk 0 (tr k)).length = 1; rw [tk0]; rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | x + 1, k + 1, h => l1 x k (Nat.le_of_succ_le_succ h)

theorem l2 : forall (k x : Nat), x <= k -> (tk 1 (dp k (tr x))).length = 0
  | 0, 0, _ => rfl
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | k + 1, 0, _ => by show (tk 1 (dp (k + 1) [])).length = 0; rw [dp_nil]; rfl
  | k + 1, x + 1, h => l2 k x (Nat.le_of_succ_le_succ h)

theorem l3 : forall (x k : Nat), k < x -> (tk 1 (dp x (true :: tr k))).length = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | x + 1, 0, _ => by show (tk 1 (dp x [])).length = 0; rw [dp_nil]; rfl
  | x + 1, k + 1, h => l3 x k (Nat.lt_of_succ_lt_succ h)

theorem l4 : forall (k x : Nat), k < x -> (tk 1 (dp k (tr x))).length = 1
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, x + 1, _ => by show (true :: tk 0 (tr x)).length = 1; rw [tk0]; rfl
  | k + 1, x + 1, h => l4 k x (Nat.lt_of_succ_lt_succ h)

theorem sel_le (X Y : List Bool) (x k : Nat) (h : x <= k) : selE X Y x k = X := by
  show tk (X.length * (tk 1 (dp x (true :: tr k))).length) X ++ tk (Y.length * (tk 1 (dp k (tr x))).length) Y = X
  rw [l1 x k h, l2 k x h, Nat.mul_one, Nat.mul_zero, tk_self, tk0]
  exact Found.Owf125.app_nil' X

theorem sel_gt (X Y : List Bool) (x k : Nat) (h : k < x) : selE X Y x k = Y := by
  show tk (X.length * (tk 1 (dp x (true :: tr k))).length) X ++ tk (Y.length * (tk 1 (dp k (tr x))).length) Y = Y
  rw [l3 x k h, l4 k x h, Nat.mul_one, Nat.mul_zero, tk_self, tk0]
  rfl

def skipI : List Bool -> List Bool
  | [] => []
  | [_] => []
  | false :: false :: l => dp 1 (readUn l).2
  | false :: true :: l => (readUn (readUn (readUn (readUn l).2).2).2).2
  | true :: false :: l => (readUn l).2
  | true :: true :: l => true :: true :: l

theorem skip_enc (i : Ins) (rest : List Bool) : skipI (encI i ++ rest) = rest := by
  cases i with
  | push r b =>
    show dp 1 (readUn ((unC r ++ [b]) ++ rest)).2 = rest
    rw [app_assoc', read_un]
    exact dp0 rest
  | pop r e z o =>
    show (readUn (readUn (readUn (readUn ((unC r ++ (unC e ++ (unC z ++ unC o))) ++ rest)).2).2).2).2 = rest
    rw [app_assoc', app_assoc', app_assoc', read_un, read_un, read_un, read_un]
  | jmp l =>
    show (readUn (unC l ++ rest)).2 = rest
    rw [read_un]

def Code (z : List Bool) : Prop := Exists fun i : Ins => Exists fun rest => z = encI i ++ rest

def wF (z : List Bool) : List Bool := dp 1 (dp 1 z)
def aF (z : List Bool) : List Bool := (readUn (wF z)).2
def bF (z : List Bool) : List Bool := dp 1 (readUn (wF z)).2
def r4 (y : List Bool) : List Bool := (readUn (readUn (readUn (readUn y).2).2).2).2
def cF (z : List Bool) : List Bool := r4 (wF z)
def bitA (z : List Bool) : Nat := lead (tk 1 z)
def bitB (z : List Bool) : Nat := lead (tk 1 (dp 1 z))

theorem skip_sel (z : List Bool) (hz : Code z) :
    skipI z = selE (selE (bF z) (cF z) (bitB z) 0) (aF z) (bitA z) 0 := by
  have ⟨i, rest, he⟩ := hz
  rw [he]
  cases i with
  | push r b =>
    have hb : bitB (encI (Ins.push r b) ++ rest) = 0 := rfl
    have ha : bitA (encI (Ins.push r b) ++ rest) = 0 := rfl
    rw [hb, ha, sel_le _ _ 0 0 (Nat.le_refl 0), sel_le _ _ 0 0 (Nat.le_refl 0)]
    show dp 1 (readUn ((unC r ++ [b]) ++ rest)).2 = dp 1 (readUn (dp 0 ((unC r ++ [b]) ++ rest))).2
    rw [dp0]
  | pop r e z o =>
    have hb : bitB (encI (Ins.pop r e z o) ++ rest) = 1 := by
      show lead (true :: tk 0 _) = 1
      rw [tk0]; rfl
    have ha : bitA (encI (Ins.pop r e z o) ++ rest) = 0 := rfl
    rw [hb, ha, sel_gt _ _ 1 0 (Nat.lt_succ_self 0), sel_le _ _ 0 0 (Nat.le_refl 0)]
    show r4 ((unC r ++ (unC e ++ (unC z ++ unC o))) ++ rest) = r4 (dp 0 ((unC r ++ (unC e ++ (unC z ++ unC o))) ++ rest))
    rw [dp0]
  | jmp l =>
    have ha : bitA (encI (Ins.jmp l) ++ rest) = 1 := by
      show lead (true :: tk 0 _) = 1
      rw [tk0]; rfl
    rw [ha, sel_gt _ _ 1 0 (Nat.lt_succ_self 0)]
    show (readUn (unC l ++ rest)).2 = (readUn (dp 0 (unC l ++ rest))).2
    rw [dp0]

theorem cf_r4 : CompF (fun _ => True) r4 := by
  have c1 := cf_ru2 (fun _ => True)
  have c2 := cf_comp (fun _ => True) (fun _ => True) _ _ c1 c1 (fun _ _ => True.intro)
  have c3 := cf_comp (fun _ => True) (fun _ => True) _ _ c2 c1 (fun _ _ => True.intro)
  exact cf_comp (fun _ => True) (fun _ => True) (fun z => (readUn (readUn (readUn z).2).2).2) (fun y => (readUn y).2)
    c3 c1 (fun _ _ => True.intro)

theorem cf_skip : CompF Code skipI := by
  have c1 : CompF Code (fun z => dp 1 z) :=
    cf_dp2 Code (fun _ => tr 1) (fun z => z) (cf_one Code) (cf_id Code) (fun _ => 1) (fun _ _ => rfl)
  have cW : CompF Code wF :=
    cf_dp2 Code (fun _ => tr 1) (fun z => dp 1 z) (cf_one Code) c1 (fun _ => 1) (fun _ _ => rfl)
  have cA : CompF Code aF := cf_comp Code (fun _ => True) wF _ cW (cf_ru2 _) (fun _ _ => True.intro)
  have cB : CompF Code bF := cf_dp2 Code (fun _ => tr 1) aF (cf_one Code) cA (fun _ => 1) (fun _ _ => rfl)
  have cC : CompF Code cF := cf_comp Code (fun _ => True) wF r4 cW cf_r4 (fun _ _ => True.intro)
  have t1 : CompF Code (fun z => tk 1 z) :=
    cf_tk2 Code (fun _ => tr 1) (fun z => z) (cf_one Code) (cf_id Code) (fun _ => 1) (fun _ _ => rfl)
  have t2 : CompF Code (fun z => tk 1 (dp 1 z)) :=
    cf_tk2 Code (fun _ => tr 1) (fun z => dp 1 z) (cf_one Code) c1 (fun _ => 1) (fun _ _ => rfl)
  have cbA : CompF Code (fun z => tr (bitA z)) :=
    cf_comp Code (fun _ => True) _ (fun y => tr (lead y)) t1 (cf_lead _) (fun _ _ => True.intro)
  have cbB : CompF Code (fun z => tr (bitB z)) :=
    cf_comp Code (fun _ => True) _ (fun y => tr (lead y)) t2 (cf_lead _) (fun _ _ => True.intro)
  have c0 : CompF Code (fun _ => tr 0) := cf_nil Code
  have inner : CompF Code (fun z => selE (bF z) (cF z) (bitB z) 0) :=
    cf_selS Code bF cF bitB (fun _ => 0) cB cC cbB c0
  have outer : CompF Code (fun z => selE (selE (bF z) (cF z) (bitB z) 0) (aF z) (bitA z) 0) :=
    cf_selS Code (fun z => selE (bF z) (cF z) (bitB z) 0) aF bitA (fun _ => 0) inner cA cbA c0
  exact cf_ext Code _ skipI outer (fun z hz => skip_sel z hz)

end Found.Pnp241

#print axioms Found.Pnp241.sel_le
#print axioms Found.Pnp241.sel_gt
#print axioms Found.Pnp241.skip_enc
#print axioms Found.Pnp241.skip_sel
#print axioms Found.Pnp241.cf_r4
#print axioms Found.Pnp241.cf_skip
#print axioms Found.Pnp241.tk0
#print axioms Found.Pnp241.tk_self
#print axioms Found.Pnp241.dp_nil
#print axioms Found.Pnp241.l1
#print axioms Found.Pnp241.l2
#print axioms Found.Pnp241.l3
#print axioms Found.Pnp241.l4

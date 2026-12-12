/-
  T330 piece 941. found/Pnp941 -- a three-way branch on the first bit, computed (route (a)-3, CVP
  in P_RM, step 6: the next-state map of Pnp932 is a tree of branches on the first bit of a
  string, with the empty string as a third case; this branch is a computed map).

  br3 l X Y Z is Z when l is empty, X when l starts with false and Y when l starts with true. If
  l, X, Y, Z are computed on P, so is the branch (cf_br3); it is built from two selections of
  Owf283 on the length and the value of the first bit (br3_sel).
    * br3; br3_sel, cf_br3.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf283
import found.Owf308

namespace Found.Pnp941

open Found.Pnp23 (tr)
open Found.Owf37 (tk dp)
open Found.Owf219 (CompF cf_ext cf_comp)
open Found.Owf222 (cf_nil cf_len)
open Found.Owf274 (cf_one)
open Found.Owf275 (cf_tk2)
open Found.Owf283 (cf_selS selS_val)
open Found.Owf308 (lead cf_lead)

def br3 (l X Y Z : List Bool) : List Bool :=
  match l with
  | [] => Z
  | false :: _ => X
  | true :: _ => Y

def selV (x k : Nat) (X Y : List Bool) : List Bool :=
  tk (X.length * (tk 1 (dp x (true :: tr k))).length) X ++ tk (Y.length * (tk 1 (dp k (tr x))).length) Y

theorem br3_sel (l X Y Z : List Bool) :
    br3 l X Y Z = selV (tk 1 l).length 0 Z (selV (lead (tk 1 l)) 0 X Y) := by
  show br3 l X Y Z = selV (tk 1 l).length 0 Z
    (tk (X.length * (tk 1 (dp (lead (tk 1 l)) (true :: tr 0))).length) X ++
      tk (Y.length * (tk 1 (dp 0 (tr (lead (tk 1 l))))).length) Y)
  rw [selS_val (lead (tk 1 l)) 0 X Y]
  show br3 l X Y Z = tk (Z.length * (tk 1 (dp (tk 1 l).length (true :: tr 0))).length) Z ++
    tk ((match Nat.ble (lead (tk 1 l)) 0 with | true => X | false => Y).length *
      (tk 1 (dp 0 (tr (tk 1 l).length))).length) (match Nat.ble (lead (tk 1 l)) 0 with | true => X | false => Y)
  rw [selS_val]
  cases l with
  | nil => rfl
  | cons a r =>
    cases a with
    | false => rfl
    | true => rfl

theorem cf_br3 (P : List Bool -> Prop) (l X Y Z : List Bool -> List Bool) (cl : CompF P l) (cX : CompF P X)
    (cY : CompF P Y) (cZ : CompF P Z) : CompF P (fun z => br3 (l z) (X z) (Y z) (Z z)) := by
  have c1 : CompF P (fun z => tk 1 (l z)) := cf_tk2 P (fun _ => tr 1) l (cf_one P) cl (fun _ => 1) (fun _ _ => rfl)
  have cLd : CompF P (fun z => tr (lead (tk 1 (l z)))) :=
    cf_comp P (fun _ => True) _ (fun y => tr (lead y)) c1 (cf_lead _) (fun _ _ => True.intro)
  have cLn : CompF P (fun z => tr (tk 1 (l z)).length) :=
    cf_comp P (fun _ => True) _ (fun y => tr y.length) c1 (cf_len _) (fun _ _ => True.intro)
  have c0 : CompF P (fun _ => tr 0) := cf_nil P
  have cI := cf_selS P X Y (fun z => lead (tk 1 (l z))) (fun _ => 0) cX cY cLd c0
  have cO := cf_selS P Z _ (fun z => (tk 1 (l z)).length) (fun _ => 0) cZ cI cLn c0
  exact cf_ext P _ _ cO (fun z _ => br3_sel (l z) (X z) (Y z) (Z z))

end Found.Pnp941

#print axioms Found.Pnp941.br3_sel
#print axioms Found.Pnp941.cf_br3

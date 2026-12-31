/-
  T330 piece 272. found/Pnp272 -- binary decrement and the left neighbour of a cell (route W,
  step W2: the succinct tableau is computed from short indices).

  The complement cmpl q = xorL q 1^|q| has val (cmpl q) + val q + 1 = 2^|q|, so the decrement
  decB q = cmpl (inc (cmpl q)) sends binB L (i + 1) to binB L i when i + 1 < 2^L. The left
  neighbour leftIdx W j (W when j = 0, j - 1 otherwise) is then computed in L-bit binary by a
  zero test (Owf310.cf_eq2 against zs L) and a selection; cmpl is the XOR stage Owf238.xorP.
    * cmpl, cmpl_len, cmpl_val, decB, decB_len, dec_binB;
    * zero_test, leftB, leftB_val, cf_cmpl, cf_decB, cf_leftB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp271

namespace Found.Pnp272

open Found.Pnp9 (pow2 leftIdx)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf147 (tr_len)
open Found.Owf219 (CompF cf_comp cf_ext)
open Found.Owf222 (cf_len)
open Found.Owf274 (cf_one cf_cons2)
open Found.Owf283 (cf_selS)
open Found.Owf295 (val)
open Found.Owf305 (bitv)
open Found.Owf308 (lead inc cf_inc inc_len val_inc binB binB_len binB_val)
open Found.Owf19 (xorL)
open Found.Owf1 (beqL)
open Found.Pnp241 (selE sel_le sel_gt)
open Found.Pnp265 (val_lt)
open Found.Pnp271 (cf_const)

def cmpl (q : List Bool) : List Bool := xorL q (tr q.length)

theorem cmpl_cons (b : Bool) (q : List Bool) : cmpl (b :: q) = (!b) :: cmpl q := by
  cases b <;> rfl

theorem cmpl_len : forall q : List Bool, (cmpl q).length = q.length
  | [] => rfl
  | b :: q => by
    rw [cmpl_cons]
    exact congrArg Nat.succ (cmpl_len q)

theorem e_true (A B P : Nat) (h : A + B + 1 = P) : (A + A) + (B + B + 1) + 1 = P + P := by
  rw [<- h]
  lib_nat

theorem e_false (A B P : Nat) (h : A + B + 1 = P) : (A + A + 1) + (B + B) + 1 = P + P := by
  rw [<- h]
  lib_nat

theorem cmpl_val : forall q : List Bool, val (cmpl q) + val q + 1 = pow2 q.length
  | [] => rfl
  | true :: q => by
    rw [cmpl_cons]
    exact e_true _ _ _ (cmpl_val q)
  | false :: q => by
    rw [cmpl_cons]
    exact e_false _ _ _ (cmpl_val q)

def decB (q : List Bool) : List Bool := cmpl (inc (cmpl q))

theorem decB_len (q : List Bool) : (decB q).length = q.length := by
  unfold decB
  rw [cmpl_len, inc_len, cmpl_len]

theorem e_dec (a c i : Nat) : c + (a + 1) + 1 = c + (a + 2) /\ a + (i + 1) + 1 = i + (a + 2) := by
  constructor <;> lib_nat

theorem dec_binB (L i : Nat) (h : i + 2 <= pow2 L) : decB (binB L (i + 1)) = binB L i := by
  let q := binB L (i + 1)
  have hq : q.length = L := binB_len L (i + 1)
  have hv : val q = i + 1 := binB_val L (i + 1) h
  have h1 := cmpl_val q
  rw [hv, hq] at h1
  have hl1 : (cmpl q).length = L := (cmpl_len q).trans hq
  have hinc : val (inc (cmpl q)) = val (cmpl q) + 1 := by
    refine val_inc (cmpl q) ?_
    rw [hl1, <- h1]
    exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le i))) _
  have h2 := cmpl_val (inc (cmpl q))
  rw [hinc, inc_len, hl1] at h2
  have ⟨e1, e2⟩ := e_dec (val (cmpl q)) (val (cmpl (inc (cmpl q)))) i
  have e : val (cmpl (inc (cmpl q))) + (val (cmpl q) + 2) = i + (val (cmpl q) + 2) :=
    e1.symm.trans (h2.trans (h1.symm.trans e2))
  have hc : val (cmpl (inc (cmpl q))) = i :=
    Nat.le_antisymm (Found.Owf117.cancel_r _ _ _ (Nat.le_of_eq e)) (Found.Owf117.cancel_r _ _ _ (Nat.le_of_eq e.symm))
  refine Found.Owf296.val_inj (decB q) (binB L i) ((decB_len q).trans (hq.trans (binB_len L i).symm)) ?_
  show val (cmpl (inc (cmpl q))) = val (binB L i)
  rw [hc, binB_val L i (Nat.le_of_succ_le h)]

theorem zero_test (L : Nat) : forall j : Nat, j + 1 <= pow2 L -> lead [beqL (binB L j) (Found.Owf20.zs L)] =
    bitv (Nat.beq j 0)
  | 0, _ => by
    show lead [beqL (Found.Owf20.zs L) (Found.Owf20.zs L)] = 1
    rw [Found.Owf2.beqL_refl]
    rfl
  | i + 1, h => by
    cases hb : beqL (binB L (i + 1)) (Found.Owf20.zs L) with
    | false => rfl
    | true =>
      have e := Found.Owf2.beqL_eq _ _ hb
      have v := binB_val L (i + 1) h
      rw [e, Found.Owf308.zs_val] at v
      cases v

/-- The left neighbour in L-bit binary. -/
def leftB (L : Nat) (Wb Jb : List Bool) : List Bool :=
  selE Wb (decB Jb) 1 (lead [beqL Jb (Found.Owf20.zs L)])

theorem leftB_val (L W j : Nat) (hj : j + 1 <= pow2 L) :
    leftB L (binB L W) (binB L j) = binB L (leftIdx W j) := by
  unfold leftB
  rw [zero_test L j hj]
  cases j with
  | zero => exact sel_le _ _ 1 1 (Nat.le_refl 1)
  | succ i =>
    show selE (binB L W) (decB (binB L (i + 1))) 1 0 = binB L i
    rw [sel_gt _ _ 1 0 (Nat.lt_succ_self 0)]
    exact dec_binB L i hj

theorem cf_cmpl (P : List Bool -> Prop) (h : List Bool -> List Bool) (c : CompF P h) :
    CompF P (fun z => cmpl (h z)) := by
  have cT : CompF P (fun z => tr (h z).length) :=
    cf_comp P (fun _ => True) h (fun y => tr y.length) c (cf_len _) (fun _ _ => True.intro)
  exact cf_ext P _ _ (cf_comp P Found.Owf238.QX (fun z => enc (tr (h z).length) (enc (h z) []))
      Found.Owf238.xorP (cf_cons2 P _ _ cT (cf_cons2 P _ _ c (Found.Owf222.cf_nil P))) Found.Owf238.cf_xorP
      (fun z _ => Exists.intro _ (Exists.intro _ (And.intro rfl (tr_len _)))))
    (fun z _ => (Found.Owf238.xorP_val (tr (h z).length) (h z) (tr_len _)).symm)

theorem cf_decB (P : List Bool -> Prop) (h : List Bool -> List Bool) (c : CompF P h) :
    CompF P (fun z => decB (h z)) :=
  cf_cmpl P _ (cf_comp P (fun _ => True) _ inc (cf_cmpl P h c) (cf_inc _) (fun _ _ => True.intro))

theorem cf_leftB (L : Nat) (P : List Bool -> Prop) (Wf Jf : List Bool -> List Bool) (cw : CompF P Wf)
    (cj : CompF P Jf) : CompF P (fun z => leftB L (Wf z) (Jf z)) := by
  have cB : CompF P (fun z => tr (bitv (beqL (Jf z) (Found.Owf20.zs L)))) :=
    Found.Owf310.cf_eq2 P Jf (fun _ => Found.Owf20.zs L) cj (cf_const P _)
  have cL : CompF P (fun z => tr (lead [beqL (Jf z) (Found.Owf20.zs L)])) :=
    cf_ext P _ _ cB (fun z _ => by
      cases beqL (Jf z) (Found.Owf20.zs L) <;> rfl)
  exact cf_selS P Wf (fun z => decB (Jf z)) (fun _ => 1) (fun z => lead [beqL (Jf z) (Found.Owf20.zs L)])
    cw (cf_decB P Jf cj) (cf_one P) cL

end Found.Pnp272

#print axioms Found.Pnp272.cmpl_len
#print axioms Found.Pnp272.cmpl_val
#print axioms Found.Pnp272.decB_len
#print axioms Found.Pnp272.dec_binB
#print axioms Found.Pnp272.zero_test
#print axioms Found.Pnp272.leftB_val
#print axioms Found.Pnp272.cf_cmpl
#print axioms Found.Pnp272.cf_decB
#print axioms Found.Pnp272.cf_leftB
#print axioms Found.Pnp272.cmpl_cons
#print axioms Found.Pnp272.e_true
#print axioms Found.Pnp272.e_false
#print axioms Found.Pnp272.e_dec

/-
  T330 piece 271. found/Pnp271 -- looking up the local rule in a constant table (route W,
  step W2: the succinct tableau is computed from short indices).

  For a local rule d : List Bool -> Nat -> Bool with k output bits on n3-bit neighbourhoods, the
  table tblT lists the rows d (binB n3 i) 0, ..., d (binB n3 i) (k - 1) for i < 2^n3. Entry
  k * val p + b is d p b when |p| = n3 and b < k (binB_of: binB n3 (val p) = p). Every constant
  list is computed, the binary value is computed in unary (Owf305.cf_val, with the constant
  padding 1^(2^n3)), so the bit [d p b] is computed from p and 1^b.
    * rowT, tblT, row_len, add_rc, row_look, tbl_look, look_val;
    * cf_const, cf_look.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp270

namespace Found.Pnp271

open Found.Pnp9 (pow2)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf37 (tk dp)
open Found.Owf147 (tr_len)
open Found.Owf219 (CompF fE_enc cf_comp cf_ext)
open Found.Owf222 (cf_nil)
open Found.Owf274 (cf_one cf_cons2 cf_app2 cf_mul2)
open Found.Owf275 (cf_tk2 cf_dp2)
open Found.Owf295 (val)
open Found.Owf308 (binB)
open Found.Pnp240 (dp0)
open Found.Pnp241 (tk0)
open Found.Pnp253 (trk)
open Found.Pnp265 (val_lt binB_of)
open Found.Pnp266 (cf_false dp_appk)
open Found.Pnp267 (cf_add)

section
variable (d : List Bool -> Nat -> Bool) (n3 k : Nat)

def rowT (q : List Bool) : Nat -> Nat -> List Bool
  | _, 0 => []
  | b0, m + 1 => d q b0 :: rowT q (b0 + 1) m

def tblT : Nat -> Nat -> List Bool
  | _, 0 => []
  | i0, m + 1 => rowT d (binB n3 i0) 0 k ++ tblT (i0 + 1) m

theorem row_len (q : List Bool) : forall b0 m, (rowT d q b0 m).length = m
  | _, 0 => rfl
  | b0, m + 1 => congrArg Nat.succ (row_len q (b0 + 1) m)

theorem add_rc (a c : Nat) : forall b : Nat, (a + c) + b = (a + b) + c
  | 0 => rfl
  | b + 1 => by
    show ((a + c) + b) + 1 = (a + b + 1) + c
    rw [add_rc a c b, Nat.succ_add]

theorem row_look (q rest : List Bool) : forall (b b0 m : Nat), b < m ->
    tk 1 (dp b (rowT d q b0 m ++ rest)) = [d q (b0 + b)]
  | _, _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, b0, m + 1, _ => by
    show tk 1 (dp 0 (d q b0 :: (rowT d q (b0 + 1) m ++ rest))) = [d q b0]
    rw [dp0]
    show d q b0 :: tk 0 (rowT d q (b0 + 1) m ++ rest) = [d q b0]
    rw [tk0]
  | b + 1, b0, m + 1, h => by
    show tk 1 (dp b (rowT d q (b0 + 1) m ++ rest)) = [d q (b0 + (b + 1))]
    rw [row_look q rest b (b0 + 1) m (Nat.lt_of_succ_lt_succ h), Found.Owf255.add_succ_r b0 b]

theorem tbl_look (b : Nat) (hb : b < k) : forall (i i0 m : Nat), i < m ->
    tk 1 (dp (k * i + b) (tblT d n3 k i0 m)) = [d (binB n3 (i0 + i)) b]
  | _, _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, i0, m + 1, _ => by
    show tk 1 (dp (0 + b) (rowT d (binB n3 i0) 0 k ++ tblT d n3 k (i0 + 1) m)) = [d (binB n3 i0) b]
    rw [Nat.zero_add, row_look d (binB n3 i0) _ b 0 k hb, Nat.zero_add]
  | i + 1, i0, m + 1, h => by
    show tk 1 (dp ((k * i + k) + b) (rowT d (binB n3 i0) 0 k ++ tblT d n3 k (i0 + 1) m)) = _
    have e : (k * i + k) + b = (k * i + b) + (rowT d (binB n3 i0) 0 k).length := by
      rw [row_len, add_rc]
    rw [e, dp_appk, tbl_look b hb i (i0 + 1) m (Nat.lt_of_succ_lt_succ h), Found.Owf255.add_succ_r i0 i]

theorem look_val (p : List Bool) (hp : p.length = n3) (b : Nat) (hb : b < k) :
    tk 1 (dp (k * val p + b) (tblT d n3 k 0 (pow2 n3))) = [d p b] := by
  have hv : val p < pow2 n3 := by rw [<- hp]; exact val_lt p
  rw [tbl_look d n3 k b hb (val p) 0 (pow2 n3) hv, Nat.zero_add, binB_of n3 p hp]

end

theorem cf_const (P : List Bool -> Prop) : forall l : List Bool, CompF P (fun _ => l)
  | [] => cf_nil P
  | true :: l => cf_ext P _ _ (cf_app2 P _ _ (cf_one P) (cf_const P l)) (fun _ _ => rfl)
  | false :: l => cf_ext P _ _ (cf_app2 P _ _ (cf_false P) (cf_const P l)) (fun _ _ => rfl)

/-- The table bit is computed from p (of length n3) and 1^b. -/
theorem cf_look (d : List Bool -> Nat -> Bool) (n3 k : Nat) (P : List Bool -> Prop) (pF : List Bool -> List Bool)
    (bF : List Bool -> Nat) (cp : CompF P pF) (cb : CompF P (fun z => tr (bF z)))
    (hp : forall z, P z -> (pF z).length = n3) :
    CompF P (fun z => tk 1 (dp (k * val (pF z) + bF z) (tblT d n3 k 0 (pow2 n3)))) := by
  have cQ : CompF P (fun z => enc (pF z) (tr (pow2 n3))) := cf_cons2 P _ _ cp (trk P (pow2 n3))
  have cV : CompF P (fun z => tr (val (pF z))) :=
    cf_ext P _ _ (cf_comp P Found.Owf305.IsQ _ (fun w => tr (val (Found.Owf219.fE w))) cQ Found.Owf305.cf_val
      (fun z hz => Exists.intro (pF z) (by rw [hp z hz])))
      (fun z _ => by rw [fE_enc])
  have cM : CompF P (fun z => tr (k * val (pF z))) :=
    cf_mul2 P _ _ cV (trk P k) (fun z => val (pF z)) (fun _ => k) (fun _ _ => rfl) (fun _ _ => rfl)
  have cI : CompF P (fun z => tr (k * val (pF z) + bF z)) := cf_add P _ bF cM cb
  have cD : CompF P (fun z => dp (k * val (pF z) + bF z) (tblT d n3 k 0 (pow2 n3))) :=
    cf_dp2 P _ _ cI (cf_const P _) (fun z => k * val (pF z) + bF z) (fun _ _ => rfl)
  exact cf_tk2 P (fun _ => tr 1) _ (cf_one P) cD (fun _ => 1) (fun _ _ => rfl)

end Found.Pnp271

#print axioms Found.Pnp271.row_len
#print axioms Found.Pnp271.add_rc
#print axioms Found.Pnp271.row_look
#print axioms Found.Pnp271.tbl_look
#print axioms Found.Pnp271.look_val
#print axioms Found.Pnp271.cf_const
#print axioms Found.Pnp271.cf_look

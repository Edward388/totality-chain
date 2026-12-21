/-
  T330 piece 2193. found/Pnp2193 -- the advice check of the advice-bit checker is computed (4th cell, hNo
  step H8: agreeB A bs z of totality4 lib/acc/AccLBitAdv: bit k of the advice bs equals bit A_k of z).

  agreeB is a copy. agL counts the agreeing advice pairs; agreeB A bs z is agL A bs z = |A| (agree_agL).
  When |A| <= |bs| the count is the index sum over k < |A| of eqb (bitAt bs k) (bitAt z A_k) (agL_idx),
  where A_k is read from the list region encL A r of the input at field k+1 (rd_encL). The place bit hG
  reads A_k, bs and z from its context (cf_hG, hG_val), so agC, the check written with the index sum,
  is computed on every input (cf_agC), and agC = agreeB A bs z on encoded lists (agC_val).
    * agreeB, agL, getN, encL, beq_self, beq_lt, agL_le, agree_agL, agL_idx, rd_encL, cxG, hG, cf_hG, hG_val,
      agC, cf_agC, agC_val.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2192
import lib.Semi

namespace Found.Pnp2193

set_option autoImplicit false

open Found.Pnp3 (PE pe)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf37 (tk dp)
open Found.Owf219 (CompF cf_comp cf_ext cf_id cf_mono)
open Found.Owf308 (lead)
open Found.Pnp261 (fET fET_enc)
open Found.Pnp2181 (sEkT fldT cf_fldT cf_sEkT fldT_enc0 fldT_encS sEkT_encS)
open Found.Pnp2186 (len_fldT)
open Found.Pnp2188 (dotB cf_dotB)
open Found.Pnp2191 (sumB cf_sumB)
open Found.Pnp2192 (eqb eqbB bitAt bit_tk eqb_dot lead_eq enc_app)
open Found.Pnp241 (selE sel_le sel_gt)

def agreeB : List Nat -> List Bool -> List Bool -> Bool
  | [], _, _ => true
  | _ :: _, [], _ => false
  | i :: A, b :: bs, z => eqbB b (bitAt z i) && agreeB A bs z

def agL : List Nat -> List Bool -> List Bool -> Nat
  | [], _, _ => 0
  | _ :: _, [], _ => 0
  | i :: A, b :: bs, z => eqb b (bitAt z i) + agL A bs z

def getN : List Nat -> Nat -> Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, k + 1 => getN l k

def encL : List Nat -> List Bool -> List Bool
  | [], r => r
  | a :: A, r => enc (tr a) (encL A r)

theorem beq_self : forall n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self n

theorem beq_lt : forall (s n : Nat), s < n -> Nat.beq s n = false
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | s + 1, n + 1, h => beq_lt s n (Nat.lt_of_succ_lt_succ h)

theorem eqb_le (a b : Bool) : eqb a b <= 1 := by
  cases a <;> cases b <;> first | exact Nat.le_refl _ | exact Nat.zero_le _

theorem agL_le : forall (A : List Nat) (bs z : List Bool), agL A bs z <= A.length
  | [], _, _ => Nat.le_refl _
  | _ :: _, [], _ => Nat.zero_le _
  | i :: A, b :: bs, z => by
    show eqb b (bitAt z i) + agL A bs z <= A.length + 1
    rw [Nat.add_comm]
    exact Nat.add_le_add (agL_le A bs z) (eqb_le _ _)

theorem agL_le' : forall (A : List Nat) (bs z : List Bool), agL A bs z <= bs.length
  | [], _, _ => Nat.zero_le _
  | _ :: _, [], _ => Nat.le_refl _
  | i :: A, b :: bs, z => by
    show eqb b (bitAt z i) + agL A bs z <= bs.length + 1
    rw [Nat.add_comm]
    exact Nat.add_le_add (agL_le' A bs z) (eqb_le _ _)

theorem agree_agL : forall (A : List Nat) (bs z : List Bool), agreeB A bs z = Nat.beq (agL A bs z) A.length
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | i :: A, b :: bs, z => by
    show (eqbB b (bitAt z i) && agreeB A bs z) = Nat.beq (eqb b (bitAt z i) + agL A bs z) (A.length + 1)
    rw [agree_agL A bs z]
    cases b <;> cases bitAt z i
    · show (true && _) = Nat.beq (1 + agL A bs z) (A.length + 1)
      rw [Nat.add_comm]
      rfl
    · show (false && _) = Nat.beq (0 + agL A bs z) (A.length + 1)
      rw [Nat.zero_add, beq_lt _ _ (Nat.lt_succ_of_le (agL_le A bs z))]
      rfl
    · show (false && _) = Nat.beq (0 + agL A bs z) (A.length + 1)
      rw [Nat.zero_add, beq_lt _ _ (Nat.lt_succ_of_le (agL_le A bs z))]
      rfl
    · show (true && _) = Nat.beq (1 + agL A bs z) (A.length + 1)
      rw [Nat.add_comm]
      rfl

/-- The index sum of the agreeing pairs, from place s on. -/
def idx (A : List Nat) (bs z : List Bool) (s : Nat) : Nat -> Nat
  | 0 => 0
  | L + 1 => eqb (bitAt bs s) (bitAt z (getN A s)) + idx A bs z (s + 1) L

theorem idx_shift (a : Nat) (A : List Nat) (b : Bool) (bs z : List Bool) : forall (L s : Nat),
    idx (a :: A) (b :: bs) z (s + 1) L = idx A bs z s L
  | 0, _ => rfl
  | L + 1, s => by
    show eqb (bitAt bs s) (bitAt z (getN A s)) + idx (a :: A) (b :: bs) z (s + 1 + 1) L = _
    rw [idx_shift a A b bs z L (s + 1)]
    rfl

theorem agL_idx : forall (A : List Nat) (bs z : List Bool), A.length <= bs.length -> agL A bs z = idx A bs z 0 A.length
  | [], _, _, _ => rfl
  | _ :: _, [], _, h => absurd h (Nat.not_succ_le_zero _)
  | i :: A, b :: bs, z, h => by
    show eqb b (bitAt z i) + agL A bs z = eqb b (bitAt z i) + idx (i :: A) (b :: bs) z 1 A.length
    rw [idx_shift, agL_idx A bs z (Nat.le_of_succ_le_succ h)]

theorem rd_encL : forall (A : List Nat) (r : List Bool) (k : Nat), k < A.length -> fET (sEkT k (encL A r)) = tr (getN A k)
  | [], _, _, h => absurd h (Nat.not_succ_le_zero _)
  | a :: _, r, 0, _ => fET_enc _ _
  | a :: A, r, k + 1, h => by
    show fET (sEkT k (Found.Pnp2181.sET (enc (tr a) (encL A r)))) = tr (getN A k)
    rw [Found.Pnp2181.sET_enc]
    exact rd_encL A r k (Nat.lt_of_succ_lt_succ h)

/-- The context of the place bit: enc aR (enc bs (enc z tl)), aR the list region after its count. -/
def cxG (aR bs z tl : List Bool) : List Bool := enc aR (enc bs (enc z tl))

def coreG (y : List Bool) : List Bool :=
  [eqbB (bitAt (fldT 2 y) (fldT 0 y).length) (bitAt (fldT 3 y) (fET (sEkT (fldT 0 y).length (fldT 1 y))).length)]

def hG (y : List Bool) : List Bool := coreG y

theorem cf_hG : CompF (fun _ => True) hG := by
  let R : List Bool -> Prop := fun _ => True
  have cfl : forall k, CompF R (fun y => fldT k y) := fun k => cf_fldT k
  have cnl : forall k, CompF R (fun y => tr (fldT k y).length) := fun k => Found.Pnp1023.cf_lenOf R _ (cfl k)
  have cF : CompF R (fun _ => [false]) :=
    cf_ext R _ _ (cf_comp R (fun _ => True) _ Found.Owf308.inc (Found.Owf274.cf_one R) (Found.Owf308.cf_inc _)
      (fun _ _ => True.intro)) (fun _ _ => rfl)
  have cbit : forall (L : List Bool -> List Bool) (I : List Bool -> Nat), CompF R L -> CompF R (fun y => tr (I y)) ->
      CompF R (fun y => [bitAt (L y) (I y)]) := fun L I cL cI => by
    have cD : CompF R (fun y => dp (I y) (L y)) := Found.Owf275.cf_dp2 R _ _ cI cL I (fun _ _ => rfl)
    have cT := Found.Owf275.cf_tk2 R (fun _ => tr 1) _ (Found.Owf274.cf_one R) (Found.Owf274.cf_app2 R _ _ cD cF)
      (fun _ => 1) (fun _ _ => rfl)
    exact cf_ext R _ _ cT (fun y _ => (bit_tk (L y) (I y)).symm)
  have cAk : CompF R (fun y => fET (sEkT (fldT 0 y).length (fldT 1 y))) :=
    Found.Pnp2182.cf_fldV R (fun y => fldT 1 y) _ (fun y => (fldT 0 y).length) (cfl 1) (cnl 0) (fun _ _ => rfl) .x
      (fun y _ => len_fldT 1 y)
  have c1 := cbit (fun y => fldT 2 y) (fun y => (fldT 0 y).length) (cfl 2) (cnl 0)
  have c2 := cbit (fun y => fldT 3 y) (fun y => (fET (sEkT (fldT 0 y).length (fldT 1 y))).length) (cfl 3)
    (Found.Pnp1023.cf_lenOf R _ cAk)
  have c22 : CompF R (fun _ => tr 2) := Found.Pnp2183.cf_trC R 2
  have cAB := Found.Owf274.cf_app2 R _ _ c1 c2
  have cX := cf_dotB R _ (fun _ => tr 2) cAB c22 (.c 4) (fun _ _ => Nat.le_refl 4)
  have cTX := Found.Owf274.cf_app2 R _ _ (Found.Owf274.cf_one R) cX
  have cO := cf_dotB R _ (fun _ => tr 2) cTX c22 (.c 4) (fun _ _ => Nat.le_refl 4)
  exact cf_ext R _ _ cO (fun y _ => by unfold hG coreG; rw [eqb_dot]; rfl)

theorem hG_val (A : List Nat) (r bs z : List Bool) (k : Nat) (hk : k < A.length) :
    lead (hG (enc (tr k) (cxG (encL A r) bs z []))) = eqb (bitAt bs k) (bitAt z (getN A k)) := by
  have f0 : fldT 0 (enc (tr k) (cxG (encL A r) bs z [])) = tr k := fldT_enc0 _ _
  have f1 : fldT 1 (enc (tr k) (cxG (encL A r) bs z [])) = encL A r := by unfold cxG; rw [fldT_encS, fldT_enc0]
  have f2 : fldT 2 (enc (tr k) (cxG (encL A r) bs z [])) = bs := by unfold cxG; rw [fldT_encS, fldT_encS, fldT_enc0]
  have f3 : fldT 3 (enc (tr k) (cxG (encL A r) bs z [])) = z := by
    unfold cxG; rw [fldT_encS, fldT_encS, fldT_encS, fldT_enc0]
  unfold hG coreG
  rw [f0, f1, f2, f3, Found.Owf147.tr_len, rd_encL A r k hk, Found.Owf147.tr_len]
  exact lead_eq _ _

theorem sum_idx (A : List Nat) (r bs z : List Bool) : forall (L s : Nat), s + L <= A.length ->
    sumB hG (cxG (encL A r) bs z []) s L = idx A bs z s L
  | 0, _, _ => rfl
  | L + 1, s, h => by
    show lead (hG (enc (tr s) (cxG (encL A r) bs z []))) + sumB hG (cxG (encL A r) bs z []) (s + 1) L =
      eqb (bitAt bs s) (bitAt z (getN A s)) + idx A bs z (s + 1) L
    have hs : s < A.length := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos L)) h
    have h' : s + 1 + L <= A.length := by
      have e : s + 1 + L = s + (L + 1) := by lib_nat
      rw [e]
      exact h
    rw [hG_val A r bs z s hs, sum_idx A r bs z L (s + 1) h']

/-- The advice check on strings: n pairs, advice bits bs, witness z. -/
def agC (aR bs z : List Bool) (n : Nat) : Bool :=
  Nat.ble n bs.length && Nat.beq (sumB hG (cxG aR bs z []) 0 n) n

theorem agC_val (A : List Nat) (r bs z : List Bool) :
    agC (encL A r) bs z A.length = agreeB A bs z := by
  unfold agC
  cases hb : Nat.ble A.length bs.length with
  | true =>
    have hle : A.length <= bs.length := Nat.le_of_ble_eq_true hb
    rw [sum_idx A r bs z A.length 0 (Nat.le_of_eq (Nat.zero_add _)), agree_agL, agL_idx A bs z hle]
    rfl
  | false =>
    show false = agreeB A bs z
    have hlt : bs.length < A.length := Nat.gt_of_not_le (fun h => by rw [Nat.ble_eq_true_of_le h] at hb; exact Bool.noConfusion hb)
    rw [agree_agL]
    rw [beq_lt _ _ (Nat.lt_of_le_of_lt (agL_le' A bs z) hlt)]

theorem cf_agC (R : List Bool -> Prop) (aR bs z : List Bool -> List Bool) (n : List Bool -> Nat)
    (ca : CompF R aR) (cb : CompF R bs) (cz : CompF R z) (cn : CompF R (fun u => tr (n u))) (P : PE)
    (hb : forall u, R u -> n u + (cxG (aR u) (bs u) (z u) []).length <= pe P u.length) :
    CompF R (fun u => [agC (aR u) (bs u) (z u) (n u)]) := by
  have cC : CompF R (fun u => cxG (aR u) (bs u) (z u) []) :=
    Found.Owf274.cf_cons2 _ _ _ ca (Found.Owf274.cf_cons2 _ _ _ cb (Found.Owf274.cf_cons2 _ _ _ cz (Found.Owf222.cf_nil R)))
  have cS := cf_sumB R hG cf_hG (fun _ => Nat.le_refl 1) _ n cC cn P hb
  have cT : CompF R (fun _ => [true]) := Found.Owf274.cf_one R
  have cF : CompF R (fun _ => [false]) :=
    cf_ext R _ _ (cf_comp R (fun _ => True) _ Found.Owf308.inc (Found.Owf274.cf_one R) (Found.Owf308.cf_inc _)
      (fun _ _ => True.intro)) (fun _ _ => rfl)
  have cE := Found.Owf283.cf_selS R _ _ n (fun u => sumB hG (cxG (aR u) (bs u) (z u) []) 0 (n u)) cT cF cn cS
  have cE' : CompF R (fun u => selE [true] [false] (n u) (sumB hG (cxG (aR u) (bs u) (z u) []) 0 (n u))) := cE
  have cbl : CompF R (fun u => tr (bs u).length) := Found.Pnp1023.cf_lenOf R bs cb
  have cO := Found.Owf283.cf_selS R _ _ n (fun u => (bs u).length) cE' cF cn cbl
  refine cf_ext R _ _ cO (fun u _ => ?_)
  show [agC (aR u) (bs u) (z u) (n u)] = selE (selE [true] [false] (n u) (sumB hG (cxG (aR u) (bs u) (z u) []) 0 (n u)))
    [false] (n u) (bs u).length
  unfold agC
  have hsle : sumB hG (cxG (aR u) (bs u) (z u) []) 0 (n u) <= n u :=
    Found.Pnp2191.sum_le hG (fun _ => Nat.le_refl 1) _ (n u) 0
  cases Nat.decLe (n u) (bs u).length with
  | isTrue h1 =>
    rw [sel_le _ _ _ _ h1, Nat.ble_eq_true_of_le h1]
    cases Nat.decLe (n u) (sumB hG (cxG (aR u) (bs u) (z u) []) 0 (n u)) with
    | isTrue h2 =>
      rw [sel_le _ _ _ _ h2, Nat.le_antisymm hsle h2, beq_self]
      rfl
    | isFalse h2 =>
      rw [sel_gt _ _ _ _ (Nat.lt_of_not_le h2), beq_lt _ _ (Nat.lt_of_not_le h2)]
      rfl
  | isFalse h1 =>
    rw [sel_gt _ _ _ _ (Nat.lt_of_not_le h1)]
    have hb' : Nat.ble (n u) (bs u).length = false := by
      cases hh : Nat.ble (n u) (bs u).length with
      | true => exact absurd (Nat.le_of_ble_eq_true hh) h1
      | false => rfl
    rw [hb']
    rfl

end Found.Pnp2193

#print axioms Found.Pnp2193.agreeB
#print axioms Found.Pnp2193.agL
#print axioms Found.Pnp2193.getN
#print axioms Found.Pnp2193.encL
#print axioms Found.Pnp2193.beq_self
#print axioms Found.Pnp2193.beq_lt
#print axioms Found.Pnp2193.eqb_le
#print axioms Found.Pnp2193.agL_le
#print axioms Found.Pnp2193.agL_le'
#print axioms Found.Pnp2193.agree_agL
#print axioms Found.Pnp2193.idx
#print axioms Found.Pnp2193.idx_shift
#print axioms Found.Pnp2193.agL_idx
#print axioms Found.Pnp2193.rd_encL
#print axioms Found.Pnp2193.cxG
#print axioms Found.Pnp2193.coreG
#print axioms Found.Pnp2193.hG
#print axioms Found.Pnp2193.cf_hG
#print axioms Found.Pnp2193.hG_val
#print axioms Found.Pnp2193.sum_idx
#print axioms Found.Pnp2193.agC
#print axioms Found.Pnp2193.agC_val
#print axioms Found.Pnp2193.cf_agC

/-
  T330 piece 2195. found/Pnp2195 -- the place value of the index bits, cut at the witness length, is
  computed (4th cell, hNo step H9: the bit language reads bit valM jb of the witness).

  bv and valM are copies of totality4 lib/acc/AccLBridge (most significant bit first). hC c x l is
  Horner's rule with each partial value cut at c; it is the cut value of x 2^|l| + valM l (hC_val), so
  hC c 0 jb = capN c (valM jb). Cutting at |w| does not change the bit read (bit_cap). The Horner step on
  enc (tr x) (enc l (tr c)) is computed (gH_val, cf_gH), so the cut value is computed (cf_hC).
    * bv, valM, hC, cap_mul, hC_val, bitAt_ge, bit_cap, gH, gH_val, iterH, cf_gH, cf_hC.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2194
import lib.Semi

namespace Found.Pnp2195

set_option autoImplicit false

open Found.Pnp3 (PE pe)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf37 (tk dp)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF cf_comp cf_ext cf_id cf_mono)
open Found.Owf308 (lead cf_lead)
open Found.Pnp2181 (sEkT fldT cf_fldT cf_sEkT fldT_enc0 fldT_encS sEkT_encS)
open Found.Pnp2192 (bitAt)
open Found.Pnp2194 (capN cap_le cap_ge tk_tr_le tk_tr_ge cap_le_c one_le_pow pow_succ')

def bv (b : Bool) : Nat := match b with
  | true => 1
  | false => 0

def valM : List Bool -> Nat
  | [] => 0
  | b :: l => bv b * 2 ^ l.length + valM l

def hC (c : Nat) : Nat -> List Bool -> Nat
  | x, [] => x
  | x, b :: l => hC c (capN c (x + x + bv b)) l

theorem cap_mul (c y p r : Nat) (hp : 1 <= p) : capN c (capN c y * p + r) = capN c (y * p + r) := by
  cases Nat.decLe y c with
  | isTrue h => rw [cap_le c y h]
  | isFalse h =>
    have hy : c <= y := Nat.le_of_lt (Nat.lt_of_not_le h)
    rw [cap_ge c y hy]
    have h1 : c <= c * p + r := Nat.le_trans (Nat.le_trans (Nat.le_of_eq (Nat.mul_one c).symm) (Nat.mul_le_mul_left c hp))
      (Nat.le_add_right _ _)
    have h2 : c <= y * p + r := Nat.le_trans (Nat.le_trans hy (Nat.le_trans (Nat.le_of_eq (Nat.mul_one y).symm)
      (Nat.mul_le_mul_left y hp))) (Nat.le_add_right _ _)
    rw [cap_ge c _ h1, cap_ge c _ h2]

theorem hC_val (c : Nat) : forall (l : List Bool) (x : Nat), x <= c -> hC c x l = capN c (x * 2 ^ l.length + valM l)
  | [], x, h => by
    show x = capN c (x * 1 + 0)
    rw [Nat.mul_one, Nat.add_zero, cap_le c x h]
  | b :: l, x, _ => by
    show hC c (capN c (x + x + bv b)) l = capN c (x * 2 ^ (l.length + 1) + (bv b * 2 ^ l.length + valM l))
    rw [hC_val c l _ (cap_le_c c _), cap_mul c _ _ _ (one_le_pow _), pow_succ']
    have e : (x + x + bv b) * 2 ^ l.length + valM l = x * (2 ^ l.length + 2 ^ l.length) + (bv b * 2 ^ l.length + valM l) := by
      lib_nat
    rw [e]

theorem bitAt_ge : forall (w : List Bool) (k : Nat), w.length <= k -> bitAt w k = false
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: w, k + 1, h => bitAt_ge w k (Nat.le_of_succ_le_succ h)

theorem bit_cap (w : List Bool) (v : Nat) : bitAt w (capN w.length v) = bitAt w v := by
  cases Nat.decLe v w.length with
  | isTrue h => rw [cap_le _ v h]
  | isFalse h =>
    have hv : w.length <= v := Nat.le_of_lt (Nat.lt_of_not_le h)
    rw [cap_ge _ v hv, bitAt_ge w _ (Nat.le_refl _), bitAt_ge w v hv]

/-- One Horner step on enc (tr x) (enc l (tr c)). -/
def gH (s : List Bool) : List Bool :=
  enc (tk (sEkT 2 s).length (fldT 0 s ++ fldT 0 s ++ tr (lead (tk 1 (fldT 1 s))))) (enc (dp 1 (fldT 1 s)) (sEkT 2 s))

theorem lead_tk (b : Bool) (l : List Bool) : lead (tk 1 (b :: l)) = bv b := by
  rw [Found.Pnp2188.tk1c]
  cases b <;> rfl

theorem gH_val (x c : Nat) (b : Bool) (l : List Bool) :
    gH (enc (tr x) (enc (b :: l) (tr c))) = enc (tr (capN c (x + x + bv b))) (enc l (tr c)) := by
  unfold gH capN
  rw [fldT_enc0, fldT_encS, fldT_enc0, sEkT_encS, sEkT_encS]
  show enc (tk (tr c).length (tr x ++ tr x ++ tr (lead (tk 1 (b :: l))))) (enc (dp 1 (b :: l)) (tr c)) = _
  rw [Found.Owf147.tr_len, lead_tk, Found.Pnp2188.dp1c, Found.Pnp258.tr_add, Found.Pnp258.tr_add]
  cases Nat.decLe (x + x + bv b) c with
  | isTrue h => rw [tk_tr_le c _ h, Found.Owf147.tr_len]
  | isFalse h => rw [tk_tr_ge c _ (Nat.le_of_lt (Nat.lt_of_not_le h)), Found.Owf147.tr_len]

theorem iterH (c : Nat) : forall (l : List Bool) (x : Nat),
    fldT 0 (iterL gH l.length (enc (tr x) (enc l (tr c)))) = tr (hC c x l)
  | [], x => fldT_enc0 _ _
  | b :: l, x => by
    show fldT 0 (iterL gH l.length (gH (enc (tr x) (enc (b :: l) (tr c))))) = _
    rw [gH_val]
    exact iterH c l _

theorem inv_H (c : Nat) : forall (i : Nat) (l : List Bool) (x : Nat), x <= c -> Exists fun x' => Exists fun l' =>
    iterL gH i (enc (tr x) (enc l (tr c))) = enc (tr x') (enc l' (tr c)) /\ x' <= c /\ l'.length <= l.length
  | 0, l, x, h => Exists.intro x (Exists.intro l (And.intro rfl (And.intro h (Nat.le_refl _))))
  | i + 1, [], x, h => by
    have e : gH (enc (tr x) (enc [] (tr c))) = enc (tr (capN c (x + x + 0))) (enc [] (tr c)) := by
      unfold gH capN
      rw [fldT_enc0, fldT_encS, fldT_enc0, sEkT_encS, sEkT_encS]
      show enc (tk (tr c).length (tr x ++ tr x ++ tr 0)) (enc [] (tr c)) = _
      rw [Found.Owf147.tr_len, Found.Pnp258.tr_add, Found.Pnp258.tr_add]
      cases Nat.decLe (x + x + 0) c with
      | isTrue h' => rw [tk_tr_le c _ h', Found.Owf147.tr_len]
      | isFalse h' => rw [tk_tr_ge c _ (Nat.le_of_lt (Nat.lt_of_not_le h')), Found.Owf147.tr_len]
    show Exists fun x' => Exists fun l' => iterL gH i (gH (enc (tr x) (enc [] (tr c)))) = _ /\ _
    rw [e]
    exact inv_H c i [] _ (cap_le_c c _)
  | i + 1, b :: l, x, _ => by
    show Exists fun x' => Exists fun l' => iterL gH i (gH (enc (tr x) (enc (b :: l) (tr c)))) = _ /\ _
    rw [gH_val]
    have ⟨x', l', h1, h2, h3⟩ := inv_H c i l (capN c (x + x + bv b)) (cap_le_c c _)
    exact Exists.intro x' (Exists.intro l' (And.intro h1 (And.intro h2 (Nat.le_trans h3 (Nat.le_succ _)))))

theorem cf_gH : CompF (fun _ => True) gH := by
  have c0 := cf_fldT 0
  have c1 := cf_fldT 1
  have c2 := cf_sEkT 2
  have one := Found.Owf274.cf_one (fun _ => True)
  have cT1 : CompF (fun _ => True) (fun s => tk 1 (fldT 1 s)) :=
    Found.Owf275.cf_tk2 _ (fun _ => tr 1) _ one c1 (fun _ => 1) (fun _ _ => rfl)
  have cL : CompF (fun _ => True) (fun s => tr (lead (tk 1 (fldT 1 s)))) :=
    cf_comp _ (fun _ => True) _ (fun w => tr (lead w)) cT1 (cf_lead _) (fun _ _ => True.intro)
  have cA := Found.Owf274.cf_app2 _ _ _ (Found.Owf274.cf_app2 _ _ _ c0 c0) cL
  have cN : CompF (fun _ => True) (fun s => tr (sEkT 2 s).length) := Found.Pnp1023.cf_lenOf _ _ c2
  have cT := Found.Owf275.cf_tk2 (fun _ => True) _ _ cN cA (fun s => (sEkT 2 s).length) (fun _ _ => rfl)
  have cD : CompF (fun _ => True) (fun s => dp 1 (fldT 1 s)) :=
    Found.Owf275.cf_dp2 _ (fun _ => tr 1) _ one c1 (fun _ => 1) (fun _ _ => rfl)
  exact Found.Owf274.cf_cons2 _ _ _ cT (Found.Owf274.cf_cons2 _ _ _ cD c2)

theorem cf_hC (R : List Bool -> Prop) (cf : List Bool -> Nat) (lf : List Bool -> List Bool)
    (cc : CompF R (fun z => tr (cf z))) (cl : CompF R lf) (P : PE)
    (hb : forall z, R z -> cf z + (lf z).length <= pe P z.length) :
    CompF R (fun z => tr (hC (cf z) 0 (lf z))) := by
  have cX : CompF R (fun z => enc (tr 0) (enc (lf z) (tr (cf z)))) :=
    Found.Owf274.cf_cons2 _ _ _ (Found.Owf222.cf_nil R) (Found.Owf274.cf_cons2 _ _ _ cl cc)
  have cJ : CompF R (fun z => tr (lf z).length) := Found.Pnp1023.cf_lenOf R lf cl
  have cI := Found.Owf229.cf_iterG R (fun _ => True) gH _ (fun z => tr (lf z).length) (fun z => (lf z).length) cf_gH cX cJ
    (fun _ _ => rfl) (.add (.mul (.c 3) P) (.c 4)) (fun z hz i _ => by
      have ⟨x', l', h1, h2, h3⟩ := inv_H (cf z) i (lf z) 0 (Nat.zero_le _)
      refine And.intro True.intro ?_
      rw [h1, Found.Owf140.enc_len, Found.Owf140.enc_len, Found.Owf147.tr_len, Found.Owf147.tr_len]
      have hP := hb z hz
      have s1 : x' + x' + 2 + (l'.length + l'.length + 2 + cf z) <= cf z + cf z + 2 + ((lf z).length + (lf z).length + 2 + cf z) :=
        Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add h2 h2) 2)
          (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add h3 h3) 2) _)
      have e : cf z + cf z + 2 + ((lf z).length + (lf z).length + 2 + cf z) + (lf z).length = 3 * (cf z + (lf z).length) + 4 := by
        lib_nat
      have s2 : cf z + cf z + 2 + ((lf z).length + (lf z).length + 2 + cf z) <= 3 * (cf z + (lf z).length) + 4 := by
        rw [<- e]
        exact Nat.le_add_right _ _
      exact Nat.le_trans s1 (Nat.le_trans s2 (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hP) 4)))
  have cF := cf_comp R (fun _ => True) _ (fldT 0) cI (cf_fldT 0) (fun _ _ => True.intro)
  exact cf_ext R _ _ cF (fun z _ => by rw [iterH])

theorem hC_zero (c : Nat) (l : List Bool) : hC c 0 l = capN c (valM l) := by
  rw [hC_val c l 0 (Nat.zero_le _), Nat.zero_mul, Nat.zero_add]

end Found.Pnp2195

#print axioms Found.Pnp2195.bv
#print axioms Found.Pnp2195.valM
#print axioms Found.Pnp2195.hC
#print axioms Found.Pnp2195.cap_mul
#print axioms Found.Pnp2195.hC_val
#print axioms Found.Pnp2195.bitAt_ge
#print axioms Found.Pnp2195.bit_cap
#print axioms Found.Pnp2195.gH
#print axioms Found.Pnp2195.lead_tk
#print axioms Found.Pnp2195.gH_val
#print axioms Found.Pnp2195.iterH
#print axioms Found.Pnp2195.inv_H
#print axioms Found.Pnp2195.cf_gH
#print axioms Found.Pnp2195.cf_hC
#print axioms Found.Pnp2195.hC_zero

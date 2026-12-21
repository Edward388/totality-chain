/-
  T330 piece 2188. found/Pnp2188 -- the parity dot product of two bit lists is computed (4th cell, hNo
  step H5: dotB of the advice-bit checker, a copy of totality4 lib/acc/AccEwParity.dotB).

  The step gD on states enc (tr k) (enc a b) adds mD a b (1 when both lists start with true, else 0) to
  the unary count and drops one bit of each list (gD_val); |a| steps give the count cntD a b (iterD).
  Every state keeps count + |a| and |b| bounded (inv_D), so the count is computed (cf_cntD). The parity
  of a unary count is iterL inc k [false] = [par k] (par_iter), and dotB a b = par (cntD a b) (dot_par),
  so [dotB a b] is computed (cf_dotB).
    * dotB, par, mD, cntD, gD, tk1c, gD_val, m_le, dp1_le, inv_D, iterD, cf_gD, cf_cntD, par_iter, cf_par,
      cnt_nil, dot_par, cf_dotB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2187
import lib.Semi

namespace Found.Pnp2188

set_option autoImplicit false

open Found.Pnp3 (PE pe)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf37 (tk dp)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF cf_comp cf_ext cf_id cf_mono)
open Found.Owf308 (lead cf_lead inc cf_inc)
open Found.Pnp2181 (sEkT fldT cf_fldT cf_sEkT)
open Found.Pnp2185 (rd0 rd1 rd2)

def dotB : List Bool -> List Bool -> Bool
  | [], _ => false
  | _ :: _, [] => false
  | a :: as, b :: ys => xor (a && b) (dotB as ys)

def par : Nat -> Bool
  | 0 => false
  | n + 1 => !par n

def mD (a b : List Bool) : Nat := lead (tk 1 b) * lead (tk 1 a)

def cntD : List Bool -> List Bool -> Nat
  | [], _ => 0
  | x :: xs, b => mD (x :: xs) b + cntD xs (dp 1 b)

def gD (s : List Bool) : List Bool :=
  enc (fldT 0 s ++ tr (lead (tk 1 (sEkT 2 s)) * lead (tk 1 (fldT 1 s)))) (enc (dp 1 (fldT 1 s)) (dp 1 (sEkT 2 s)))

theorem tk1c (y : Bool) (ys : List Bool) : tk 1 (y :: ys) = [y] := by
  cases ys with
  | nil => rfl
  | cons _ _ => rfl

theorem dp1c (y : Bool) (ys : List Bool) : dp 1 (y :: ys) = ys := Found.Pnp240.dp0 ys

theorem gD_val (k : Nat) (a b : List Bool) : gD (enc (tr k) (enc a b)) = enc (tr (k + mD a b)) (enc (dp 1 a) (dp 1 b)) := by
  unfold gD
  rw [rd0, rd1, rd2, Found.Pnp258.tr_add]
  rfl

theorem m_le : forall (a b : List Bool), mD a b + (dp 1 a).length <= a.length
  | [], _ => Nat.le_refl _
  | false :: xs, b => by
    unfold mD
    rw [tk1c, dp1c]
    show lead (tk 1 b) * 0 + xs.length <= xs.length + 1
    rw [Nat.mul_zero, Nat.zero_add]
    exact Nat.le_succ _
  | true :: xs, [] => by
    unfold mD
    rw [dp1c]
    show 0 * lead (tk 1 (true :: xs)) + xs.length <= xs.length + 1
    rw [Nat.zero_mul, Nat.zero_add]
    exact Nat.le_succ _
  | true :: xs, y :: ys => by
    unfold mD
    rw [tk1c, tk1c, dp1c]
    cases y with
    | false =>
      show 0 * 1 + xs.length <= xs.length + 1
      rw [Nat.zero_mul, Nat.zero_add]
      exact Nat.le_succ _
    | true =>
      show 1 * 1 + xs.length <= xs.length + 1
      exact Nat.le_of_eq (Nat.add_comm 1 xs.length)

theorem dp1_le : forall b : List Bool, (dp 1 b).length <= b.length
  | [] => Nat.le_refl _
  | y :: ys => by rw [dp1c]; exact Nat.le_succ _

theorem inv_D : forall (i k : Nat) (a b : List Bool), Exists fun k' => Exists fun a' => Exists fun b' =>
    iterL gD i (enc (tr k) (enc a b)) = enc (tr k') (enc a' b') /\ k' + a'.length <= k + a.length /\ b'.length <= b.length
  | 0, k, a, b => Exists.intro k (Exists.intro a (Exists.intro b (And.intro rfl (And.intro (Nat.le_refl _) (Nat.le_refl _)))))
  | i + 1, k, a, b => by
    show Exists fun k' => Exists fun a' => Exists fun b' => iterL gD i (gD (enc (tr k) (enc a b))) = _ /\ _
    rw [gD_val]
    have ⟨k', a', b', h1, h2, h3⟩ := inv_D i (k + mD a b) (dp 1 a) (dp 1 b)
    refine Exists.intro k' (Exists.intro a' (Exists.intro b' (And.intro h1 (And.intro ?_ (Nat.le_trans h3 (dp1_le b))))))
    refine Nat.le_trans h2 ?_
    have e : k + mD a b + (dp 1 a).length = k + (mD a b + (dp 1 a).length) := by lib_nat
    rw [e]
    exact Nat.add_le_add_left (m_le a b) k

theorem iterD : forall (a b : List Bool) (k : Nat),
    fldT 0 (iterL gD a.length (enc (tr k) (enc a b))) = tr (k + cntD a b)
  | [], b, k => rd0 _ _ _
  | x :: xs, b, k => by
    show fldT 0 (iterL gD xs.length (gD (enc (tr k) (enc (x :: xs) b)))) = _
    rw [gD_val, dp1c, iterD xs (dp 1 b) (k + mD (x :: xs) b)]
    have e : k + mD (x :: xs) b + cntD xs (dp 1 b) = k + (mD (x :: xs) b + cntD xs (dp 1 b)) := by lib_nat
    rw [e]
    rfl

theorem cf_gD : CompF (fun _ => True) gD := by
  have c0 := cf_fldT 0
  have c1 := cf_fldT 1
  have c2 := cf_sEkT 2
  have one := Found.Owf274.cf_one (fun _ => True)
  have cTa : CompF (fun _ => True) (fun s => tk 1 (fldT 1 s)) :=
    Found.Owf275.cf_tk2 _ (fun _ => tr 1) _ one c1 (fun _ => 1) (fun _ _ => rfl)
  have cTb : CompF (fun _ => True) (fun s => tk 1 (sEkT 2 s)) :=
    Found.Owf275.cf_tk2 _ (fun _ => tr 1) _ one c2 (fun _ => 1) (fun _ _ => rfl)
  have cLa : CompF (fun _ => True) (fun s => tr (lead (tk 1 (fldT 1 s)))) :=
    cf_comp _ (fun _ => True) _ (fun w => tr (lead w)) cTa (cf_lead _) (fun _ _ => True.intro)
  have cLb : CompF (fun _ => True) (fun s => tr (lead (tk 1 (sEkT 2 s)))) :=
    cf_comp _ (fun _ => True) _ (fun w => tr (lead w)) cTb (cf_lead _) (fun _ _ => True.intro)
  have cM := Found.Owf274.cf_mul2 (fun _ => True) _ _ cLa cLb (fun s => lead (tk 1 (fldT 1 s)))
    (fun s => lead (tk 1 (sEkT 2 s))) (fun _ _ => rfl) (fun _ _ => rfl)
  have cDa : CompF (fun _ => True) (fun s => dp 1 (fldT 1 s)) :=
    Found.Owf275.cf_dp2 _ (fun _ => tr 1) _ one c1 (fun _ => 1) (fun _ _ => rfl)
  have cDb : CompF (fun _ => True) (fun s => dp 1 (sEkT 2 s)) :=
    Found.Owf275.cf_dp2 _ (fun _ => tr 1) _ one c2 (fun _ => 1) (fun _ _ => rfl)
  exact Found.Owf274.cf_cons2 _ _ _ (Found.Owf274.cf_app2 _ _ _ c0 cM) (Found.Owf274.cf_cons2 _ _ _ cDa cDb)

theorem cf_cntD (R : List Bool -> Prop) (af bf : List Bool -> List Bool) (ca : CompF R af) (cb : CompF R bf) (B : PE)
    (hb : forall z, R z -> (af z).length + (bf z).length <= pe B z.length) :
    CompF R (fun z => tr (cntD (af z) (bf z))) := by
  have cX : CompF R (fun z => enc (tr 0) (enc (af z) (bf z))) :=
    Found.Owf274.cf_cons2 _ _ _ (Found.Owf222.cf_nil R) (Found.Owf274.cf_cons2 _ _ _ ca cb)
  have cJ : CompF R (fun z => tr (af z).length) := Found.Pnp1023.cf_lenOf R af ca
  have cI := Found.Owf229.cf_iterG R (fun _ => True) gD (fun z => enc (tr 0) (enc (af z) (bf z)))
    (fun z => tr (af z).length) (fun z => (af z).length) cf_gD cX cJ (fun _ _ => rfl)
    (.add (.mul (.c 2) B) (.c 4)) (fun z hz i _ => by
      have ⟨k', a', b', h1, h2, h3⟩ := inv_D i 0 (af z) (bf z)
      refine And.intro True.intro ?_
      rw [h1, Found.Owf140.enc_len, Found.Owf140.enc_len, Found.Owf147.tr_len]
      have hP := hb z hz
      have e1 : k' + k' + 2 + (a'.length + a'.length + 2 + b'.length) = (k' + a'.length) + (k' + a'.length) + b'.length + 4 := by
        lib_nat
      rw [e1]
      have s1 : (k' + a'.length) + (k' + a'.length) + b'.length <= (af z).length + (af z).length + (bf z).length := by
        rw [Nat.zero_add] at h2
        exact Nat.add_le_add (Nat.add_le_add h2 h2) h3
      have s2 : (af z).length + (af z).length + (bf z).length <= 2 * pe B z.length := by
        have e2 : 2 * ((af z).length + (bf z).length) = (af z).length + (af z).length + (bf z).length + (bf z).length := by
          lib_nat
        exact Nat.le_trans (Nat.le_add_right _ (bf z).length) (Nat.le_trans (Nat.le_of_eq e2.symm) (Nat.mul_le_mul_left 2 hP))
      exact Nat.add_le_add_right (Nat.le_trans s1 s2) 4)
  have cF := cf_comp R (fun _ => True) _ (fldT 0) cI (cf_fldT 0) (fun _ _ => True.intro)
  exact cf_ext R _ _ cF (fun z _ => by rw [iterD, Nat.zero_add])

theorem par_iter : forall k : Nat, iterL inc k [false] = [par k]
  | 0 => rfl
  | k + 1 => by
    rw [Found.Pnp2187.iter_succ', par_iter k]
    show inc [par k] = [!par k]
    cases par k with
    | false => rfl
    | true => rfl

theorem cf_par (R : List Bool -> Prop) (kf : List Bool -> Nat) (ck : CompF R (fun z => tr (kf z))) :
    CompF R (fun z => [par (kf z)]) := by
  have c0 : CompF R (fun _ => [false]) :=
    cf_ext R _ _ (cf_comp R (fun _ => True) _ inc (Found.Owf274.cf_one R) (cf_inc _) (fun _ _ => True.intro)) (fun _ _ => rfl)
  have cI := Found.Owf229.cf_iterG R (fun _ => True) inc (fun _ => [false]) (fun z => tr (kf z)) kf (cf_inc _) c0 ck
    (fun _ _ => rfl) (.c 1) (fun z _ i _ => And.intro True.intro (by rw [Found.Pnp303.iter_len]; exact Nat.le_refl 1))
  exact cf_ext R _ _ cI (fun z _ => (par_iter (kf z)).symm)

theorem cnt_nil : forall a : List Bool, cntD a [] = 0
  | [] => rfl
  | x :: xs => by
    show 0 * lead (tk 1 (x :: xs)) + cntD xs [] = 0
    rw [Nat.zero_mul, Nat.zero_add]
    exact cnt_nil xs

theorem par_add1 (c : Nat) : par (1 + c) = !par c := by
  rw [Nat.add_comm]
  rfl

theorem dot_par : forall (a b : List Bool), dotB a b = par (cntD a b)
  | [], _ => rfl
  | _ :: _, [] => by
    rw [cnt_nil]
    rfl
  | x :: xs, y :: ys => by
    show xor (x && y) (dotB xs ys) = par (mD (x :: xs) (y :: ys) + cntD xs (dp 1 (y :: ys)))
    rw [dp1c, dot_par xs ys]
    unfold mD
    rw [tk1c, tk1c]
    cases x with
    | false =>
      show xor false (par (cntD xs ys)) = par (lead [y] * 0 + cntD xs ys)
      rw [Nat.mul_zero, Nat.zero_add]
      cases par (cntD xs ys) with
      | false => rfl
      | true => rfl
    | true =>
      cases y with
      | false =>
        show xor false (par (cntD xs ys)) = par (0 * 1 + cntD xs ys)
        rw [Nat.zero_mul, Nat.zero_add]
        cases par (cntD xs ys) with
        | false => rfl
        | true => rfl
      | true =>
        show xor true (par (cntD xs ys)) = par (1 * 1 + cntD xs ys)
        rw [par_add1]
        cases par (cntD xs ys) with
        | false => rfl
        | true => rfl

theorem cf_dotB (R : List Bool -> Prop) (af bf : List Bool -> List Bool) (ca : CompF R af) (cb : CompF R bf) (B : PE)
    (hb : forall z, R z -> (af z).length + (bf z).length <= pe B z.length) :
    CompF R (fun z => [dotB (af z) (bf z)]) :=
  cf_ext R _ _ (cf_par R (fun z => cntD (af z) (bf z)) (cf_cntD R af bf ca cb B hb)) (fun z _ => by rw [dot_par])

end Found.Pnp2188

#print axioms Found.Pnp2188.dotB
#print axioms Found.Pnp2188.par
#print axioms Found.Pnp2188.mD
#print axioms Found.Pnp2188.cntD
#print axioms Found.Pnp2188.gD
#print axioms Found.Pnp2188.tk1c
#print axioms Found.Pnp2188.dp1c
#print axioms Found.Pnp2188.gD_val
#print axioms Found.Pnp2188.m_le
#print axioms Found.Pnp2188.dp1_le
#print axioms Found.Pnp2188.inv_D
#print axioms Found.Pnp2188.iterD
#print axioms Found.Pnp2188.cf_gD
#print axioms Found.Pnp2188.cf_cntD
#print axioms Found.Pnp2188.par_iter
#print axioms Found.Pnp2188.cf_par
#print axioms Found.Pnp2188.cnt_nil
#print axioms Found.Pnp2188.par_add1
#print axioms Found.Pnp2188.dot_par
#print axioms Found.Pnp2188.cf_dotB

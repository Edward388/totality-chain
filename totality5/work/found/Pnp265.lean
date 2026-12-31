/-
  T330 piece 265. found/Pnp265 -- the exhaustive certificate search (route V2c: material for the
  nondeterministic time hierarchy).

  A B-bit string q stands for the certificate cert q = dp (lead q + 1) q (drop the leading ones
  and one more bit); every w with |w| + 1 <= B is cert q for q = 1^j 0 w of length B. The loop
  of Owf312 runs over q = binB B i for i < D and keeps the first i whose acceptance bit (Pnp263
  accF on enc 1^t (enc c (enc y (cert q)))) is 1. Its count is scan T D 0 D, and the selector
  bfV decides "some certificate is accepted" when D = 2^B. The search is computed (CompF)
  whenever its inputs are, with the trajectory bounded by the caller.
    * cert, t3, tstA, IsLA, tstA_val, acc_tr, cf_tstA, cf_stepA;
    * le_ex, val_lt, binB_of, lead_mk, dp_mk, cert_mk, len_mk, cert_len;
    * scan_hit, scan_sound, trajA, bfV, cf_bf, bf_yes, bf_sound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp264
import found.Owf314

namespace Found.Pnp265

open Found.Pnp3 (PE pe)
open Found.Pnp9 (pow2)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf37 (tk dp)
open Found.Owf147 (tr_len)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF IsE fE sE fE_enc sE_enc cf_mono cf_comp cf_ext)
open Found.Owf222 (cf_nil cf_len)
open Found.Owf226 (IsTupF cf_proj)
open Found.Owf272 (pk)
open Found.Owf274 (cf_one cf_cons2 cf_app2)
open Found.Owf275 (cf_dp2)
open Found.Owf283 (cf_selS)
open Found.Owf295 (val)
open Found.Owf305 (bitv)
open Found.Owf308 (lead cf_lead binB binB_len binB_val)
open Found.Owf312 (scan scan_le lst IsL lstep cf_lstep cf_pkL p0_l p1_l p3_l it_alive it_scan)
open Found.Pnp241 (selE sel_le sel_gt)
open Found.Pnp258 (tr_add)
open Found.Pnp263 (UR2 accF cf_accF wU)
open Found.Pnp264 (lt_or_le2)

/-! ## Certificates from fixed-width strings -/

def cert (q : List Bool) : List Bool := dp (lead q + 1) q

theorem dp0 : forall w : List Bool, dp 0 w = w
  | [] => rfl
  | _ :: _ => rfl

theorem dp_le : forall (k : Nat) (l : List Bool), (dp k l).length <= l.length
  | 0, [] => Nat.le_refl 0
  | 0, _ :: _ => Nat.le_refl _
  | _ + 1, [] => Nat.le_refl 0
  | k + 1, _ :: l => Nat.le_trans (dp_le k l) (Nat.le_succ _)

theorem le_ex : forall (a b : Nat), a <= b -> Exists fun k : Nat => a + k = b
  | 0, b, _ => Exists.intro b (Nat.zero_add b)
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | a + 1, b + 1, h =>
    match le_ex a b (Nat.le_of_succ_le_succ h) with
    | Exists.intro k hk => Exists.intro k ((Nat.succ_add a k).trans (congrArg Nat.succ hk))

theorem val_lt : forall q : List Bool, val q + 1 <= pow2 q.length
  | [] => Nat.le_refl 1
  | false :: q => by
    have h := val_lt q
    show val q + val q + 1 <= pow2 q.length + pow2 q.length
    have h1 : val q <= pow2 q.length := Nat.le_of_succ_le h
    have h2 : val q + (val q + 1) <= pow2 q.length + pow2 q.length := Nat.add_le_add h1 h
    exact h2
  | true :: q => by
    have e : (val q + 1) + (val q + 1) = val q + val q + 1 + 1 := congrArg Nat.succ (Nat.succ_add (val q) (val q))
    show val q + val q + 1 + 1 <= pow2 q.length + pow2 q.length
    rw [<- e]
    exact Nat.add_le_add (val_lt q) (val_lt q)

theorem binB_of (B : Nat) (q : List Bool) (h : q.length = B) : binB B (val q) = q := by
  have hv : val q + 1 <= pow2 B := by rw [<- h]; exact val_lt q
  exact Found.Owf296.val_inj (binB B (val q)) q ((binB_len B _).trans h.symm) (binB_val B (val q) hv)

theorem lead_mk : forall (j : Nat) (w : List Bool), lead (tr j ++ false :: w) = j
  | 0, _ => rfl
  | j + 1, w => congrArg Nat.succ (lead_mk j w)

theorem dp_mk : forall (j : Nat) (w : List Bool), dp (j + 1) (tr j ++ false :: w) = w
  | 0, w => dp0 w
  | j + 1, w => dp_mk j w

theorem cert_mk (j : Nat) (w : List Bool) : cert (tr j ++ false :: w) = w := by
  unfold cert
  rw [lead_mk, dp_mk]

theorem len_mk : forall (j : Nat) (l : List Bool), (tr j ++ l).length = l.length + j
  | 0, _ => rfl
  | j + 1, l => congrArg Nat.succ (len_mk j l)

theorem cert_len : forall q : List Bool, 1 <= q.length -> (cert q).length + 1 <= q.length
  | [], h => absurd h (Nat.not_succ_le_zero 0)
  | false :: r, _ => by
    show (dp 0 r).length + 1 <= r.length + 1
    rw [dp0]
    exact Nat.le_refl _
  | true :: r, _ => Nat.succ_le_succ (dp_le (lead r + 1) r)

/-! ## The first success -/

theorem scan_hit (T : Nat -> Bool) (D : Nat) : forall (c i l : Nat), T l = true -> i <= l -> l < i + c ->
    scan T D i c <= l
  | 0, _, l, _, h1, h2 => absurd (Nat.lt_of_lt_of_le h2 h1) (Nat.lt_irrefl l)
  | c + 1, i, l, hT, h1, h2 => by
    show (match T i with | true => i | false => scan T D (i + 1) c) <= l
    cases h : T i with
    | true => exact h1
    | false =>
      match lt_or_le2 l (i + 1) with
      | Or.inl hl =>
        have e : i = l := Nat.le_antisymm h1 (Nat.le_of_lt_succ hl)
        rw [e] at h
        rw [h] at hT
        cases hT
      | Or.inr hl =>
        refine scan_hit T D c (i + 1) l hT hl ?_
        rw [Found.Owf255.add_succ_r i c]
        exact h2

theorem scan_sound (T : Nat -> Bool) (D : Nat) : forall (c i : Nat), i + c = D -> scan T D i c < D ->
    T (scan T D i c) = true
  | 0, _, _, h => absurd h (Nat.lt_irrefl D)
  | c + 1, i, hD, h => by
    revert h
    show (match T i with | true => i | false => scan T D (i + 1) c) < D ->
      T (match T i with | true => i | false => scan T D (i + 1) c) = true
    cases hti : T i with
    | true => exact fun _ => hti
    | false =>
      refine scan_sound T D c (i + 1) ?_
      rw [Found.Owf255.add_succ_r i c]
      exact hD

/-! ## The test on loop states -/

def t3 (a b c : List Bool) : List Bool := enc a (enc b (enc c []))

theorem q0 (a b c : List Bool) : pk 0 (t3 a b c) = a := fE_enc _ _
theorem q1 (a b c : List Bool) : pk 1 (t3 a b c) = b := by
  show fE (sE (enc a (enc b (enc c [])))) = b
  rw [sE_enc, fE_enc]
theorem q2 (a b c : List Bool) : pk 2 (t3 a b c) = c := by
  show fE (sE (sE (enc a (enc b (enc c []))))) = c
  rw [sE_enc, sE_enc, fE_enc]

def Wq (z0 q : List Bool) : List Bool := enc (pk 0 z0) (enc (pk 1 z0) (enc (pk 2 z0) (cert q)))

def tstA (st : List Bool) : List Bool := accF (Wq (pk 0 st) (pk 1 st))

def IsLA (st : List Bool) : Prop :=
  Exists fun t : Nat => Exists fun c : List Bool => Exists fun y : List Bool => Exists fun q : List Bool =>
    Exists fun a : Nat => Exists fun cc : Nat => Exists fun i : Nat => st = lst (t3 (tr t) c y) q a cc i

theorem tstA_val (t : Nat) (c y q : List Bool) (a cc i : Nat) :
    tstA (lst (t3 (tr t) c y) q a cc i) = accF (wU t c (enc y (cert q))) := by
  unfold tstA Wq
  rw [p0_l, p1_l, q0, q1, q2]
  rfl

theorem acc_tr (w : List Bool) : accF w = tr (bitv (Found.Owf4.outBit (accF w))) := by
  cases lt_or_le2 2 (Found.Pnp263.sumU w) with
  | inr h =>
    have e : accF w = [] := sel_le [] (tr 1) _ 2 h
    rw [e]
    rfl
  | inl h =>
    have e : accF w = tr 1 := sel_gt [] (tr 1) _ 2 h
    rw [e]
    rfl

theorem la_l (st : List Bool) (h : IsLA st) : IsL st :=
  match h with
  | Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro q (Exists.intro a (Exists.intro cc
      (Exists.intro i e)))))) =>
    Exists.intro _ (Exists.intro q (Exists.intro a (Exists.intro cc (Exists.intro i e))))

theorem la_tup (st : List Bool) (h : IsLA st) : IsTupF 3 (pk 0 st) :=
  match h with
  | Exists.intro t (Exists.intro c (Exists.intro y (Exists.intro q (Exists.intro a (Exists.intro cc
      (Exists.intro i e)))))) => by
    rw [e, p0_l]
    exact Found.Owf276.tup_enc 2 _ _ (Found.Owf276.tup_enc 1 _ _ (Found.Owf276.tup_enc 0 _ _ True.intro))

theorem cf_certF (P : List Bool -> Prop) (h : List Bool -> List Bool) (c : CompF P h) :
    CompF P (fun z => cert (h z)) := by
  have cl : CompF P (fun z => tr (lead (h z))) :=
    cf_comp P (fun _ => True) h (fun y => tr (lead y)) c (cf_lead _) (fun _ _ => True.intro)
  exact cf_dp2 P (fun z => tr (lead (h z)) ++ tr 1) h (cf_app2 P _ _ cl (cf_one P)) c
    (fun z => lead (h z) + 1) (fun z _ => tr_add _ _)

theorem cf_tstA : CompF IsLA tstA := by
  have cP0 : CompF IsLA (pk 0) := cf_mono IsL IsLA (pk 0) (cf_pkL 0 4 rfl) la_l
  have cP1 : CompF IsLA (pk 1) := cf_mono IsL IsLA (pk 1) (cf_pkL 1 3 rfl) la_l
  have cZ : forall k d, (k + 1) + d = 3 -> CompF IsLA (fun st => pk k (pk 0 st)) := fun k d hkd =>
    cf_comp IsLA (IsTupF (k + 1)) (pk 0) (pk k) cP0 (cf_proj k) (fun st h => by
      have h3 := la_tup st h
      rw [<- hkd] at h3
      exact Found.Owf227.tup_down d (k + 1) _ h3)
  have cW : CompF IsLA (fun st => Wq (pk 0 st) (pk 1 st)) :=
    cf_cons2 IsLA _ _ (cZ 0 2 rfl) (cf_cons2 IsLA _ _ (cZ 1 1 rfl)
      (cf_cons2 IsLA _ _ (cZ 2 0 rfl) (cf_certF IsLA (pk 1) cP1)))
  exact cf_comp IsLA UR2 (fun st => Wq (pk 0 st) (pk 1 st)) accF cW cf_accF (fun st h =>
    match h with
    | Exists.intro t (Exists.intro c (Exists.intro y (Exists.intro q (Exists.intro a (Exists.intro cc
        (Exists.intro i e)))))) => by
      rw [e]
      unfold Wq
      rw [p0_l, p1_l, q0, q1, q2]
      exact Exists.intro t (Exists.intro c (Exists.intro (enc y (cert q)) rfl)))

theorem cf_stepA : CompF IsLA (lstep tstA) :=
  cf_lstep tstA IsLA la_l cf_tstA (fun st _ => by
    show accF (Wq (pk 0 st) (pk 1 st)) = tr (accF (Wq (pk 0 st) (pk 1 st))).length
    rw [acc_tr (Wq (pk 0 st) (pk 1 st)), tr_len])

/-! ## The loop -/

section
variable (t : Nat) (c y : List Bool) (B : Nat)

def TA (i : Nat) : Bool := Found.Owf4.outBit (accF (wU t c (enc y (cert (binB B i)))))

theorem hTA : forall a cc i, tstA (lst (t3 (tr t) c y) (binB B i) a cc i) = tr (bitv (TA t c y B i)) :=
  fun a cc i => by
    rw [tstA_val]
    exact acc_tr _

theorem trajA (D i : Nat) (hi : i <= D) :
    IsLA (iterL (lstep tstA) i (lst (t3 (tr t) c y) (binB B 0) 1 0 0)) /\
    (iterL (lstep tstA) i (lst (t3 (tr t) c y) (binB B 0) 1 0 0)).length <=
      (t3 (tr t) c y).length + (t3 (tr t) c y).length + 2 +
        ((B + B + 2) + ((1 + 1 + 2) + ((D + D + 2) + ((D + D + 2) + 0)))) := by
  have ⟨a', c', h1, h2, h3⟩ := it_alive tstA (t3 (tr t) c y) B (TA t c y B) (hTA t c y B) i i 0 0 (Nat.zero_add i)
  rw [Nat.zero_add] at h1
  rw [h1]
  refine And.intro (Exists.intro t (Exists.intro c (Exists.intro y (Exists.intro _ (Exists.intro a'
    (Exists.intro c' (Exists.intro i rfl))))))) ?_
  have hc : c' <= i := by
    have e : c' + 0 = 0 + scan (TA t c y B) i 0 i := h2
    rw [Nat.add_zero, Nat.zero_add] at e
    rw [e]
    exact scan_le _ i i 0 (Nat.zero_add i)
  rw [Found.Owf314.lst_len, binB_len]
  have bC := Nat.le_trans hc hi
  exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add
    (Nat.add_le_add_right (Nat.add_le_add h3 h3) 2)
    (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add bC bC) 2)
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hi hi) 2) 0))) _) _

end

/-- The count of the loop and the search bit: tr 1 when the first success is below D. -/
def cntV (z0 : List Bool) (B D : Nat) : List Bool :=
  pk 3 (iterL (lstep tstA) D (lst z0 (Found.Owf20.zs B) 1 0 0))

def bfV (z0 : List Bool) (B D : Nat) : List Bool := selE (tr 1) [] ((cntV z0 B D).length + 1) D

theorem cnt_val (t : Nat) (c y : List Bool) (B D : Nat) :
    cntV (t3 (tr t) c y) B D = tr (scan (TA t c y B) D 0 D) :=
  it_scan tstA (t3 (tr t) c y) B (TA t c y B) (hTA t c y B) D

section
variable (R : List Bool -> Prop) (z0F : List Bool -> List Bool) (BF Dn : List Bool -> Nat)
  (hz0 : forall z, R z -> Exists fun t : Nat => Exists fun c : List Bool => Exists fun y : List Bool =>
    z0F z = t3 (tr t) c y)
  (c0 : CompF R z0F) (cB : CompF R (fun z => tr (BF z))) (cD : CompF R (fun z => tr (Dn z))) (Bd : PE)
  (hb : forall z, R z -> (z0F z).length + (z0F z).length + 2 +
    ((BF z + BF z + 2) + ((1 + 1 + 2) + ((Dn z + Dn z + 2) + ((Dn z + Dn z + 2) + 0)))) <= pe Bd z.length)

include hz0 c0 cB cD hb in
theorem cf_cnt : CompF R (fun z => cntV (z0F z) (BF z) (Dn z)) := by
  have cZs : CompF R (fun z => Found.Owf20.zs (BF z)) :=
    cf_ext R _ _ (cf_comp R Found.Owf220.IsU (fun z => tr (BF z)) (fun y => Found.Owf20.zs y.length) cB
      Found.Owf280.cf_zsU (fun z _ => Exists.intro _ rfl)) (fun z _ => by rw [tr_len])
  have cx0 : CompF R (fun z => lst (z0F z) (Found.Owf20.zs (BF z)) 1 0 0) :=
    cf_cons2 R _ _ c0 (cf_cons2 R _ _ cZs (cf_cons2 R _ _ (cf_one R)
      (cf_cons2 R _ _ (cf_nil R) (cf_cons2 R _ _ (cf_nil R) (cf_nil R)))))
  have c := Found.Owf229.cf_iterG R IsLA (lstep tstA) (fun z => lst (z0F z) (Found.Owf20.zs (BF z)) 1 0 0)
    (fun z => tr (Dn z)) Dn cf_stepA cx0 cD (fun _ _ => rfl) Bd
    (fun z h i hi => by
      have ⟨t, cc, y, e⟩ := hz0 z h
      have hb' := hb z h
      rw [e] at hb'
      rw [e]
      have r := trajA t cc y (BF z) (Dn z) i (Nat.le_of_lt hi)
      exact And.intro r.1 (Nat.le_trans r.2 hb'))
  exact cf_comp R IsLA _ (pk 3) c (cf_mono IsL IsLA (pk 3) (cf_pkL 3 1 rfl) la_l) (fun z h => by
    have ⟨t, cc, y, e⟩ := hz0 z h
    rw [e]
    exact (trajA t cc y (BF z) (Dn z) (Dn z) (Nat.le_refl _)).1)

include hz0 c0 cB cD hb in
theorem cf_bf : CompF R (fun z => bfV (z0F z) (BF z) (Dn z)) := by
  have cC := cf_cnt R z0F BF Dn hz0 c0 cB cD Bd hb
  have cx : CompF R (fun z => tr ((cntV (z0F z) (BF z) (Dn z)).length + 1)) :=
    cf_ext R _ _ (cf_app2 R _ _ (cf_comp R (fun _ => True) _ (fun y => tr y.length) cC (cf_len _)
      (fun _ _ => True.intro)) (cf_one R)) (fun z _ => (tr_add _ _).symm)
  exact cf_selS R (fun _ => tr 1) (fun _ => []) (fun z => (cntV (z0F z) (BF z) (Dn z)).length + 1) Dn
    (cf_one R) (cf_nil R) cx cD

end

/-- Completeness: an accepted certificate of length below B makes the search bit 1. -/
theorem bf_yes (t : Nat) (c y : List Bool) (B : Nat) (w : List Bool) (hw : w.length + 1 <= B)
    (ha : Found.Owf4.outBit (accF (wU t c (enc y w))) = true) : bfV (t3 (tr t) c y) B (pow2 B) = tr 1 := by
  have ⟨j, hj⟩ := le_ex _ _ hw
  let q := tr j ++ false :: w
  have hq : q.length = B := by
    show (tr j ++ false :: w).length = B
    rw [len_mk]
    exact hj
  have hT : TA t c y B (val q) = true := by
    show Found.Owf4.outBit (accF (wU t c (enc y (cert (binB B (val q)))))) = true
    rw [binB_of B q hq]
    show Found.Owf4.outBit (accF (wU t c (enc y (cert (tr j ++ false :: w))))) = true
    rw [cert_mk]
    exact ha
  have hlt : val q < pow2 B := by rw [<- hq]; exact val_lt q
  have hs := scan_hit (TA t c y B) (pow2 B) (pow2 B) 0 (val q) hT (Nat.zero_le _)
    (by rw [Nat.zero_add]; exact hlt)
  unfold bfV
  rw [cnt_val, tr_len]
  exact sel_le _ _ _ _ (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hs hlt))

/-- Soundness: when the search bit is 1, some certificate of length below B is accepted. -/
theorem bf_sound (t : Nat) (c y : List Bool) (B : Nat) (hB : 1 <= B)
    (h : bfV (t3 (tr t) c y) B (pow2 B) = tr 1) :
    Exists fun w : List Bool => w.length + 1 <= B /\ Found.Owf4.outBit (accF (wU t c (enc y w))) = true := by
  unfold bfV at h
  rw [cnt_val, tr_len] at h
  match lt_or_le2 (scan (TA t c y B) (pow2 B) 0 (pow2 B)) (pow2 B) with
  | Or.inl hl =>
    have hT := scan_sound (TA t c y B) (pow2 B) (pow2 B) 0 (Nat.zero_add _) hl
    refine Exists.intro (cert (binB B (scan (TA t c y B) (pow2 B) 0 (pow2 B)))) (And.intro ?_ hT)
    have e := binB_len B (scan (TA t c y B) (pow2 B) 0 (pow2 B))
    have hc := cert_len (binB B (scan (TA t c y B) (pow2 B) 0 (pow2 B))) (by rw [e]; exact hB)
    rw [e] at hc
    exact hc
  | Or.inr hl =>
    rw [sel_gt _ _ _ _ (Nat.lt_succ_of_le hl)] at h
    cases h

end Found.Pnp265

#print axioms Found.Pnp265.dp0
#print axioms Found.Pnp265.dp_le
#print axioms Found.Pnp265.le_ex
#print axioms Found.Pnp265.val_lt
#print axioms Found.Pnp265.binB_of
#print axioms Found.Pnp265.lead_mk
#print axioms Found.Pnp265.dp_mk
#print axioms Found.Pnp265.cert_mk
#print axioms Found.Pnp265.len_mk
#print axioms Found.Pnp265.cert_len
#print axioms Found.Pnp265.scan_hit
#print axioms Found.Pnp265.scan_sound
#print axioms Found.Pnp265.tstA_val
#print axioms Found.Pnp265.acc_tr
#print axioms Found.Pnp265.cf_tstA
#print axioms Found.Pnp265.cf_stepA
#print axioms Found.Pnp265.hTA
#print axioms Found.Pnp265.trajA
#print axioms Found.Pnp265.cnt_val
#print axioms Found.Pnp265.cf_cnt
#print axioms Found.Pnp265.cf_bf
#print axioms Found.Pnp265.bf_yes
#print axioms Found.Pnp265.bf_sound
#print axioms Found.Pnp265.q0
#print axioms Found.Pnp265.q1
#print axioms Found.Pnp265.q2
#print axioms Found.Pnp265.la_l
#print axioms Found.Pnp265.la_tup
#print axioms Found.Pnp265.cf_certF

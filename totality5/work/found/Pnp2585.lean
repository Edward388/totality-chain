/-
  T330 piece 2585. found/Pnp2585 -- W53 attack (f), step f2c: evaluation of the period-6 terms at w^{1 + s}.
  A term (e, 1, beta) with beta in {0, w, w^2} is e Gamma times one subcube indicator (Pnp2580.prod_ind).
  A term (e, alpha, beta) with alpha zero only at j (from Pnp2583.absorb) has j-th factor (1 + beta_j) z_j, which
  is nonzero at both values of s_j; it is the sum of two subcube indicators, one with s_j = 0 and one with
  s_j = 1 (eval_pd1). Taking first components, the XOR of at most t(3 + 6n) + 1 subcube indicators equals the
  first component of w^{n + |s|} (hF6).
    * mem_kl, indK_congr, upd, zr, pf, split3, adm_zr, not_mem_kl, tA, ind_tA, bq, eval_pd1, tm1, tmP, map_app',
      xorL_app, xm, fst_add, fst_cond, fst_tm1, fst_tmP, tsPd, fst_pd, sumZ_app, tsG6, adm0, fst_d3, fst_gd6, ts6,
      tsAll6, fst_descs6, hF6, len_cond, len_tmP, len_tsPd, len_tsG6, len_ts6, len_tsAll6.
  CIC dependence: none.
-/
import found.Pnp2584
import found.Pnp2580
namespace Found.Pnp2585
set_option autoImplicit false
open Found.Pnp2576 (F4 add mul one zero om bit prodF prod_congr prod_out wp)
open Found.Pnp2578 (om2 wp_val)
open Found.Pnp2579 (Gate xorG b1 dbl)
open Found.Pnp2580 (zs isz Adm kl gam prod_ind fst_mul_bit adm_b1 prod_zs)
open Found.Pnp2583 (swapF swapB par)
open Found.Pnp2578 (c0 c1 c2)
open Found.Pnp2584 (fF gF)
open Found.Pnp2584 (Ds2 sumZ2 d3 pd gd6 descs6 allD6 ext_id6 len_app)
open Found.Pnp2567 (Tm)
open Found.Pnp2565 (xorL)
open Found.Pnp2572 (ind indK)

theorem mem_kl (be : Nat -> F4) (i : Nat) : forall n : Nat, List.Mem i (kl be n) -> isz (be i) = false
  | 0, h => nomatch h
  | n + 1, h => by
    have h' : List.Mem i (cond (isz (be n)) (kl be n) (n :: kl be n)) := h
    cases hz : isz (be n) with
    | true => rw [hz] at h'; exact mem_kl be i n h'
    | false =>
      rw [hz] at h'
      cases h' with
      | head => exact hz
      | tail _ h2 => exact mem_kl be i n h2

theorem indK_congr (p q : Nat -> Bool) (s : Nat -> Bool) : forall K : List Nat, (forall i, List.Mem i K -> p i = q i) ->
    indK p s K = indK q s K
  | [], _ => rfl
  | j :: K, h => by
    show (Bool.beq (s j) (p j) && indK p s K) = (Bool.beq (s j) (q j) && indK q s K)
    rw [h j (List.Mem.head _), indK_congr p q s K (fun i hi => h i (List.Mem.tail _ hi))]

def upd (p : Nat -> Bool) (j : Nat) (b : Bool) (i : Nat) : Bool := cond (Nat.beq i j) b (p i)

/-- beta with the j-th entry set to zero. -/
def zr (be : Nat -> F4) (j : Nat) (k : Nat) : F4 := cond (Nat.beq k j) zero (be k)

def pf (be : Nat -> F4) (i : Nat) : Bool := (be i).1

theorem split3 (E G B : F4) (I sj : Bool) :
    mul E (mul (mul G (bit I)) (mul B (cond sj om2 om))) =
      add (mul (mul (mul (mul E G) B) om) (bit (!sj && I))) (mul (mul (mul (mul E G) B) om2) (bit (sj && I))) := by
  cases E with | mk e1 e2 => cases G with | mk g1 g2 => cases B with | mk b1 b2 =>
  cases e1 <;> cases e2 <;> cases g1 <;> cases g2 <;> cases b1 <;> cases b2 <;> cases I <;> cases sj <;> rfl

theorem adm_zr (be : Nat -> F4) (hA : forall k, Adm (be k)) (j : Nat) : forall k, Adm (zr be j k) := fun k => by
  show Adm (cond (Nat.beq k j) zero (be k))
  cases Nat.beq k j with
  | true => exact Or.inl rfl
  | false => exact hA k

theorem not_mem_kl (be : Nat -> F4) (j n : Nat) : Not (List.Mem j (kl (zr be j) n)) := fun h => by
  have q := mem_kl (zr be j) j n h
  have e : zr be j j = zero := by show cond (Nat.beq j j) zero (be j) = zero; rw [Found.Pnp2565.beq_self]; rfl
  rw [e] at q; exact Bool.noConfusion q

/-- The two subcube terms of a pd term. -/
def tA (be : Nat -> F4) (j n : Nat) (b : Bool) : Tm := (j :: kl (zr be j) n, upd (pf (zr be j)) j b)

theorem ind_tA (be : Nat -> F4) (j n : Nat) (b : Bool) (s : Nat -> Bool) :
    ind (tA be j n b) s = (Bool.beq (s j) b && indK (pf (zr be j)) s (kl (zr be j) n)) := by
  show (Bool.beq (s j) (upd (pf (zr be j)) j b j) && indK (upd (pf (zr be j)) j b) s (kl (zr be j) n)) = _
  have e1 : upd (pf (zr be j)) j b j = b := by show cond (Nat.beq j j) b _ = b; rw [Found.Pnp2565.beq_self]; rfl
  rw [e1, indK_congr (upd (pf (zr be j)) j b) (pf (zr be j)) s _ (fun i hi => by
    have hij : i ≠ j := fun e => not_mem_kl be j n (by have h2 := hi; rw [e] at h2; exact h2)
    show cond (Nat.beq i j) b _ = _
    rw [Found.Pnp2565.beq_ne' hij]; rfl)]

theorem bq (b : Bool) : Bool.beq b true = b := by cases b <;> rfl

/-- **A pd term at w^{1+s}: two subcube indicators.** -/
theorem eval_pd1 (e : F4) (be : Nat -> F4) (hA : forall k, Adm (be k)) (j n : Nat) (hj : j < n) (s : Nat -> Bool) :
    mul e (prodF (fun k => add (swapF (fun _ => one) j k) (mul (swapB be j k) (zs s k))) n) =
      add (mul (mul (mul (mul e (gam (zr be j) n)) (add one (be j))) om) (bit (ind (tA be j n false) s)))
        (mul (mul (mul (mul e (gam (zr be j) n)) (add one (be j))) om2) (bit (ind (tA be j n true) s))) := by
  rw [prod_out _ j n hj]
  have e1 : add (swapF (fun _ => one) j j) (mul (swapB be j j) (zs s j)) = mul (add one (be j)) (cond (s j) om2 om) := by
    show add (cond (Nat.beq j j) zero one) (mul (cond (Nat.beq j j) (add one (be j)) (be j)) (cond (s j) om2 om)) = _
    rw [Found.Pnp2565.beq_self]; exact Found.Pnp2576.zero_add _
  have e2 := prod_congr (fun k => cond (Nat.beq k j) one (add (swapF (fun _ => one) j k) (mul (swapB be j k) (zs s k))))
    (fun k => add one (mul (zr be j k) (zs s k))) n (fun k _ => by
      cases hb : Nat.beq k j with
      | true =>
        show one = add one (mul (cond (Nat.beq k j) zero (be k)) (zs s k))
        rw [hb]; show one = add one (mul zero (zs s k))
        rw [Found.Pnp2576.zero_mul, Found.Pnp2576.add_zero]
      | false =>
        show add (cond (Nat.beq k j) zero one) (mul (cond (Nat.beq k j) (add one (be k)) (be k)) (zs s k)) =
          add one (mul (cond (Nat.beq k j) zero (be k)) (zs s k))
        rw [hb]; rfl)
  have ef : Bool.beq (s j) false = !(s j) := by cases s j <;> rfl
  rw [e1, e2, prod_ind (zr be j) (adm_zr be hA j) s n, ind_tA, ind_tA, bq, ef]
  exact split3 _ _ _ _ _

def tm1 (n : Nat) (e : F4) (be : Nat -> F4) : List Tm := cond (mul e (gam be n)).1 [(kl be n, pf be)] []

def tmP (n : Nat) (E : F4) (be : Nat -> F4) (k : Nat) : List Tm :=
  cond (mul (mul (mul E (gam (zr be k) n)) (add one (be k))) om).1 [tA be k n false] [] ++
  cond (mul (mul (mul E (gam (zr be k) n)) (add one (be k))) om2).1 [tA be k n true] []

theorem map_app' {A B : Type} (f : A -> B) : forall l1 l2 : List A, (l1 ++ l2).map f = l1.map f ++ l2.map f
  | [], _ => rfl
  | a :: l1, l2 => by show f a :: (l1 ++ l2).map f = f a :: (l1.map f ++ l2.map f); rw [map_app' f l1 l2]

theorem xorL_app (s : Nat -> Bool) : forall l1 l2 : List ((Nat -> Bool) -> Bool), xorL (l1 ++ l2) s = xor (xorL l1 s) (xorL l2 s)
  | [], l2 => by show xorL l2 s = xor false (xorL l2 s); cases xorL l2 s <;> rfl
  | T :: l1, l2 => by
    show xor (T s) (xorL (l1 ++ l2) s) = xor (xor (T s) (xorL l1 s)) (xorL l2 s)
    rw [xorL_app s l1 l2]; cases T s <;> cases xorL l1 s <;> cases xorL l2 s <;> rfl

theorem xm (s : Nat -> Bool) (l1 l2 : List Tm) : xorL ((l1 ++ l2).map ind) s = xor (xorL (l1.map ind) s) (xorL (l2.map ind) s) := by
  rw [map_app', xorL_app]

theorem fst_add (A B : F4) : (add A B).1 = xor A.1 B.1 := rfl

theorem fst_cond (D : F4) (T : Tm) (s : Nat -> Bool) : (mul D (bit (ind T s))).1 = xorL ((cond D.1 [T] []).map ind) s := by
  rw [fst_mul_bit]
  cases D.1 with
  | true => show ind T s = xor (ind T s) false; cases ind T s <;> rfl
  | false => rfl

theorem fst_tm1 (n : Nat) (e : F4) (be : Nat -> F4) (hA : forall j, Adm (be j)) (s : Nat -> Bool) :
    (mul e (prodF (fun j => add one (mul (be j) (zs s j))) n)).1 = xorL ((tm1 n e be).map ind) s := by
  rw [prod_ind be hA s n, <- Found.Pnp2576.mul_assoc]
  exact fst_cond _ (kl be n, pf be) s

theorem fst_tmP (n : Nat) (E : F4) (be : Nat -> F4) (hA : forall j, Adm (be j)) (k : Nat) (hk : k < n) (s : Nat -> Bool) :
    (mul E (prodF (fun j => add (swapF (fun _ => one) k j) (mul (swapB be k j) (zs s j))) n)).1 =
      xorL ((tmP n E be k).map ind) s := by
  unfold tmP
  rw [eval_pd1 E be hA k n hk s, fst_add, fst_cond, fst_cond, xm]

def tsPd (n : Nat) (a : Nat -> Nat) (h : F4 × (Nat -> F4)) : Nat -> List Tm
  | 0 => []
  | k + 1 => tmP n (mul (bit (par (a k))) h.1) h.2 k ++ tsPd n a h k

theorem fst_pd (n : Nat) (a : Nat -> Nat) (h : F4 × (Nat -> F4)) (hA : forall j, Adm (h.2 j)) (s : Nat -> Bool) :
    forall k : Nat, k ≤ n -> (sumZ2 n (pd a h k) (zs s)).1 = xorL ((tsPd n a h k).map ind) s
  | 0, _ => rfl
  | k + 1, hk => by
    show (add (mul (mul (bit (par (a k))) h.1) (prodF (fun j => add (swapF (fun _ => one) k j) (mul (swapB h.2 k j) (zs s j))) n))
      (sumZ2 n (pd a h k) (zs s))).1 = _
    rw [fst_add, fst_tmP n _ h.2 hA k hk s, fst_pd n a h hA s k (Nat.le_of_succ_le hk)]
    exact (xm s _ _).symm

theorem sumZ_app (n : Nat) (z : Nat -> F4) : forall l1 l2 : List Ds2, sumZ2 n (l1 ++ l2) z = add (sumZ2 n l1 z) (sumZ2 n l2 z)
  | [], l2 => (Found.Pnp2576.zero_add _).symm
  | d :: l1, l2 => by
    show add _ (sumZ2 n (l1 ++ l2) z) = add (add _ (sumZ2 n l1 z)) (sumZ2 n l2 z)
    rw [sumZ_app n z l1 l2, Found.Pnp2576.add_assoc]

def tsG6 (n : Nat) (g : Gate) : List Tm :=
  (tm1 n (c0 (fF g.2 0) (fF g.2 1) (fF g.2 2)) (fun _ => zero) ++
    (tm1 n (c1 (fF g.2 0) (fF g.2 1) (fF g.2 2)) (b1 g.1) ++ tm1 n (c2 (fF g.2 0) (fF g.2 1) (fF g.2 2)) (b1 (dbl g.1)))) ++
  (tsPd n g.1 (add (c0 (fF g.2 0) (fF g.2 1) (fF g.2 2)) (c0 (gF g.2 0) (gF g.2 1) (gF g.2 2)), fun _ => zero) n ++
   (tsPd n g.1 (add (c1 (fF g.2 0) (fF g.2 1) (fF g.2 2)) (c1 (gF g.2 0) (gF g.2 1) (gF g.2 2)), b1 g.1) n ++
    tsPd n g.1 (add (c2 (fF g.2 0) (fF g.2 1) (fF g.2 2)) (c2 (gF g.2 0) (gF g.2 1) (gF g.2 2)), b1 (dbl g.1)) n))

theorem adm0 : forall j : Nat, Adm ((fun _ => zero) j) := fun _ => Or.inl rfl

theorem fst_d3 (n : Nat) (a : Nat -> Nat) (e0 e1 e2 : F4) (s : Nat -> Bool) :
    (sumZ2 n (d3 a e0 e1 e2) (zs s)).1 =
      xorL ((tm1 n e0 (fun _ => zero) ++ (tm1 n e1 (b1 a) ++ tm1 n e2 (b1 (dbl a)))).map ind) s := by
  show (add (mul e0 (prodF (fun j => add one (mul zero (zs s j))) n)) (add (mul e1 (prodF (fun j => add one (mul (b1 a j) (zs s j))) n))
    (add (mul e2 (prodF (fun j => add one (mul (b1 (dbl a) j) (zs s j))) n)) zero))).1 = _
  rw [Found.Pnp2576.add_zero, fst_add, fst_add, fst_tm1 n e0 _ adm0, fst_tm1 n e1 _ (adm_b1 a), fst_tm1 n e2 _ (adm_b1 (dbl a)), xm, xm]

theorem fst_gd6 (n : Nat) (g : Gate) (s : Nat -> Bool) : (sumZ2 n (gd6 n g) (zs s)).1 = xorL ((tsG6 n g).map ind) s := by
  unfold gd6 tsG6
  rw [sumZ_app, sumZ_app, sumZ_app, fst_add, fst_add, fst_add, fst_d3, xm, xm, xm,
    fst_pd n g.1 _ adm0 s n (Nat.le_refl n), fst_pd n g.1 _ (adm_b1 g.1) s n (Nat.le_refl n),
    fst_pd n g.1 _ (adm_b1 (dbl g.1)) s n (Nat.le_refl n)]
  repeat rw [xm]

def ts6 (n : Nat) : List Gate -> List Tm
  | [] => []
  | g :: gs => tsG6 n g ++ ts6 n gs

def tsAll6 (n : Nat) (c : Bool) (gs : List Gate) : List Tm := tm1 n (bit c) (fun _ => zero) ++ ts6 n gs

theorem fst_descs6 (n : Nat) (s : Nat -> Bool) : forall gs : List Gate, (sumZ2 n (descs6 n gs) (zs s)).1 = xorL ((ts6 n gs).map ind) s
  | [] => rfl
  | g :: gs => by
    show (sumZ2 n (gd6 n g ++ descs6 n gs) (zs s)).1 = xorL ((tsG6 n g ++ ts6 n gs).map ind) s
    rw [sumZ_app, fst_add, fst_gd6, fst_descs6 n s gs, xm]

/-- **The XOR of the subcube indicators is the first component of w^{n + |s|}.** -/
theorem hF6 (n : Nat) (c : Bool) (gs : List Gate) (hp : forall g, List.Mem g gs -> forall v, g.2 (v + 6) = g.2 v)
    (hC : forall x, xor c (xorG n gs x) = LibAccDagAnd.andB x n) (s : Nat -> Bool) :
    xorL ((tsAll6 n c gs).map ind) s = (wp (n + Found.Pnp2566.wt s n)).1 := by
  rw [<- prod_zs s n, ext_id6 n c gs hp hC (zs s)]
  show xorL ((tm1 n (bit c) (fun _ => zero) ++ ts6 n gs).map ind) s =
    (add (mul (bit c) (prodF (fun j => add one (mul zero (zs s j))) n)) (sumZ2 n (descs6 n gs) (zs s))).1
  rw [fst_add, fst_tm1 n (bit c) _ adm0, fst_descs6, xm]

theorem len_cond (b : Bool) (T : Tm) : (cond b [T] []).length ≤ 1 := by
  cases b with
  | true => exact Nat.le_refl 1
  | false => exact Nat.zero_le 1

theorem len_tmP (n : Nat) (E : F4) (be : Nat -> F4) (k : Nat) : (tmP n E be k).length ≤ 2 := by
  unfold tmP; rw [len_app]; exact Nat.add_le_add (len_cond _ _) (len_cond _ _)

theorem len_tsPd (n : Nat) (a : Nat -> Nat) (h : F4 × (Nat -> F4)) : forall k : Nat, (tsPd n a h k).length ≤ 2 * k
  | 0 => Nat.zero_le _
  | k + 1 => by
    show (tmP n _ h.2 k ++ tsPd n a h k).length ≤ 2 * (k + 1)
    rw [len_app]
    have e : 2 * (k + 1) = 2 + 2 * k := by lib_nat
    rw [e]; exact Nat.add_le_add (len_tmP n _ h.2 k) (len_tsPd n a h k)

theorem len_tsG6 (n : Nat) (g : Gate) : (tsG6 n g).length ≤ 3 + 6 * n := by
  unfold tsG6
  rw [len_app, len_app, len_app, len_app, len_app]
  have e : 3 + 6 * n = (1 + (1 + 1)) + (2 * n + (2 * n + 2 * n)) := by lib_nat
  rw [e]
  exact Nat.add_le_add (Nat.add_le_add (len_cond _ _) (Nat.add_le_add (len_cond _ _) (len_cond _ _)))
    (Nat.add_le_add (len_tsPd n _ _ n) (Nat.add_le_add (len_tsPd n _ _ n) (len_tsPd n _ _ n)))

theorem len_ts6 (n : Nat) : forall gs : List Gate, (ts6 n gs).length ≤ gs.length * (3 + 6 * n)
  | [] => Nat.zero_le _
  | g :: gs => by
    show (tsG6 n g ++ ts6 n gs).length ≤ (gs.length + 1) * (3 + 6 * n)
    rw [len_app]
    have e : (gs.length + 1) * (3 + 6 * n) = (3 + 6 * n) + gs.length * (3 + 6 * n) := by lib_nat
    rw [e]; exact Nat.add_le_add (len_tsG6 n g) (len_ts6 n gs)

theorem len_tsAll6 (n : Nat) (c : Bool) (gs : List Gate) : (tsAll6 n c gs).length ≤ gs.length * (3 + 6 * n) + 1 := by
  unfold tsAll6; rw [len_app, Nat.add_comm]
  exact Nat.add_le_add (len_ts6 n gs) (len_cond _ _)

end Found.Pnp2585

#print axioms Found.Pnp2585.mem_kl
#print axioms Found.Pnp2585.indK_congr
#print axioms Found.Pnp2585.split3
#print axioms Found.Pnp2585.adm_zr
#print axioms Found.Pnp2585.not_mem_kl
#print axioms Found.Pnp2585.ind_tA
#print axioms Found.Pnp2585.bq
#print axioms Found.Pnp2585.eval_pd1
#print axioms Found.Pnp2585.map_app'
#print axioms Found.Pnp2585.xorL_app
#print axioms Found.Pnp2585.xm
#print axioms Found.Pnp2585.fst_add
#print axioms Found.Pnp2585.fst_cond
#print axioms Found.Pnp2585.fst_tm1
#print axioms Found.Pnp2585.fst_tmP
#print axioms Found.Pnp2585.fst_pd
#print axioms Found.Pnp2585.sumZ_app
#print axioms Found.Pnp2585.adm0
#print axioms Found.Pnp2585.fst_d3
#print axioms Found.Pnp2585.fst_gd6
#print axioms Found.Pnp2585.fst_descs6
#print axioms Found.Pnp2585.hF6
#print axioms Found.Pnp2585.len_cond
#print axioms Found.Pnp2585.len_tmP
#print axioms Found.Pnp2585.len_tsPd
#print axioms Found.Pnp2585.len_tsG6
#print axioms Found.Pnp2585.len_ts6
#print axioms Found.Pnp2585.len_tsAll6

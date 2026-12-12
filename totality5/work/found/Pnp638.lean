/-
  T330 piece 638. found/Pnp638 -- the tree of Pnp637 computes the count (route W, algorithmic
  side: the stack loop of Pnp635 on that tree returns cntQG, and with the cost as base value the
  work workQG).

  Good x c: some fuel m reaches every leaf below x and the tree value with fuel m is c. A node
  whose children are Good with values c_1, ..., c_r is Good with c_1 + ... + c_r (good_sum,
  through a common fuel, Pnp636). Following the definitions of tSum, procN, sumQT and cntQG
  (good_ts, good_pn, good_sq, good_lvl), every level call is Good with value cntQG, for every
  choice of star sets. With Pnp635.run_tree the stack loop from the level call returns cntQG after
  nd steps, at most (m + 1) times the leaves of the tree (loop_cntQG).
    * Good, GoodL, sumN, cntQB, gq;
    * tv_eq_fin, goodL_fin, goodL_val, good_sum, good_one, goodL_map, sumN_map, good_ts, good_pn, good_sq, good_lvl,
      loop_cntQB, cntQB_cnt, cntQB_cost, loop_cntQG.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp637

namespace Found.Pnp638

open Found.Pnp327 (upd)
open Found.Pnp337 (DNF)
open Found.Pnp339 (DT ct)
open Found.Pnp364 (fsts)
open Found.Pnp365 (get vecFrom)
open Found.Pnp366 (stars)
open Found.Pnp383 (LC)
open Found.Pnp385 (lvD)
open Found.Pnp422 (ht)
open Found.Pnp439 (BL)
open Found.Pnp461 (pre)
open Found.Pnp471 (fill)
open Found.Pnp478 (sumL)
open Found.Pnp522 (cntN)
open Found.Pnp557 (tSum stepN)
open Found.Pnp571 (lpath)
open Found.Pnp572 (full)
open Found.Pnp591 (sumQT procN)
open Found.Pnp598 (nxQ)
open Found.Pnp634 (cntQG)
open Found.Pnp635 (tvL tv nd lvG iterG run_tree)
open Found.Pnp636 (AllL FinT fin_le tv_stab le_ex fin_maxL allL_mono tvL_congr)
open Found.Pnp637 (ON lfO vO kidsO kids_ne)

section
variable {α : Type} (lf : α -> Bool) (v : α -> Nat) (kids : α -> List α)

def Good (x : α) (c : Nat) : Prop := Exists fun m => FinT lf kids m x /\ tv lf v kids m x = c

def GoodL : List α -> List Nat -> Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | y :: ys, c :: cs => Good lf v kids y c /\ GoodL ys cs
end

def sumN : List Nat -> Nat
  | [] => 0
  | c :: cs => c + sumN cs

theorem tv_eq_fin {α : Type} (lf : α -> Bool) (v : α -> Nat) (kids : α -> List α) (m m' : Nat) (x : α)
    (h : FinT lf kids m x) (h' : FinT lf kids m' x) : tv lf v kids m x = tv lf v kids m' x := by
  cases Nat.lt_or_ge m m' with
  | inl r =>
    have ⟨j, e⟩ := le_ex (Nat.le_of_lt r)
    rw [e, tv_stab lf v kids m x h j]
  | inr r =>
    have ⟨j, e⟩ := le_ex r
    rw [e, tv_stab lf v kids m' x h' j]

theorem goodL_fin {α : Type} (lf : α -> Bool) (v : α -> Nat) (kids : α -> List α) :
    forall (ys : List α) (cs : List Nat), GoodL lf v kids ys cs -> AllL (fun y => Exists fun m => FinT lf kids m y) ys
  | [], [], _ => True.intro
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | y :: ys, c :: cs, h => by
    have ⟨m, hm, _⟩ := h.1
    exact ⟨⟨m, hm⟩, goodL_fin lf v kids ys cs h.2⟩

theorem goodL_val {α : Type} (lf : α -> Bool) (v : α -> Nat) (kids : α -> List α) (M : Nat) :
    forall (ys : List α) (cs : List Nat), GoodL lf v kids ys cs -> AllL (fun y => FinT lf kids M y) ys ->
      tvL (tv lf v kids M) ys = sumN cs
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => nomatch h
  | _ :: _, [], h, _ => nomatch h
  | y :: ys, c :: cs, h, hM => by
    have ⟨m, hm, hv⟩ := h.1
    show tv lf v kids M y + tvL (tv lf v kids M) ys = c + sumN cs
    rw [tv_eq_fin lf v kids M m y hM.1 hm, hv, goodL_val lf v kids M ys cs h.2 hM.2]

/-- A node with Good children is Good with the sum of their values. -/
theorem good_sum {α : Type} (lf : α -> Bool) (v : α -> Nat) (kids : α -> List α) (x : α) (hx : lf x = false)
    (cs : List Nat) (h : GoodL lf v kids (kids x) cs) : Good lf v kids x (sumN cs) := by
  have ⟨M, hM⟩ := fin_maxL lf kids (kids x) (goodL_fin lf v kids (kids x) cs h)
  refine ⟨M + 1, ?_, ?_⟩
  · show (match lf x with | true => True | false => AllL (fun y => FinT lf kids M y) (kids x))
    rw [hx]
    exact hM
  · show (match lf x with | true => v x | false => tvL (tv lf v kids M) (kids x)) = sumN cs
    rw [hx]
    exact goodL_val lf v kids M (kids x) cs h hM

theorem good_one {α : Type} (lf : α -> Bool) (v : α -> Nat) (kids : α -> List α) (x y : α) (c : Nat)
    (hx : lf x = false) (hk : kids x = [y]) (h : Good lf v kids y c) : Good lf v kids x c := by
  have r := good_sum lf v kids x hx [c] (by rw [hk]; exact ⟨h, True.intro⟩)
  exact r

theorem goodL_map {α β : Type} (lf : α -> Bool) (v : α -> Nat) (kids : α -> List α) (h : β -> α) (vf : β -> Nat)
    (H : forall z, Good lf v kids (h z) (vf z)) : forall l : List β, GoodL lf v kids (l.map h) (l.map vf)
  | [] => True.intro
  | z :: l => ⟨H z, goodL_map lf v kids h vf H l⟩

theorem sumN_map {β : Type} (vf : β -> Nat) : forall l : List β, sumN (l.map vf) = sumL vf l
  | [] => rfl
  | z :: l => by
    show vf z + sumN (l.map vf) = vf z + sumL vf l
    rw [sumN_map vf l]

/-- The algorithm of Pnp634.cntQG with any base value at level 0. -/
def cntQB (k fuel : Nat) (L D : Nat -> Nat) (ch : Nat -> Bool -> LC -> Nat -> List Bool) (base : Nat -> LC -> Nat) :
    Nat -> Bool -> LC -> Nat -> Nat
  | 0, _, f, n => base n f
  | t + 1, b, f, n => sumL (fun bs => sumQT (fun Ts s => cntQB k fuel L D ch base t b (nxQ t b f n Ts s) (stars (vecFrom s 0 n)))
      k fuel (lvD (pre (t + 1) b f)) [] (get (fill (ch t b f n) bs))) (BL (D n))

section
variable (k fuel : Nat) (L D : Nat -> Nat) (ch : Nat -> Bool -> LC -> Nat -> List Bool) (base : Nat -> LC -> Nat)

/-- The leaf continuation of a level. -/
def gq (t : Nat) (b : Bool) (f : LC) (n : Nat) : List DT -> (Nat -> Option Bool) -> Nat :=
  fun Ts s => cntQB k fuel L D ch base t b (nxQ t b f n Ts s) (stars (vecFrom s 0 n))
end

theorem good_ts (k fuel : Nat) (L D : Nat -> Nat) (ch : Nat -> Bool -> LC -> Nat -> List Bool) (base : Nat -> LC -> Nat)
    (t : Nat) (b : Bool) (f : LC) (n : Nat) (E : DNF) (Es : List DNF) (acc : List DT) (u : Nat)
    (IHp : forall rho, Good lfO (vO base) (kidsO k fuel D ch) (.pn t b f n E Es acc u rho)
      (procN k E (fun r => sumQT (gq k fuel L D ch base t b f n) k fuel Es (acc ++ [ct E r]) r) u rho)) :
    forall (T : DT) (rho : Nat -> Option Bool), Good lfO (vO base) (kidsO k fuel D ch) (.ts t b f n E Es acc u T rho)
      (tSum (fun r => procN k E (fun r' => sumQT (gq k fuel L D ch base t b f n) k fuel Es (acc ++ [ct E r']) r') u r) T rho)
  | .leaf c, rho => good_one lfO (vO base) _ _ _ _ rfl rfl (IHp rho)
  | .node w l r, rho => by
    show Good lfO (vO base) (kidsO k fuel D ch) (.ts t b f n E Es acc u (.node w l r) rho)
      (match rho w with
        | some true => tSum _ r rho
        | some false => tSum _ l rho
        | none => tSum _ l (upd rho w false) + tSum _ r (upd rho w true))
    have kd : kidsO k fuel D ch (.ts t b f n E Es acc u (.node w l r) rho) = (match rho w with
      | some true => [ON.ts t b f n E Es acc u r rho]
      | some false => [ON.ts t b f n E Es acc u l rho]
      | none => [ON.ts t b f n E Es acc u l (upd rho w false), ON.ts t b f n E Es acc u r (upd rho w true)]) := rfl
    cases e : rho w with
    | none =>
      rw [e] at kd
      have r2 := good_sum lfO (vO base) (kidsO k fuel D ch) (.ts t b f n E Es acc u (.node w l r) rho) rfl
        [tSum (fun r => procN k E (fun r' => sumQT (gq k fuel L D ch base t b f n) k fuel Es (acc ++ [ct E r']) r') u r) l (upd rho w false),
         tSum (fun r => procN k E (fun r' => sumQT (gq k fuel L D ch base t b f n) k fuel Es (acc ++ [ct E r']) r') u r) r (upd rho w true)]
        (by rw [kd]; exact ⟨good_ts k fuel L D ch base t b f n E Es acc u IHp l _, good_ts k fuel L D ch base t b f n E Es acc u IHp r _, True.intro⟩)
      exact r2
    | some c =>
      rw [e] at kd
      cases c with
      | true => exact good_one lfO (vO base) _ _ _ _ rfl kd (good_ts k fuel L D ch base t b f n E Es acc u IHp r rho)
      | false => exact good_one lfO (vO base) _ _ _ _ rfl kd (good_ts k fuel L D ch base t b f n E Es acc u IHp l rho)

theorem good_pn (k fuel : Nat) (L D : Nat -> Nat) (ch : Nat -> Bool -> LC -> Nat -> List Bool) (base : Nat -> LC -> Nat)
    (t : Nat) (b : Bool) (f : LC) (n : Nat) (E : DNF) (Es : List DNF) (acc : List DT)
    (IHq : forall (acc' : List DT) rho, Good lfO (vO base) (kidsO k fuel D ch) (.sq t b f n Es acc' rho)
      (sumQT (gq k fuel L D ch base t b f n) k fuel Es acc' rho)) :
    forall (u : Nat) (rho : Nat -> Option Bool), Good lfO (vO base) (kidsO k fuel D ch) (.pn t b f n E Es acc u rho)
      (procN k E (fun r => sumQT (gq k fuel L D ch base t b f n) k fuel Es (acc ++ [ct E r]) r) u rho)
  | 0, rho => good_one lfO (vO base) _ _ _ _ rfl rfl (IHq _ rho)
  | u + 1, rho => by
    show Good lfO (vO base) (kidsO k fuel D ch) (.pn t b f n E Es acc (u + 1) rho)
      (stepN (Nat.ble (ht (ct E rho)) k) (sumQT (gq k fuel L D ch base t b f n) k fuel Es (acc ++ [ct E rho]) rho)
        (tSum (fun r => procN k E (fun r' => sumQT (gq k fuel L D ch base t b f n) k fuel Es (acc ++ [ct E r']) r') u r)
          (full (fsts (lpath (ct E rho)))) rho))
    have kd : kidsO k fuel D ch (.pn t b f n E Es acc (u + 1) rho) = (match Nat.ble (ht (ct E rho)) k with
      | true => [ON.sq t b f n Es (acc ++ [ct E rho]) rho]
      | false => [ON.ts t b f n E Es acc u (full (fsts (lpath (ct E rho)))) rho]) := rfl
    cases e : Nat.ble (ht (ct E rho)) k with
    | true =>
      rw [e] at kd
      exact good_one lfO (vO base) _ _ _ _ rfl kd (IHq _ rho)
    | false =>
      rw [e] at kd
      exact good_one lfO (vO base) _ _ _ _ rfl kd
        (good_ts k fuel L D ch base t b f n E Es acc u (good_pn k fuel L D ch base t b f n E Es acc IHq u) _ rho)

theorem good_sq (k fuel : Nat) (L D : Nat -> Nat) (ch : Nat -> Bool -> LC -> Nat -> List Bool) (base : Nat -> LC -> Nat)
    (t : Nat) (b : Bool) (f : LC) (n : Nat)
    (IH : forall f' n', Good lfO (vO base) (kidsO k fuel D ch) (.lvl t b f' n') (cntQB k fuel L D ch base t b f' n')) :
    forall (Es : List DNF) (acc : List DT) (rho : Nat -> Option Bool), Good lfO (vO base) (kidsO k fuel D ch) (.sq t b f n Es acc rho)
      (sumQT (gq k fuel L D ch base t b f n) k fuel Es acc rho)
  | [], _, _ => good_one lfO (vO base) _ _ _ _ rfl rfl (IH _ _)
  | E :: Es, acc, rho =>
    good_one lfO (vO base) _ _ _ _ rfl rfl (good_pn k fuel L D ch base t b f n E Es acc (good_sq k fuel L D ch base t b f n IH Es) fuel rho)

theorem good_lvl (k fuel : Nat) (L D : Nat -> Nat) (ch : Nat -> Bool -> LC -> Nat -> List Bool) (base : Nat -> LC -> Nat) :
    forall (t : Nat) (b : Bool) (f : LC) (n : Nat), Good lfO (vO base) (kidsO k fuel D ch) (.lvl t b f n) (cntQB k fuel L D ch base t b f n)
  | 0, b, f, n => ⟨1, True.intro, rfl⟩
  | t + 1, b, f, n => by
    have H : forall bs, Good lfO (vO base) (kidsO k fuel D ch)
        (ON.sq t b f n (lvD (pre (t + 1) b f)) [] (get (fill (ch t b f n) bs)))
        (sumQT (gq k fuel L D ch base t b f n) k fuel (lvD (pre (t + 1) b f)) [] (get (fill (ch t b f n) bs))) :=
      fun bs => good_sq k fuel L D ch base t b f n (fun f' n' => good_lvl k fuel L D ch base t b f' n') _ [] _
    have r := good_sum lfO (vO base) (kidsO k fuel D ch) (.lvl (t + 1) b f n) rfl _
      (goodL_map lfO (vO base) (kidsO k fuel D ch) _ _ H (BL (D n)))
    rw [sumN_map] at r
    exact r

/-- The stack loop from a level call returns cntQB, for every choice of star sets. -/
theorem loop_cntQB (k fuel : Nat) (L D : Nat -> Nat) (ch : Nat -> Bool -> LC -> Nat -> List Bool) (base : Nat -> LC -> Nat)
    (t : Nat) (b : Bool) (f : LC) (n : Nat) :
    Exists fun m => iterG lfO (vO base) (kidsO k fuel D ch) (nd lfO (kidsO k fuel D ch) m (.lvl t b f n)) (0, [(m, .lvl t b f n)]) =
        (cntQB k fuel L D ch base t b f n, []) /\
      nd lfO (kidsO k fuel D ch) m (.lvl t b f n) <= (m + 1) * lvG lfO (kidsO k fuel D ch) m (.lvl t b f n) := by
  have ⟨m, _, hv⟩ := good_lvl k fuel L D ch base t b f n
  have r := run_tree lfO (vO base) (kidsO k fuel D ch) (kids_ne k fuel D ch) m (.lvl t b f n)
  rw [hv] at r
  exact ⟨m, r⟩

/-- With the base count, cntQB is cntQG. -/
theorem cntQB_cnt (k fuel : Nat) (L D : Nat -> Nat) (ch : Nat -> Bool -> LC -> Nat -> List Bool) :
    forall (t : Nat) (b : Bool) (f : LC) (n : Nat),
      cntQB k fuel L D ch (fun n f => cntN n [] f) t b f n = cntQG k fuel L D ch t b f n
  | 0, _, _, _ => rfl
  | t + 1, b, f, n => by
    show sumL (fun bs => sumQT (fun Ts s => cntQB k fuel L D ch (fun n f => cntN n [] f) t b (nxQ t b f n Ts s) (stars (vecFrom s 0 n)))
      k fuel (lvD (pre (t + 1) b f)) [] (get (fill (ch t b f n) bs))) (BL (D n)) =
      sumL (fun bs => sumQT (fun Ts s => cntQG k fuel L D ch t b (nxQ t b f n Ts s) (stars (vecFrom s 0 n)))
      k fuel (lvD (pre (t + 1) b f)) [] (get (fill (ch t b f n) bs))) (BL (D n))
    exact Found.Pnp485.sum_congr _ _ (BL (D n)) (fun bs _ =>
      Found.Pnp634.sumQT_eq _ _ (fun Ts s => cntQB_cnt k fuel L D ch t b _ _) k fuel _ [] _)

/-- With the base cost, cntQB is workQG. -/
theorem cntQB_cost (k fuel : Nat) (L D : Nat -> Nat) (ch : Nat -> Bool -> LC -> Nat -> List Bool) :
    forall (t : Nat) (b : Bool) (f : LC) (n : Nat),
      cntQB k fuel L D ch (fun n f => Found.Pnp526.costN n [] f) t b f n = Found.Pnp634.workQG k fuel L D ch t b f n
  | 0, _, _, _ => rfl
  | t + 1, b, f, n => by
    show sumL (fun bs => sumQT (fun Ts s => cntQB k fuel L D ch (fun n f => Found.Pnp526.costN n [] f) t b (nxQ t b f n Ts s) (stars (vecFrom s 0 n)))
      k fuel (lvD (pre (t + 1) b f)) [] (get (fill (ch t b f n) bs))) (BL (D n)) =
      sumL (fun bs => sumQT (fun Ts s => Found.Pnp634.workQG k fuel L D ch t b (nxQ t b f n Ts s) (stars (vecFrom s 0 n)))
      k fuel (lvD (pre (t + 1) b f)) [] (get (fill (ch t b f n) bs))) (BL (D n))
    exact Found.Pnp485.sum_congr _ _ (BL (D n)) (fun bs _ =>
      Found.Pnp634.sumQT_eq _ _ (fun Ts s => cntQB_cost k fuel L D ch t b _ _) k fuel _ [] _)

/-- The stack loop returns the count cntQG. -/
theorem loop_cntQG (k fuel : Nat) (L D : Nat -> Nat) (ch : Nat -> Bool -> LC -> Nat -> List Bool)
    (t : Nat) (b : Bool) (f : LC) (n : Nat) :
    Exists fun m => iterG lfO (vO (fun n f => cntN n [] f)) (kidsO k fuel D ch) (nd lfO (kidsO k fuel D ch) m (.lvl t b f n))
        (0, [(m, .lvl t b f n)]) = (cntQG k fuel L D ch t b f n, []) /\
      nd lfO (kidsO k fuel D ch) m (.lvl t b f n) <= (m + 1) * lvG lfO (kidsO k fuel D ch) m (.lvl t b f n) := by
  rw [← cntQB_cnt]
  exact loop_cntQB k fuel L D ch _ t b f n

end Found.Pnp638

#print axioms Found.Pnp638.tv_eq_fin
#print axioms Found.Pnp638.goodL_fin
#print axioms Found.Pnp638.goodL_val
#print axioms Found.Pnp638.good_sum
#print axioms Found.Pnp638.good_one
#print axioms Found.Pnp638.goodL_map
#print axioms Found.Pnp638.sumN_map
#print axioms Found.Pnp638.good_ts
#print axioms Found.Pnp638.good_pn
#print axioms Found.Pnp638.good_sq
#print axioms Found.Pnp638.good_lvl
#print axioms Found.Pnp638.loop_cntQB
#print axioms Found.Pnp638.cntQB_cnt
#print axioms Found.Pnp638.cntQB_cost
#print axioms Found.Pnp638.loop_cntQG

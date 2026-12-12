/-
  T330 piece 642. found/Pnp642 -- the depth of the computation tree (route W, algorithmic side:
  a rank on the nodes of Pnp637 under bounds on the DNF lists and the query trees).

  Bounds: a predicate OK on level calls, kept from level t + 1 to level t on every leaf (for
  every restriction and every list of trees), such that the DNF list of a level call with OK has at
  most M members and every query tree full (fsts (lpath (ct E rho))) of a member has height at most
  H (Bnd). Under Bnd the nodes reached from an OK level call keep the invariant InvO, and the rank
  rkO (t·Q at a level call, then the DNFs left, the round fuel and the height of the query tree,
  with P = fuel (H + 2) + 2 and Q = M P + 2) drops along every child (rank_drop). With Pnp641
  the fuel t Q + 1 reaches every leaf below an OK level call (fin_cnt), so the loop of Pnp638
  runs with that fuel.
    * HOk, Bnd, InvO, rkO, PP, QQ;
    * ht_l, ht_r, lt_lvl, lt_sq0, lt_sq1, lt_pn0, lt_pnf, lt_tsl, lt_tsn, mem1, mem2, mem_map', rank_drop,
      fin_cnt.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp641
import found.Pnp637

namespace Found.Pnp642

open Found.Pnp327 (upd)
open Found.Pnp337 (DNF)
open Found.Pnp339 (DT ct)
open Found.Pnp364 (fsts)
open Found.Pnp365 (get vecFrom)
open Found.Pnp366 (stars)
open Found.Pnp383 (LC)
open Found.Pnp385 (lvD)
open Found.Pnp422 (ht mx le_mx_l le_mx_r)
open Found.Pnp439 (BL)
open Found.Pnp461 (pre)
open Found.Pnp471 (fill)
open Found.Pnp571 (lpath)
open Found.Pnp572 (full)
open Found.Pnp598 (nxQ)
open Found.Pnp636 (FinT)
open Found.Pnp637 (ON lfO kidsO)
open Found.Pnp641 (AllK fin_rank_le)

/-- Every query tree of a DNF has height at most H. -/
def HOk (H : Nat) (E : DNF) : Prop := forall rho : Nat -> Option Bool, ht (full (fsts (lpath (ct E rho)))) <= H

/-- The bounds along the levels. -/
def Bnd (M H : Nat) (OK : Nat -> Bool -> LC -> Nat -> Prop) : Prop :=
  forall t b f n, OK (t + 1) b f n ->
    (lvD (pre (t + 1) b f)).length <= M /\ (forall E, E ∈ lvD (pre (t + 1) b f) -> HOk H E) /\
    forall (acc : List DT) (rho : Nat -> Option Bool), OK t b (nxQ t b f n acc rho) (stars (vecFrom rho 0 n))

/-- The invariant on the nodes. -/
def InvO (H : Nat) (OK : Nat -> Bool -> LC -> Nat -> Prop) : ON -> Prop
  | .lvl t b f n => OK t b f n
  | .sq t b f n Es _ _ => OK (t + 1) b f n /\ forall E, E ∈ Es -> HOk H E
  | .pn t b f n E Es _ _ _ => OK (t + 1) b f n /\ HOk H E /\ forall E', E' ∈ Es -> HOk H E'
  | .ts t b f n E Es _ _ _ _ => OK (t + 1) b f n /\ HOk H E /\ forall E', E' ∈ Es -> HOk H E'

def PP (fuel H : Nat) : Nat := fuel * (H + 2) + 2
def QQ (M fuel H : Nat) : Nat := M * PP fuel H + 2

/-- The rank of a node. -/
def rkO (M fuel H : Nat) : ON -> Nat
  | .lvl t _ _ _ => t * QQ M fuel H
  | .sq t _ _ _ Es _ _ => t * QQ M fuel H + 1 + Es.length * PP fuel H
  | .pn t _ _ _ _ Es _ u _ => t * QQ M fuel H + 1 + Es.length * PP fuel H + 1 + u * (H + 2)
  | .ts t _ _ _ _ Es _ u T _ => t * QQ M fuel H + 1 + Es.length * PP fuel H + 1 + u * (H + 2) + 1 + ht T

theorem ht_l (w : Nat) (l r : DT) : ht l < ht (.node w l r) := Nat.lt_succ_of_le (le_mx_l _ _)
theorem ht_r (w : Nat) (l r : DT) : ht r < ht (.node w l r) := Nat.lt_succ_of_le (le_mx_r _ _)

theorem lt_lvl (A Q P L M : Nat) (hL : L <= M) (hQ : Q = M * P + 2) : A * Q + 1 + L * P < (A + 1) * Q := by
  have e : (A + 1) * Q = A * Q + 1 + M * P + 1 := by rw [hQ]; lib_nat
  rw [e]
  exact Nat.lt_succ_of_le (Nat.add_le_add_left (Nat.mul_le_mul_right P hL) _)

theorem lt_sq0 (B : Nat) : B < B + 1 := Nat.lt_succ_self B

theorem lt_sq1 (B L P F H : Nat) (hP : P = F * (H + 2) + 2) : B + 1 + L * P + 1 + F * (H + 2) < B + 1 + (L + 1) * P := by
  have e : B + 1 + (L + 1) * P = B + 1 + L * P + 1 + F * (H + 2) + 1 := by rw [hP]; lib_nat
  rw [e]
  exact Nat.lt_succ_self _

theorem lt_pn0 (C U : Nat) : C < C + 1 + U := Nat.lt_of_lt_of_le (Nat.lt_succ_self C) (Nat.le_add_right _ _)

theorem lt_pnf (C u H h : Nat) (hh : h <= H) : C + 1 + u * (H + 2) + 1 + h < C + 1 + (u + 1) * (H + 2) := by
  have e : C + 1 + (u + 1) * (H + 2) = C + 1 + u * (H + 2) + 1 + H + 1 := by lib_nat
  rw [e]
  exact Nat.lt_succ_of_le (Nat.add_le_add_left hh _)

theorem lt_tsl (C h : Nat) : C < C + 1 + h := lt_pn0 C h

theorem lt_tsn (C h h' : Nat) (hh : h < h') : C + 1 + h < C + 1 + h' := Nat.add_lt_add_left hh _

theorem mem1 {β : Type} (y z : β) (h : z ∈ [y]) : z = y := by
  cases h with
  | head => rfl
  | tail _ h' => cases h'

theorem mem2 {β : Type} (y y' z : β) (h : z ∈ [y, y']) : z = y \/ z = y' := by
  cases h with
  | head => exact Or.inl rfl
  | tail _ h' =>
    cases h' with
    | head => exact Or.inr rfl
    | tail _ h'' => cases h''

theorem mem_map' {β γ : Type} (g : β -> γ) : forall (l : List β) (y : γ), y ∈ l.map g -> Exists fun x => y = g x
  | [], _, h => by cases h
  | x :: l, y, h => by
    have h' : y ∈ g x :: l.map g := h
    cases h' with
    | head => exact ⟨x, rfl⟩
    | tail _ h'' => exact mem_map' g l y h''

/-- The rank drops along every child, and the invariant is kept. -/
theorem rank_drop (k fuel : Nat) (D : Nat -> Nat) (ch : Nat -> Bool -> LC -> Nat -> List Bool) (M H : Nat)
    (OK : Nat -> Bool -> LC -> Nat -> Prop) (hB : Bnd M H OK) :
    forall x, InvO H OK x -> lfO x = false ->
      AllK (fun y => InvO H OK y /\ rkO M fuel H y < rkO M fuel H x) (kidsO k fuel D ch x)
  | .lvl 0 _ _ _, _, e => by cases e
  | .lvl (t + 1) b f n, hx, _ => by
    have ⟨h1, h2, _⟩ := hB t b f n hx
    intro y hy
    have hy' : y ∈ (BL (D n)).map (fun bs => ON.sq t b f n (lvD (pre (t + 1) b f)) [] (get (fill (ch t b f n) bs))) := hy
    have ⟨bs, ey⟩ := mem_map' _ _ y hy'
    rw [ey]
    exact ⟨⟨hx, h2⟩, lt_lvl t (QQ M fuel H) (PP fuel H) _ M h1 rfl⟩
  | .sq t b f n [] acc rho, hx, _ => by
    intro y hy
    rw [mem1 _ _ hy]
    exact ⟨(hB t b f n hx.1).2.2 acc rho, lt_pn0 _ _⟩
  | .sq t b f n (E :: Es) acc rho, hx, _ => by
    intro y hy
    rw [mem1 _ _ hy]
    exact ⟨⟨hx.1, hx.2 E (List.Mem.head Es), fun E' h => hx.2 E' (List.Mem.tail E h)⟩,
      lt_sq1 (t * QQ M fuel H) Es.length (PP fuel H) fuel H rfl⟩
  | .pn t b f n E Es acc 0 rho, hx, _ => by
    intro y hy
    rw [mem1 _ _ hy]
    exact ⟨⟨hx.1, hx.2.2⟩, lt_pn0 _ _⟩
  | .pn t b f n E Es acc (u + 1) rho, hx, _ => by
    intro y hy
    have hy' : y ∈ (match Nat.ble (ht (ct E rho)) k with
      | true => [ON.sq t b f n Es (acc ++ [ct E rho]) rho]
      | false => [ON.ts t b f n E Es acc u (full (fsts (lpath (ct E rho)))) rho]) := hy
    cases e : Nat.ble (ht (ct E rho)) k with
    | true =>
      rw [e] at hy'
      rw [mem1 _ _ hy']
      exact ⟨⟨hx.1, hx.2.2⟩, lt_pn0 _ _⟩
    | false =>
      rw [e] at hy'
      rw [mem1 _ _ hy']
      exact ⟨hx, lt_pnf _ u H _ (hx.2.1 rho)⟩
  | .ts t b f n E Es acc u (.leaf c) rho, hx, _ => by
    intro y hy
    rw [mem1 _ _ hy]
    exact ⟨hx, lt_tsl _ _⟩
  | .ts t b f n E Es acc u (.node w l r) rho, hx, _ => by
    intro y hy
    have hy' : y ∈ (match rho w with
      | some true => [ON.ts t b f n E Es acc u r rho]
      | some false => [ON.ts t b f n E Es acc u l rho]
      | none => [ON.ts t b f n E Es acc u l (upd rho w false), ON.ts t b f n E Es acc u r (upd rho w true)]) := hy
    cases e : rho w with
    | none =>
      rw [e] at hy'
      cases mem2 _ _ _ hy' with
      | inl h => rw [h]; exact ⟨hx, lt_tsn _ _ _ (ht_l w l r)⟩
      | inr h => rw [h]; exact ⟨hx, lt_tsn _ _ _ (ht_r w l r)⟩
    | some c =>
      cases c with
      | true =>
        rw [e] at hy'
        rw [mem1 _ _ hy']
        exact ⟨hx, lt_tsn _ _ _ (ht_r w l r)⟩
      | false =>
        rw [e] at hy'
        rw [mem1 _ _ hy']
        exact ⟨hx, lt_tsn _ _ _ (ht_l w l r)⟩

/-- The fuel t Q + 1 reaches every leaf below an OK level call. -/
theorem fin_cnt (k fuel : Nat) (D : Nat -> Nat) (ch : Nat -> Bool -> LC -> Nat -> List Bool) (M H : Nat)
    (OK : Nat -> Bool -> LC -> Nat -> Prop) (hB : Bnd M H OK) (t : Nat) (b : Bool) (f : LC) (n : Nat)
    (h : OK t b f n) : FinT lfO (kidsO k fuel D ch) (t * QQ M fuel H + 1) (.lvl t b f n) :=
  fin_rank_le lfO (kidsO k fuel D ch) (InvO H OK) (rkO M fuel H) (rank_drop k fuel D ch M H OK hB)
    (.lvl t b f n) h _ (Nat.le_refl _)

end Found.Pnp642

#print axioms Found.Pnp642.ht_l
#print axioms Found.Pnp642.ht_r
#print axioms Found.Pnp642.lt_lvl
#print axioms Found.Pnp642.lt_sq0
#print axioms Found.Pnp642.lt_sq1
#print axioms Found.Pnp642.lt_pn0
#print axioms Found.Pnp642.lt_pnf
#print axioms Found.Pnp642.lt_tsl
#print axioms Found.Pnp642.lt_tsn
#print axioms Found.Pnp642.mem1
#print axioms Found.Pnp642.mem2
#print axioms Found.Pnp642.mem_map'
#print axioms Found.Pnp642.rank_drop
#print axioms Found.Pnp642.fin_cnt

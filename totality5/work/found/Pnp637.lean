/-
  T330 piece 637. found/Pnp637 -- the counting algorithm as one tree (route W, algorithmic side:
  the nodes of Pnp634.cntQG for the stack loop of Pnp635).

  A node of the computation is a level call lvl t b f n, a state sq of the sums over the
  IMP-style trees (the DNFs still to process, the trees so far, the restriction), a state pn of
  one DNF with its round fuel, or a state ts inside the query tree of a round. The leaves are the
  level-0 calls with a base value base n f (the count Pnp522.cntN, or the cost Pnp526.costN); the children follow the definitions of
  cntQG, sumQT, procN and tSum one step at a time (kidsO). Every inner node has a child (kids_ne),
  since BL m is never empty (bl_ne).
    * ON, lfO, vO, kidsO;
    * bl_ne, map_ne, kids_ne.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp636
import found.Pnp634

namespace Found.Pnp637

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
open Found.Pnp522 (cntN)
open Found.Pnp571 (lpath)
open Found.Pnp572 (full)
open Found.Pnp598 (nxQ)

/-- The nodes of the computation of cntQG. -/
inductive ON : Type where
  | lvl : Nat -> Bool -> LC -> Nat -> ON
  | sq : Nat -> Bool -> LC -> Nat -> List DNF -> List DT -> (Nat -> Option Bool) -> ON
  | pn : Nat -> Bool -> LC -> Nat -> DNF -> List DNF -> List DT -> Nat -> (Nat -> Option Bool) -> ON
  | ts : Nat -> Bool -> LC -> Nat -> DNF -> List DNF -> List DT -> Nat -> DT -> (Nat -> Option Bool) -> ON

def lfO : ON -> Bool
  | .lvl 0 _ _ _ => true
  | .lvl (_ + 1) _ _ _ => false
  | .sq _ _ _ _ _ _ _ => false
  | .pn _ _ _ _ _ _ _ _ _ => false
  | .ts _ _ _ _ _ _ _ _ _ _ => false

/-- The leaf values: a base function of the number of variables and the formula. -/
def vO (base : Nat -> LC -> Nat) : ON -> Nat
  | .lvl _ _ f n => base n f
  | .sq _ _ _ _ _ _ _ => 0
  | .pn _ _ _ _ _ _ _ _ _ => 0
  | .ts _ _ _ _ _ _ _ _ _ _ => 0

def kidsO (k fuel : Nat) (D : Nat -> Nat) (ch : Nat -> Bool -> LC -> Nat -> List Bool) : ON -> List ON
  | .lvl 0 _ _ _ => []
  | .lvl (t + 1) b f n => (BL (D n)).map (fun bs => .sq t b f n (lvD (pre (t + 1) b f)) [] (get (fill (ch t b f n) bs)))
  | .sq t b f n [] acc rho => [.lvl t b (nxQ t b f n acc rho) (stars (vecFrom rho 0 n))]
  | .sq t b f n (E :: Es) acc rho => [.pn t b f n E Es acc fuel rho]
  | .pn t b f n E Es acc 0 rho => [.sq t b f n Es (acc ++ [ct E rho]) rho]
  | .pn t b f n E Es acc (u + 1) rho => match Nat.ble (ht (ct E rho)) k with
    | true => [.sq t b f n Es (acc ++ [ct E rho]) rho]
    | false => [.ts t b f n E Es acc u (full (fsts (lpath (ct E rho)))) rho]
  | .ts t b f n E Es acc u (.leaf _) rho => [.pn t b f n E Es acc u rho]
  | .ts t b f n E Es acc u (.node w l r) rho => match rho w with
    | some true => [.ts t b f n E Es acc u r rho]
    | some false => [.ts t b f n E Es acc u l rho]
    | none => [.ts t b f n E Es acc u l (upd rho w false), .ts t b f n E Es acc u r (upd rho w true)]

theorem map_ne {β γ : Type} (h : β -> γ) : forall l : List β, (Exists fun y => Exists fun ys => l = y :: ys) ->
    Exists fun y => Exists fun ys => l.map h = y :: ys
  | [], ⟨_, _, e⟩ => by cases e
  | y :: ys, _ => ⟨h y, ys.map h, rfl⟩

theorem bl_ne : forall m : Nat, Exists fun y => Exists fun ys => BL m = y :: ys
  | 0 => ⟨[], [], rfl⟩
  | m + 1 => by
    have ⟨y, ys, e⟩ := bl_ne m
    show Exists fun z => Exists fun zs => (BL m).map (List.cons false) ++ (BL m).map (List.cons true) = z :: zs
    rw [e]
    exact ⟨false :: y, ys.map (List.cons false) ++ (y :: ys).map (List.cons true), rfl⟩

/-- Every inner node has a child. -/
theorem kids_ne (k fuel : Nat) (D : Nat -> Nat) (ch : Nat -> Bool -> LC -> Nat -> List Bool) :
    forall x : ON, lfO x = false -> Exists fun y => Exists fun ys => kidsO k fuel D ch x = y :: ys
  | .lvl 0 _ _ _, h => by cases h
  | .lvl (t + 1) b f n, _ => map_ne _ _ (bl_ne (D n))
  | .sq _ _ _ _ [] _ _, _ => ⟨_, _, rfl⟩
  | .sq _ _ _ _ (_ :: _) _ _, _ => ⟨_, _, rfl⟩
  | .pn _ _ _ _ _ _ _ 0 _, _ => ⟨_, _, rfl⟩
  | .pn t b f n E Es acc (u + 1) rho, _ => by
    show Exists fun y => Exists fun ys => (match Nat.ble (ht (ct E rho)) k with
      | true => [ON.sq t b f n Es (acc ++ [ct E rho]) rho]
      | false => [ON.ts t b f n E Es acc u (full (fsts (lpath (ct E rho)))) rho]) = y :: ys
    cases Nat.ble (ht (ct E rho)) k with
    | true => exact ⟨_, _, rfl⟩
    | false => exact ⟨_, _, rfl⟩
  | .ts _ _ _ _ _ _ _ _ (.leaf _) _, _ => ⟨_, _, rfl⟩
  | .ts t b f n E Es acc u (.node w l r) rho, _ => by
    show Exists fun y => Exists fun ys => (match rho w with
      | some true => [ON.ts t b f n E Es acc u r rho]
      | some false => [ON.ts t b f n E Es acc u l rho]
      | none => [ON.ts t b f n E Es acc u l (upd rho w false), ON.ts t b f n E Es acc u r (upd rho w true)]) = y :: ys
    cases rho w with
    | none => exact ⟨_, _, rfl⟩
    | some c =>
      cases c with
      | true => exact ⟨_, _, rfl⟩
      | false => exact ⟨_, _, rfl⟩

end Found.Pnp637

#print axioms Found.Pnp637.map_ne
#print axioms Found.Pnp637.bl_ne
#print axioms Found.Pnp637.kids_ne

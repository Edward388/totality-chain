/-
  T330 piece 585. found/Pnp585 -- word lists, padding and splitting (route W, algorithmic side: q6
  of the IMP-style tree, the counting tools for the round side information).

  WL M R lists all words of length R over the menu M; it has |M|^R members (len_wl) and contains
  every such word (wl_complete). padTo R l pads a list of at most R entries with none up to length
  R; it is injective (padTo_inj) and lands in the words over none :: M.map some (padTo_mem), so a
  sequence of at most R rounds, each choosing one of m DNFs, has at most (m+1)^R codes. app_split
  cuts concatenations of known first lengths. eqO, eqDNF decide equality of options and DNFs.
    * WL, len_wl, wl_complete, padTo, padTo_len, padTo_inj, padTo_mem, app_split;
    * eqO, eqO_eq, eqO_refl, eqLit, eqLit_eq, eqLit_refl, eqDNF, eqDNF_eq, eqDNF_refl.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp584

namespace Found.Pnp585

open Found.Pnp337 (DNF)
open Found.Pnp368 (eqL eqL_eq eqL_refl eqP eqP_eq eqP_refl prodL len_prodL mem_prodL len_map mem_map')
open Found.Pnp373 (eqBB eqBB_eq eqBB_refl)

/-- All words of length R over the menu M. -/
def WL {α : Type} (M : List α) : Nat -> List (List α)
  | 0 => [[]]
  | R + 1 => (prodL (WL M R) M).map (fun p => p.1 :: p.2)

theorem len_wl {α : Type} (M : List α) : forall R, (WL M R).length = M.length ^ R
  | 0 => rfl
  | R + 1 => by
    show ((prodL (WL M R) M).map (fun p => p.1 :: p.2)).length = M.length ^ (R + 1)
    rw [len_map, len_prodL, len_wl M R, Nat.pow_succ, Nat.mul_comm]

theorem wl_complete {α : Type} (M : List α) : forall (l : List α), (forall x, x ∈ l -> x ∈ M) -> l ∈ WL M l.length
  | [], _ => List.Mem.head _
  | x :: l, h =>
    mem_map' (fun p : α × List α => p.1 :: p.2) _ (x, l)
      (mem_prodL (WL M l.length) l (wl_complete M l (fun y hy => h y (List.Mem.tail x hy)))
        M x (h x (List.Mem.head l)))

/-- Pad with none up to length R. -/
def padTo {α : Type} : Nat -> List α -> List (Option α)
  | 0, [] => []
  | 0, _ :: _ => []
  | R + 1, [] => none :: padTo R []
  | R + 1, x :: l => some x :: padTo R l

theorem padTo_len {α : Type} : forall (R : Nat) (l : List α), (padTo R l).length = R
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | R + 1, [] => congrArg Nat.succ (padTo_len R [])
  | R + 1, _ :: l => congrArg Nat.succ (padTo_len R l)

theorem padTo_inj {α : Type} : forall (R : Nat) (l1 l2 : List α), l1.length <= R -> l2.length <= R ->
    padTo R l1 = padTo R l2 -> l1 = l2
  | 0, [], [], _, _, _ => rfl
  | 0, _ :: _, _, h1, _, _ => absurd h1 (Nat.not_succ_le_zero _)
  | 0, [], _ :: _, _, h2, _ => absurd h2 (Nat.not_succ_le_zero _)
  | R + 1, [], [], _, _, _ => rfl
  | R + 1, [], _ :: _, _, _, h => by cases h
  | R + 1, _ :: _, [], _, _, h => by cases h
  | R + 1, x :: l1, y :: l2, h1, h2, h => by
    have hx : some x = some y := congrArg (fun l => l.headD none) h
    have hl : padTo R l1 = padTo R l2 := congrArg List.tail h
    have e1 : x = y := Option.some.inj hx
    rw [e1, padTo_inj R l1 l2 (Nat.le_of_succ_le_succ h1) (Nat.le_of_succ_le_succ h2) hl]

theorem padTo_mem {α : Type} (M : List α) : forall (R : Nat) (l : List α), (forall x, x ∈ l -> x ∈ M) ->
    l.length <= R -> padTo R l ∈ WL (none :: M.map some) R
  | 0, [], _, _ => List.Mem.head _
  | 0, _ :: _, _, h => absurd h (Nat.not_succ_le_zero _)
  | R + 1, [], _, _ =>
    mem_map' (fun p : Option α × List (Option α) => p.1 :: p.2) _ (none, padTo R [])
      (mem_prodL (WL (none :: M.map some) R) (padTo R [])
        (padTo_mem M R [] (fun _ h => nomatch h) (Nat.zero_le R))
        (none :: M.map some) none (List.Mem.head _))
  | R + 1, x :: l, hm, h =>
    mem_map' (fun p : Option α × List (Option α) => p.1 :: p.2) _ (some x, padTo R l)
      (mem_prodL (WL (none :: M.map some) R) (padTo R l)
        (padTo_mem M R l (fun y hy => hm y (List.Mem.tail x hy)) (Nat.le_of_succ_le_succ h))
        (none :: M.map some) (some x) (List.Mem.tail _ (mem_map' some M x (hm x (List.Mem.head l)))))

/-- Cutting a concatenation at a known first length. -/
theorem app_split {α : Type} : forall (l1 l1' l2 l2' : List α), l1.length = l1'.length ->
    l1 ++ l2 = l1' ++ l2' -> l1 = l1' /\ l2 = l2'
  | [], [], _, _, _, h => And.intro rfl h
  | [], _ :: _, _, _, h, _ => by cases h
  | _ :: _, [], _, _, h, _ => by cases h
  | x :: l1, y :: l1', l2, l2', hl, h => by
    have hx : x = y := List.cons.inj h |>.1
    have ht : l1 ++ l2 = l1' ++ l2' := List.cons.inj h |>.2
    have r := app_split l1 l1' l2 l2' (Nat.succ.inj hl) ht
    rw [hx, r.1, r.2]
    exact And.intro rfl rfl

/-- Equality of options. -/
def eqO {α : Type} (e : α -> α -> Bool) : Option α -> Option α -> Bool
  | none, none => true
  | none, some _ => false
  | some _, none => false
  | some a, some b => e a b

theorem eqO_eq {α : Type} (e : α -> α -> Bool) (he : forall a b, e a b = true -> a = b) :
    forall x y : Option α, eqO e x y = true -> x = y
  | none, none, _ => rfl
  | none, some _, h => by cases h
  | some _, none, h => by cases h
  | some a, some b, h => congrArg some (he a b h)

theorem eqO_refl {α : Type} (e : α -> α -> Bool) (hr : forall a, e a a = true) :
    forall x : Option α, eqO e x x = true
  | none => rfl
  | some a => hr a

def eqLit : Bool × Nat -> Bool × Nat -> Bool := eqP eqBB Nat.beq

theorem eqLit_eq : forall a b : Bool × Nat, eqLit a b = true -> a = b :=
  eqP_eq eqBB Nat.beq eqBB_eq Found.Pnp563.beq_eq'

theorem eqLit_refl : forall a : Bool × Nat, eqLit a a = true :=
  eqP_refl eqBB Nat.beq eqBB_refl Found.Pnp10.beq_refl

def eqDNF : DNF -> DNF -> Bool := eqL (eqL eqLit)

theorem eqDNF_eq : forall a b : DNF, eqDNF a b = true -> a = b :=
  eqL_eq (eqL eqLit) (eqL_eq eqLit eqLit_eq)

theorem eqDNF_refl : forall a : DNF, eqDNF a a = true :=
  eqL_refl (eqL eqLit) (eqL_refl eqLit eqLit_refl)

end Found.Pnp585

#print axioms Found.Pnp585.WL
#print axioms Found.Pnp585.len_wl
#print axioms Found.Pnp585.wl_complete
#print axioms Found.Pnp585.padTo
#print axioms Found.Pnp585.padTo_len
#print axioms Found.Pnp585.padTo_inj
#print axioms Found.Pnp585.padTo_mem
#print axioms Found.Pnp585.app_split
#print axioms Found.Pnp585.eqO_eq
#print axioms Found.Pnp585.eqO_refl
#print axioms Found.Pnp585.eqLit_eq
#print axioms Found.Pnp585.eqLit_refl
#print axioms Found.Pnp585.eqDNF_eq
#print axioms Found.Pnp585.eqDNF_refl

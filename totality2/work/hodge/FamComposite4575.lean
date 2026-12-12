/-
  hodge/FamComposite4575.lean — T41 cycle 1870 (goal G769): the composite family members F_45 (m = 630) and F_75
  (m = 1050) of the 1 + 14k family are decomposable: each has a balanced part of size 3 resp. 5 whose complement is
  balanced too, so indec = false. (F_33 is indecomposable: hodge/LinCert33.) The parts were read off the kernel of
  the unit matrix (tools/g861_cert.py, computation only); here they are checked by rfl.
    sel_splits   (selT bs c, selF bs c) ∈ splits c for every Bool list bs of the same length
    split45      bal 630 (selT b45 F45) = true ∧ bal 630 (selF b45 F45) = true, both parts nonempty
    not_indec45  indec 630 F45 = false;   the same for 75.
  Lean 4 core plus hodge/FamBal, hodge/Indecomp.
-/
import hodge.FamBal

namespace FamComposite4575
open Indecomp FamBal

def selT : List Bool → List Nat → List Nat
  | [], _ => []
  | _ :: _, [] => []
  | b :: bs, x :: xs => if b = true then x :: selT bs xs else selT bs xs

def selF : List Bool → List Nat → List Nat
  | [], _ => []
  | _ :: _, [] => []
  | b :: bs, x :: xs => if b = true then selF bs xs else x :: selF bs xs

theorem mem_app_l {α : Type} (x : α) (l' : List α) : ∀ l : List α, x ∈ l → x ∈ l ++ l'
  | [], h => nomatch h
  | _ :: l, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_app_l x l' l h')

theorem mem_app_r {α : Type} (x : α) (l' : List α) (h : x ∈ l') : ∀ l : List α, x ∈ l ++ l'
  | [] => h
  | _ :: l => List.Mem.tail _ (mem_app_r x l' h l)

theorem mem_fm {α β : Type} (f : α → List β) (q : β) (p : α) (hq : q ∈ f p) : ∀ L : List α, p ∈ L → q ∈ L.flatMap f
  | [], h => nomatch h
  | a :: L, h => by
    show q ∈ f a ++ L.flatMap f
    cases h with
    | head => exact mem_app_l q _ _ hq
    | tail _ h' => exact mem_app_r q _ (mem_fm f q p hq L h') _

theorem sel_splits : ∀ (c : List Nat) (bs : List Bool), bs.length = c.length → (selT bs c, selF bs c) ∈ splits c
  | [], [], _ => List.Mem.head _
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | x :: l, b :: bs, h => by
    have ih := sel_splits l bs (Nat.succ.inj h)
    cases b with
    | true =>
      show (x :: selT bs l, selF bs l) ∈ (splits l).flatMap (fun p => [(x :: p.1, p.2), (p.1, x :: p.2)])
      exact mem_fm _ _ (selT bs l, selF bs l) (List.Mem.head _) _ ih
    | false =>
      show (selT bs l, x :: selF bs l) ∈ (splits l).flatMap (fun p => [(x :: p.1, p.2), (p.1, x :: p.2)])
      exact mem_fm _ _ (selT bs l, selF bs l) (List.Mem.tail _ (List.Mem.head _)) _ ih

theorem all_memP {α : Type} (P : α → Bool) : ∀ l : List α, l.all P = true → ∀ r, r ∈ l → P r = true
  | [], _, _, h => nomatch h
  | x :: l, hl, r, hr => by
    have hx : P x = true ∧ l.all P = true := by
      cases e1 : P x with
      | false => rw [show (x :: l).all P = (P x && l.all P) from rfl, e1] at hl; exact nomatch hl
      | true => rw [show (x :: l).all P = (P x && l.all P) from rfl, e1] at hl; exact ⟨rfl, hl⟩
    cases hr with
    | head => exact hx.1
    | tail _ h' => exact all_memP P l hx.2 r h'

theorem not_indec (m : Nat) (c : List Nat) (bs : List Bool) (hl : bs.length = c.length)
    (h : ((selT bs c).isEmpty || (selF bs c).isEmpty || !(bal m (selT bs c) && bal m (selF bs c))) = false) :
    indec m c = false := by
  cases e : indec m c with
  | false => rfl
  | true =>
    have hm := all_memP _ (splits c) e _ (sel_splits c bs hl)
    rw [h] at hm
    exact nomatch hm

def inL (S : List Nat) (x : Nat) : Bool := S.any (fun y => Nat.beq x y)

def F45 : List Nat := fam 45 16
def b45 : List Bool := F45.map (inL [15, 495, 435])
def F75 : List Nat := fam 75 16
def b75 : List Bool := F75.map (inL [15, 675, 435, 645, 855])

set_option maxRecDepth 100000 in
theorem split45 : ((selT b45 F45).isEmpty || (selF b45 F45).isEmpty || !(bal 630 (selT b45 F45) && bal 630 (selF b45 F45))) = false := rfl
set_option maxRecDepth 100000 in
theorem split75 : ((selT b75 F75).isEmpty || (selF b75 F75).isEmpty || !(bal 1050 (selT b75 F75) && bal 1050 (selF b75 F75))) = false := rfl
theorem size45 : (selT b45 F45).length = 3 := rfl
theorem size75 : (selT b75 F75).length = 5 := rfl

theorem not_indec45 : indec 630 F45 = false := not_indec 630 F45 b45 rfl split45
theorem not_indec75 : indec 1050 F75 = false := not_indec 1050 F75 b75 rfl split75

end FamComposite4575

#print axioms FamComposite4575.all_memP
#print axioms FamComposite4575.sel_splits
#print axioms FamComposite4575.split45
#print axioms FamComposite4575.split75
#print axioms FamComposite4575.not_indec45
#print axioms FamComposite4575.not_indec75

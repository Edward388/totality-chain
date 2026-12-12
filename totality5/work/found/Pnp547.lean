/-
  T330 piece 547. found/Pnp547 -- the regions of all masks: the number of DNFs enters only through
  (1 + 2^-(k+1))^m (route W, algorithmic side: Impagliazzo, Matthews and Paturi 2012, Lemma 3.3).

  Splitting the regions by their masks (all of length m = |Ds|) and using Pnp546.mask_total,
      #regions * 2^((k+1) m) <= 2 cR (l+d) l * (1 + 2^(k+1))^m                    (regions_mask),
  when 4 * 16 w l <= d. Here sum over masks of B^(number of false entries) = (1 + B)^m (sum_falses).
    * falses, tf_len, sumL_app, sumL_map, sumL_mulr, sumL_mull, sum_mono, cnt_true, cnt_filt,
      sum_falses, h1, h2, regions_mask.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp546
import lib.Semi

namespace Found.Pnp547

open Found.Pnp337 (Term DNF)
open Found.Pnp339 (vs)
open Found.Pnp350 (Cst)
open Found.Pnp365 (get)
open Found.Pnp368 (NodupB eqL eqL_eq)
open Found.Pnp369 (VK cR)
open Found.Pnp373 (filtB mem_filtB nodup_filtB eqBB eqBB_eq)
open Found.Pnp439 (BL mem_bl eqBL)
open Found.Pnp442 (trues)
open Found.Pnp446 (regs)
open Found.Pnp449 (eqTR reg_len)
open Found.Pnp472 (bl_len bl_dist)
open Found.Pnp478 (sumL cntB bv part_sum)
open Found.Pnp529 (pow_mul2)
open Found.Pnp544 (pow_addM)
open Found.Pnp546 (mask_total)

def falses : List Bool -> Nat
  | [] => 0
  | true :: l => falses l
  | false :: l => falses l + 1

theorem tf_len : forall l : List Bool, trues l + falses l = l.length
  | [] => rfl
  | true :: l => by
    show trues l + 1 + falses l = l.length + 1
    rw [Nat.add_right_comm, tf_len l]
  | false :: l => by
    show trues l + (falses l + 1) = l.length + 1
    rw [<- Nat.add_assoc, tf_len l]

theorem sumL_app {α : Type} (f : α -> Nat) : forall A B : List α, sumL f (A ++ B) = sumL f A + sumL f B
  | [], B => (Nat.zero_add _).symm
  | x :: A, B => by
    show f x + sumL f (A ++ B) = f x + sumL f A + sumL f B
    rw [sumL_app f A B, Nat.add_assoc]

theorem sumL_map {α β : Type} (f : β -> Nat) (g : α -> β) : forall A : List α,
    sumL f (A.map g) = sumL (fun x => f (g x)) A
  | [] => rfl
  | x :: A => congrArg (fun z => f (g x) + z) (sumL_map f g A)

theorem sumL_mulr {α : Type} (f : α -> Nat) (c : Nat) : forall A : List α,
    sumL (fun x => f x * c) A = sumL f A * c
  | [] => (Nat.zero_mul c).symm
  | x :: A => by
    show f x * c + sumL (fun x => f x * c) A = (f x + sumL f A) * c
    rw [sumL_mulr f c A, Found.Owf3.add_mul']

theorem sumL_mull {α : Type} (c : Nat) (f : α -> Nat) : forall A : List α,
    sumL (fun x => c * f x) A = c * sumL f A
  | [] => (Nat.mul_zero c).symm
  | x :: A => by
    show c * f x + sumL (fun x => c * f x) A = c * (f x + sumL f A)
    rw [sumL_mull c f A, Found.Pnp98.mul_add']

theorem sum_mono {α : Type} (f g : α -> Nat) : forall A : List α, (forall x, x ∈ A -> f x <= g x) ->
    sumL f A <= sumL g A
  | [], _ => Nat.le_refl 0
  | x :: A, h => Nat.add_le_add (h x (List.Mem.head _)) (sum_mono f g A (fun y hy => h y (List.Mem.tail _ hy)))

theorem cnt_true {α : Type} : forall L : List α, cntB (fun _ => true) L = L.length
  | [] => rfl
  | _ :: L => by
    show 1 + cntB (fun _ => true) L = L.length + 1
    rw [cnt_true L, Nat.add_comm]

theorem cnt_filt {α : Type} (g : α -> Bool) : forall L : List α,
    cntB (fun a => true && g a) L = (filtB g L).length
  | [] => rfl
  | y :: L => by
    show bv (true && g y) + cntB (fun a => true && g a) L = (match g y with
      | true => y :: filtB g L
      | false => filtB g L).length
    rw [cnt_filt g L]
    cases g y with
    | true => exact Nat.add_comm _ _
    | false => exact Nat.zero_add _

theorem sum_falses (B : Nat) : forall m : Nat, sumL (fun mk => B ^ falses mk) (BL m) = (1 + B) ^ m
  | 0 => rfl
  | m + 1 => by
    show sumL (fun mk => B ^ falses mk) ((BL m).map (List.cons false) ++ (BL m).map (List.cons true)) =
      (1 + B) ^ m * (1 + B)
    rw [sumL_app, sumL_map, sumL_map]
    show sumL (fun x => B ^ falses x * B) (BL m) + sumL (fun x => B ^ falses x) (BL m) = (1 + B) ^ m * (1 + B)
    rw [sumL_mulr, sum_falses B m, Found.Pnp98.mul_add' ((1 + B) ^ m) 1 B, Nat.mul_one, Nat.add_comm]

theorem h1 (k a b : Nat) : (k + 1) * (a + b) = (k + 1) * a + (k + 1) * b := by lib_nat
theorem h2 (X P Q : Nat) : X * (P * Q) = X * P * Q := by lib_nat

/-- The regions of all masks. -/
theorem regions_mask (Ds : List DNF) (k l d w : Nat)
    (hA : 1 <= 16 * w * l) (h4 : 2 * (2 * (16 * w * l)) <= d)
    (hcs : forall D, D ∈ Ds -> forall tm, tm ∈ D -> Cst tm)
    (hn : forall D, D ∈ Ds -> forall tm : Term, tm ∈ D -> forall u, u ∈ vs tm -> u < l + d)
    (hw : forall D, D ∈ Ds -> forall tm, tm ∈ D -> tm.length <= w)
    (L : List ((List (Option Bool) × List (Nat × Bool)) × List Bool)) (hnd : NodupB eqTR L)
    (hmem : forall x, x ∈ L -> x.1.1 ∈ VK (l + d) l /\ (x.1.2, x.2) ∈ regs k Ds (get x.1.1)) :
    L.length * 2 ^ ((k + 1) * Ds.length) <= 2 * cR (l + d) l * (1 + 2 ^ (k + 1)) ^ Ds.length := by
  have hsoundB : forall u v : List Bool, eqBL u v = true -> u = v := eqL_eq eqBB eqBB_eq
  have hp := part_sum (fun _ => true) (fun mk x => eqBL x.2 mk) (BL Ds.length) (bl_dist Ds.length) L
    (fun x hx _ => by
      have hl := reg_len k Ds _ _ (hmem x hx).2
      refine ⟨x.2, ?_, Found.Pnp368.eqL_refl eqBB Found.Pnp373.eqBB_refl x.2⟩
      have hb := mem_bl x.2
      rw [hl] at hb
      exact hb)
    (fun x _ _ u v _ _ hu hv => (hsoundB x.2 u hu).symm.trans (hsoundB x.2 v hv))
  rw [<- cnt_true L, <- hp]
  rw [<- sumL_mulr]
  rw [<- sum_falses (2 ^ (k + 1)) Ds.length, <- sumL_mull]
  refine sum_mono _ _ _ (fun mk hmk => ?_)
  show cntB (fun a => true && eqBL a.2 mk) L * 2 ^ ((k + 1) * Ds.length) <=
    2 * cR (l + d) l * (2 ^ (k + 1)) ^ falses mk
  rw [cnt_filt]
  have hlen := bl_len Ds.length mk hmk
  rw [<- hlen, <- tf_len mk, h1, pow_addM 2, pow_mul2, Nat.mul_comm (falses mk) (k + 1), h2]
  refine Nat.mul_le_mul_right _ ?_
  exact mask_total Ds k l d w mk hA h4 hcs hn hw _ (nodup_filtB _ _ _ hnd)
    (fun x hx => hmem x (mem_filtB _ _ x hx).1) (fun x hx => hsoundB _ _ (mem_filtB _ _ x hx).2)

end Found.Pnp547

#print axioms Found.Pnp547.tf_len
#print axioms Found.Pnp547.sumL_app
#print axioms Found.Pnp547.sumL_map
#print axioms Found.Pnp547.sumL_mulr
#print axioms Found.Pnp547.sumL_mull
#print axioms Found.Pnp547.sum_mono
#print axioms Found.Pnp547.cnt_true
#print axioms Found.Pnp547.cnt_filt
#print axioms Found.Pnp547.sum_falses
#print axioms Found.Pnp547.h1
#print axioms Found.Pnp547.h2
#print axioms Found.Pnp547.regions_mask

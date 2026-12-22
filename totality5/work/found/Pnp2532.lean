/-
  T330 piece 2532. found/Pnp2532 -- W37 attack (pp), step 4a: a common nontrivial zero of low-degree F_3 sums.
  Walls avoided: as Pnp2526 (W53, bounded bottom fan-in; Tardos-Barrington 1998 Lemma 3, original checked). This is
  the core of their Lemma 3 in the cruder form that uses the sums themselves instead of their inclusion-exclusion
  combinations (the bound changes only by a constant factor in the exponent's argument): if Q_1, ..., Q_m are
  character sums over F_3 in s variables, each of degree at most d, all vanishing at 1^s, and (d + d) m < s, then
  some y with y != 1^s is a common zero (common_zero).
  Proof: 1 - Q^2 is 1 exactly where Q = 0 (Fermat over F_3, sum_oms), so the product F of the 1 - Q_i^2 is the
  indicator of the common zeros (sum_prodAll) and has degree at most (d + d) m (deg_prodAll). A finite search over
  {0,1}^s (exC, exC_true, exC_false) either finds a common zero other than 1^s, or shows F = AND_s, which has
  degree s by Pnp2526 (deg_andF): impossible since (d + d) m < s. No excluded middle: the search decides.
    * DegL, AllL, deg_mono, deg_app, deg_mulP, deg_prod, deg_scale, oms, deg_oms, prodAll, deg_prodAll, zz, allZ,
      sum_oms, sum_prodAll, chiF_ext, sumF_ext, allZ_ext, and_ext, and_all, allZ_one, exC, ExtK, or_t, or_f,
      band_t, exC_true, exC_false, low_all, common_zero.
  CIC dependence: none.
-/
import found.Pnp2528
import lib.Semi
namespace Found.Pnp2532
set_option autoImplicit false
open Found.Pnp2466
open Found.Pnp2466.Z3
open Found.Pnp2467 (xorS mulP prodL)
open Found.Pnp2468 (emb pm chiF cons shx)
open Found.Pnp2469 (E scale sumF sumF_app sumF_scale sumF_prod chiE emb_andb)
open Found.Pnp2528 (cnt cnt_xor cnt_nil low_of_cnt)

/-- Every character of L has at most d variables below s. -/
def DegL (s d : Nat) : List (Prod Z3 (Nat -> Bool)) -> Prop
  | [] => True
  | p :: L => cnt s p.2 <= d /\ DegL s d L

def AllL (P : List (Prod Z3 (Nat -> Bool)) -> Prop) : List (List (Prod Z3 (Nat -> Bool))) -> Prop
  | [] => True
  | Q :: Qs => P Q /\ AllL P Qs

theorem deg_mono (s : Nat) {d d' : Nat} (h : d <= d') : forall L : List (Prod Z3 (Nat -> Bool)), DegL s d L -> DegL s d' L
  | [], _ => trivial
  | _ :: L, hl => ⟨Nat.le_trans hl.1 h, deg_mono s h L hl.2⟩

theorem deg_app (s d : Nat) : forall A B : List (Prod Z3 (Nat -> Bool)), DegL s d A -> DegL s d B -> DegL s d (A ++ B)
  | [], _, _, hB => hB
  | _ :: A, B, hA, hB => ⟨hA.1, deg_app s d A B hA.2 hB⟩

theorem deg_mulP (s a b : Nat) (p : Prod Z3 (Nat -> Bool)) (hp : cnt s p.2 <= a) :
    forall M : List (Prod Z3 (Nat -> Bool)), DegL s b M -> DegL s (a + b) (mulP p M)
  | [], _ => trivial
  | q :: M, hM => ⟨Nat.le_trans (cnt_xor s p.2 q.2) (Nat.add_le_add hp hM.1), deg_mulP s a b p hp M hM.2⟩

theorem deg_prod (s a b : Nat) : forall L M : List (Prod Z3 (Nat -> Bool)), DegL s a L -> DegL s b M ->
    DegL s (a + b) (prodL L M)
  | [], _, _, _ => trivial
  | p :: L, M, hL, hM => deg_app s (a + b) _ _ (deg_mulP s a b p hL.1 M hM) (deg_prod s a b L M hL.2 hM)

theorem deg_scale (s d : Nat) (c : Z3) : forall L : List (Prod Z3 (Nat -> Bool)), DegL s d L -> DegL s d (scale c L)
  | [], _ => trivial
  | _ :: L, hl => ⟨hl.1, deg_scale s d c L hl.2⟩

/-- 1 - Q^2. -/
def oms (Q : List (Prod Z3 (Nat -> Bool))) : List (Prod Z3 (Nat -> Bool)) := (a1, E) :: scale a2 (prodL Q Q)

theorem deg_oms (s d : Nat) (Q : List (Prod Z3 (Nat -> Bool))) (h : DegL s d Q) : DegL s (d + d) (oms Q) :=
  ⟨by show cnt s (fun _ => false) <= d + d; rw [cnt_nil]; exact Nat.zero_le _,
   deg_scale s (d + d) a2 _ (deg_prod s d d Q Q h h)⟩

/-- The product of the 1 - Q^2. -/
def prodAll : List (List (Prod Z3 (Nat -> Bool))) -> List (Prod Z3 (Nat -> Bool))
  | [] => [(a1, E)]
  | Q :: Qs => prodL (oms Q) (prodAll Qs)

theorem deg_prodAll (s d : Nat) : forall Qs : List (List (Prod Z3 (Nat -> Bool))), AllL (DegL s d) Qs ->
    DegL s ((d + d) * Qs.length) (prodAll Qs)
  | [], _ => ⟨by show cnt s (fun _ => false) <= _; rw [cnt_nil]; exact Nat.zero_le _, trivial⟩
  | Q :: Qs, h => by
    have t := deg_prod s (d + d) ((d + d) * Qs.length) _ _ (deg_oms s d Q h.1) (deg_prodAll s d Qs h.2)
    have e : d + d + (d + d) * Qs.length = (d + d) * (Qs.length + 1) := by
      generalize d + d = a; generalize Qs.length = m; lib_nat
    rw [e] at t
    exact t

def zz : Z3 -> Bool
  | a0 => true
  | a1 => false
  | a2 => false

def allZ (s : Nat) (y : Nat -> Bool) : List (List (Prod Z3 (Nat -> Bool))) -> Bool
  | [] => true
  | Q :: Qs => zz (sumF s Q y) && allZ s y Qs

theorem sum_oms (s : Nat) (y : Nat -> Bool) (Q : List (Prod Z3 (Nat -> Bool))) :
    sumF s (oms Q) y = emb (zz (sumF s Q y)) := by
  show zadd (zmul a1 (chiF s E y)) (sumF s (scale a2 (prodL Q Q)) y) = _
  rw [chiE, sumF_scale, sumF_prod]
  generalize sumF s Q y = q
  cases q <;> rfl

theorem sum_prodAll (s : Nat) (y : Nat -> Bool) : forall Qs : List (List (Prod Z3 (Nat -> Bool))),
    sumF s (prodAll Qs) y = emb (allZ s y Qs)
  | [] => by show zadd (zmul a1 (chiF s E y)) a0 = a1; rw [chiE]; rfl
  | Q :: Qs => by
    show sumF s (prodL (oms Q) (prodAll Qs)) y = emb (zz (sumF s Q y) && allZ s y Qs)
    rw [sumF_prod, sum_oms, sum_prodAll s y Qs, emb_andb]

theorem chiF_ext : forall (n : Nat) (S x z : Nat -> Bool), (forall j, j < n -> x j = z j) -> chiF n S x = chiF n S z
  | 0, _, _, _, _ => rfl
  | n + 1, S, x, z, h => by
    show zmul (cond (S 0) (pm (x 0)) a1) (chiF n (sh S) (shx x)) = zmul (cond (S 0) (pm (z 0)) a1) (chiF n (sh S) (shx z))
    rw [h 0 (Nat.zero_lt_succ n), chiF_ext n (sh S) (shx x) (shx z) (fun j hj => h (j + 1) (Nat.succ_lt_succ hj))]

theorem sumF_ext (n : Nat) (x z : Nat -> Bool) (h : forall j, j < n -> x j = z j) :
    forall L : List (Prod Z3 (Nat -> Bool)), sumF n L x = sumF n L z
  | [] => rfl
  | p :: L => by
    show zadd (zmul p.1 (chiF n p.2 x)) (sumF n L x) = zadd (zmul p.1 (chiF n p.2 z)) (sumF n L z)
    rw [chiF_ext n p.2 x z h, sumF_ext n x z h L]

theorem allZ_ext (s : Nat) (x z : Nat -> Bool) (h : forall j, j < s -> x j = z j) :
    forall Qs : List (List (Prod Z3 (Nat -> Bool))), allZ s x Qs = allZ s z Qs
  | [] => rfl
  | Q :: Qs => by
    show (zz (sumF s Q x) && allZ s x Qs) = (zz (sumF s Q z) && allZ s z Qs)
    rw [sumF_ext s x z h Q, allZ_ext s x z h Qs]

theorem and_ext : forall (n : Nat) (x z : Nat -> Bool), (forall j, j < n -> x j = z j) ->
    Found.Pnp2468.andB n x = Found.Pnp2468.andB n z
  | 0, _, _, _ => rfl
  | n + 1, x, z, h => by
    show (x 0 && Found.Pnp2468.andB n (shx x)) = (z 0 && Found.Pnp2468.andB n (shx z))
    rw [h 0 (Nat.zero_lt_succ n), and_ext n (shx x) (shx z) (fun j hj => h (j + 1) (Nat.succ_lt_succ hj))]

theorem and_all : forall (n : Nat) (x : Nat -> Bool), Found.Pnp2468.andB n x = true -> forall j, j < n -> x j = true
  | 0, _, _, _, hj => absurd hj (Nat.not_succ_le_zero _)
  | n + 1, x, h, j, hj => by
    have h' : (x 0 && Found.Pnp2468.andB n (shx x)) = true := h
    cases e : x 0 with
    | false => rw [e] at h'; exact Bool.noConfusion h'
    | true =>
      rw [e] at h'
      cases j with
      | zero => exact e
      | succ j => exact and_all n (shx x) h' j (Nat.lt_of_succ_lt_succ hj)

theorem allZ_one (s : Nat) : forall Qs : List (List (Prod Z3 (Nat -> Bool))),
    AllL (fun Q => sumF s Q (fun _ => true) = a0) Qs -> allZ s (fun _ => true) Qs = true
  | [], _ => rfl
  | Q :: Qs, h => by
    show (zz (sumF s Q (fun _ => true)) && allZ s (fun _ => true) Qs) = true
    rw [h.1, allZ_one s Qs h.2]; rfl

theorem band_t : forall a b : Bool, (a && b) = true -> a = true /\ b = true
  | true, true, _ => ⟨rfl, rfl⟩
  | false, _, h => Bool.noConfusion h
  | true, false, h => Bool.noConfusion h

/-- Search over {0,1}^k. -/
def exC : Nat -> ((Nat -> Bool) -> Bool) -> Bool
  | 0, g => g (fun _ => false)
  | k + 1, g => exC k (fun y => g (cons false y)) || exC k (fun y => g (cons true y))

def ExtK (k : Nat) (g : (Nat -> Bool) -> Bool) : Prop :=
  forall y z : Nat -> Bool, (forall j, j < k -> y j = z j) -> g y = g z

theorem or_t : forall a b : Bool, (a || b) = true -> a = true \/ b = true
  | true, _, _ => Or.inl rfl
  | false, _, h => Or.inr h

theorem or_f : forall a b : Bool, (a || b) = false -> a = false /\ b = false
  | false, false, _ => ⟨rfl, rfl⟩
  | true, _, h => Bool.noConfusion h
  | false, true, h => Bool.noConfusion h

theorem exC_true : forall (k : Nat) (g : (Nat -> Bool) -> Bool), exC k g = true -> Exists fun y => g y = true
  | 0, _, h => ⟨_, h⟩
  | k + 1, _, h =>
    match or_t _ _ h with
    | Or.inl h1 => match exC_true k _ h1 with
      | ⟨y, hy⟩ => ⟨cons false y, hy⟩
    | Or.inr h2 => match exC_true k _ h2 with
      | ⟨y, hy⟩ => ⟨cons true y, hy⟩

theorem exC_false : forall (k : Nat) (g : (Nat -> Bool) -> Bool), ExtK k g -> exC k g = false -> forall y, g y = false
  | 0, g, he, h, y => (he y (fun _ => false) (fun _ hj => absurd hj (Nat.not_succ_le_zero _))).trans h
  | k + 1, g, he, h, y => by
    have hs := or_f _ _ h
    have e : g y = g (cons (y 0) (shx y)) := he y _ (fun j _ => by
      cases j with
      | zero => rfl
      | succ j => rfl)
    rw [e]
    have ext : forall b : Bool, ExtK k (fun y => g (cons b y)) := fun b u v huv =>
      he _ _ (fun j hj => by
        cases j with
        | zero => rfl
        | succ j => exact huv j (Nat.lt_of_succ_lt_succ hj))
    cases y 0 with
    | false => exact exC_false k _ (ext false) hs.1 (shx y)
    | true => exact exC_false k _ (ext true) hs.2 (shx y)

theorem low_all (s D : Nat) (hD : D < s) : forall L : List (Prod Z3 (Nat -> Bool)), DegL s D L -> Found.Pnp2526.AllLow s L
  | [], _ => trivial
  | p :: L, h => ⟨low_of_cnt s p.2 (Nat.lt_of_le_of_lt h.1 hD), low_all s D hD L h.2⟩

/-- **Common nontrivial zero**: character sums of degree at most d in s variables, all vanishing at 1^s, have a common
    zero other than 1^s as soon as (d + d) m < s. -/
theorem common_zero (s d : Nat) (Qs : List (List (Prod Z3 (Nat -> Bool)))) (hd : AllL (DegL s d) Qs)
    (h1 : AllL (fun Q => sumF s Q (fun _ => true) = a0) Qs) (hs : (d + d) * Qs.length < s) :
    Exists fun y : Nat -> Bool => Found.Pnp2468.andB s y = false /\ allZ s y Qs = true := by
  have he : ExtK s (fun y => (!(Found.Pnp2468.andB s y)) && allZ s y Qs) := fun y z h => by
    show ((!(Found.Pnp2468.andB s y)) && allZ s y Qs) = ((!(Found.Pnp2468.andB s z)) && allZ s z Qs)
    rw [and_ext s y z h, allZ_ext s y z h]
  cases e : exC s (fun y => (!(Found.Pnp2468.andB s y)) && allZ s y Qs) with
  | true =>
    have ⟨y, hy⟩ := exC_true s _ e
    have hb := band_t _ _ hy
    refine ⟨y, ?_, hb.2⟩
    have q := hb.1
    cases ea : Found.Pnp2468.andB s y with
    | false => rfl
    | true => rw [ea] at q; exact Bool.noConfusion q
  | false =>
    have hall := exC_false s _ he e
    apply False.elim
    apply Found.Pnp2526.deg_andF s (prodAll Qs) (low_all s _ hs _ (deg_prodAll s d Qs hd))
    intro y
    rw [sum_prodAll]
    cases ha : Found.Pnp2468.andB s y with
    | true =>
      rw [allZ_ext s y (fun _ => true) (and_all s y ha) Qs, allZ_one s Qs h1]
    | false =>
      have q := hall y
      rw [ha] at q
      have q' : allZ s y Qs = false := q
      rw [q']

end Found.Pnp2532

#print axioms Found.Pnp2532.deg_mono
#print axioms Found.Pnp2532.deg_app
#print axioms Found.Pnp2532.deg_mulP
#print axioms Found.Pnp2532.deg_prod
#print axioms Found.Pnp2532.deg_scale
#print axioms Found.Pnp2532.deg_oms
#print axioms Found.Pnp2532.deg_prodAll
#print axioms Found.Pnp2532.sum_oms
#print axioms Found.Pnp2532.sum_prodAll
#print axioms Found.Pnp2532.chiF_ext
#print axioms Found.Pnp2532.sumF_ext
#print axioms Found.Pnp2532.allZ_ext
#print axioms Found.Pnp2532.and_ext
#print axioms Found.Pnp2532.and_all
#print axioms Found.Pnp2532.allZ_one
#print axioms Found.Pnp2532.band_t
#print axioms Found.Pnp2532.or_t
#print axioms Found.Pnp2532.or_f
#print axioms Found.Pnp2532.exC_true
#print axioms Found.Pnp2532.exC_false
#print axioms Found.Pnp2532.low_all
#print axioms Found.Pnp2532.common_zero

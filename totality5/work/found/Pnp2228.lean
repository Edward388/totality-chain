/-
  T330 piece 2228. found/Pnp2228 -- tools for the multilinear Schwartz-Zippel bound on mleR (gap
  reduction, window 5 side: the soundness of the weighted cube sum).

  sumN g l sums g over the list l; cnt turns a Boolean into 0 or 1; cntL p l counts the elements with
  p true. zc deq els m P counts the points of els^m where P is zero, with a zero test deq (a parameter;
  only deq a = true <-> a = zero is used). zc respects pointwise equality (zc_congr) and is at most
  |els|^m (zc_le). mleR is linear in the table (mle_lin). A line a + x (b - a) through (a, b) not both zero
  has at most one root: two roots are equal (root_uniq, NoZD), so over a list of distinct points the
  roots number at most one (cnt_one).
    * sumN, cnt, cntL, zc, sumN_congr, zc_congr, cnt_le, sumN_le, zc_le, mle_lin, eLine, line_diff,
      sub_zero_eq, root_uniq, PwNe, cntL_zero, cnt_one.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2227
import lib.RingTac

namespace Found.Pnp2228

set_option autoImplicit false

open DetChain
open Found.Pnp237 (Mem)
open Found.Pnp2226 (mleR eqF)

def sumN {β : Type} (g : β -> Nat) : List β -> Nat
  | [] => 0
  | x :: l => g x + sumN g l

def cnt : Bool -> Nat
  | true => 1
  | false => 0

def cntL {β : Type} (p : β -> Bool) (l : List β) : Nat := sumN (fun x => cnt (p x)) l

variable {R : Type} (K : CRing R)

/-- The number of points of els^m where P is zero. -/
def zc (deq : R -> Bool) (els : List R) : Nat -> (List R -> R) -> Nat
  | 0, P => cnt (deq (P []))
  | m + 1, P => sumN (fun x => zc deq els m (fun xs => P (x :: xs))) els

theorem sumN_congr {β : Type} (g g' : β -> Nat) (h : forall x, g x = g' x) : forall l : List β, sumN g l = sumN g' l
  | [] => rfl
  | x :: l => by
    show g x + sumN g l = g' x + sumN g' l
    rw [h x, sumN_congr g g' h l]

theorem zc_congr (deq : R -> Bool) (els : List R) : forall (m : Nat) (P P' : List R -> R),
    (forall xs, P xs = P' xs) -> zc deq els m P = zc deq els m P'
  | 0, P, P', h => by
    show cnt (deq (P [])) = cnt (deq (P' []))
    rw [h []]
  | m + 1, P, P', h =>
    sumN_congr _ _ (fun x => zc_congr deq els m (fun xs => P (x :: xs)) (fun xs => P' (x :: xs)) (fun xs => h _)) els

theorem cnt_le : forall b : Bool, cnt b <= 1
  | true => Nat.le_refl 1
  | false => Nat.zero_le 1

theorem sumN_le {β : Type} (g : β -> Nat) (B : Nat) (h : forall x, g x <= B) : forall l : List β, sumN g l <= l.length * B
  | [] => Nat.le_of_eq (Nat.zero_mul B).symm
  | x :: l => by
    show g x + sumN g l <= (l.length + 1) * B
    rw [Nat.succ_mul, Nat.add_comm (l.length * B) B]
    exact Nat.add_le_add (h x) (sumN_le g B h l)

theorem zc_le (deq : R -> Bool) (els : List R) : forall (m : Nat) (P : List R -> R), zc deq els m P <= els.length ^ m
  | 0, P => cnt_le (deq (P []))
  | m + 1, P => by
    show sumN (fun x => zc deq els m (fun xs => P (x :: xs))) els <= els.length ^ (m + 1)
    rw [Nat.pow_succ, Nat.mul_comm]
    exact sumN_le _ _ (fun x => zc_le deq els m _) els

theorem mle_lin (a c : R) : forall (m : Nat) (g h : List Bool -> R) (xs : List R),
    mleR K m (fun y => K.add (K.mul a (g y)) (K.mul c (h y))) xs =
      K.add (K.mul a (mleR K m g xs)) (K.mul c (mleR K m h xs))
  | 0, _, _, _ => rfl
  | _ + 1, _, _, [] => by
    show K.zero = K.add (K.mul a K.zero) (K.mul c K.zero)
    rw [mul_zero K, mul_zero K, K.zero_add]
  | m + 1, g, h, x :: xs => by
    show K.add (K.mul (eqF K x false) (mleR K m (fun y => K.add (K.mul a (g (false :: y))) (K.mul c (h (false :: y)))) xs))
        (K.mul (eqF K x true) (mleR K m (fun y => K.add (K.mul a (g (true :: y))) (K.mul c (h (true :: y)))) xs)) =
      K.add (K.mul a (K.add (K.mul (eqF K x false) (mleR K m (fun y => g (false :: y)) xs))
          (K.mul (eqF K x true) (mleR K m (fun y => g (true :: y)) xs))))
        (K.mul c (K.add (K.mul (eqF K x false) (mleR K m (fun y => h (false :: y)) xs))
          (K.mul (eqF K x true) (mleR K m (fun y => h (true :: y)) xs))))
    rw [mle_lin a c m (fun y => g (false :: y)) (fun y => h (false :: y)) xs,
      mle_lin a c m (fun y => g (true :: y)) (fun y => h (true :: y)) xs]
    lib_ring

/-- The line through (A, B): its value at x. -/
def eLine (A B x : R) : R := K.add (K.mul (eqF K x false) A) (K.mul (eqF K x true) B)

theorem line_diff (A B x1 x2 : R) :
    K.mul (K.add x1 (K.neg x2)) (K.add B (K.neg A)) = K.add (eLine K A B x1) (K.neg (eLine K A B x2)) := by
  show K.mul (K.add x1 (K.neg x2)) (K.add B (K.neg A)) =
    K.add (K.add (K.mul (K.add K.one (K.neg x1)) A) (K.mul x1 B))
      (K.neg (K.add (K.mul (K.add K.one (K.neg x2)) A) (K.mul x2 B)))
  lib_ring

theorem line_same (A x : R) : eLine K A A x = A := by
  show K.add (K.mul (K.add K.one (K.neg x)) A) (K.mul x A) = A
  lib_ring

theorem sub_zero_eq (u v : R) (h : K.add u (K.neg v) = K.zero) : u = v :=
  (neg_unique K u (K.neg v) h).trans (neg_neg' K v)

theorem root_uniq (hK : NoZD K) (A B x1 x2 : R) (h1 : eLine K A B x1 = K.zero) (h2 : eLine K A B x2 = K.zero) :
    x1 = x2 \/ (A = K.zero /\ B = K.zero) := by
  have hd := line_diff K A B x1 x2
  rw [h1, h2, K.add_neg K.zero] at hd
  cases hK _ _ hd with
  | inl a => exact Or.inl (sub_zero_eq K x1 x2 a)
  | inr b =>
    have e : B = A := sub_zero_eq K B A b
    have hA : A = K.zero := by
      have l := line_same K A x1
      rw [<- e] at h1
      rw [e] at h1
      exact l.symm.trans h1
    exact Or.inr (And.intro hA (e.trans hA))

/-- Pairwise distinct. -/
def PwNe : List R -> Prop
  | [] => True
  | x :: l => (forall y, Mem y l -> Not (x = y)) /\ PwNe l

theorem cntL_zero (p : R -> Bool) : forall l : List R, (forall y, Mem y l -> p y = false) -> cntL p l = 0
  | [], _ => rfl
  | x :: l, h => by
    show cnt (p x) + cntL p l = 0
    rw [h x (Or.inl rfl), cntL_zero p l (fun y hy => h y (Or.inr hy))]
    rfl

theorem cnt_one (p : R -> Bool) : forall l : List R,
    (forall x1 x2, Mem x1 l -> Mem x2 l -> p x1 = true -> p x2 = true -> x1 = x2) -> PwNe l -> cntL p l <= 1
  | [], _, _ => Nat.zero_le 1
  | x :: l, hu, hd => by
    show cnt (p x) + cntL p l <= 1
    cases hpx : p x with
    | true =>
      have z : cntL p l = 0 := cntL_zero p l (fun y hy => by
        cases hpy : p y with
        | false => rfl
        | true => exact False.elim (hd.1 y hy (hu x y (Or.inl rfl) (Or.inr hy) hpx hpy)))
      rw [z]
      exact Nat.le_refl 1
    | false =>
      show 0 + cntL p l <= 1
      rw [Nat.zero_add]
      exact cnt_one p l (fun x1 x2 h1 h2 => hu x1 x2 (Or.inr h1) (Or.inr h2)) hd.2

end Found.Pnp2228

#print axioms Found.Pnp2228.sumN
#print axioms Found.Pnp2228.cnt
#print axioms Found.Pnp2228.cntL
#print axioms Found.Pnp2228.zc
#print axioms Found.Pnp2228.sumN_congr
#print axioms Found.Pnp2228.zc_congr
#print axioms Found.Pnp2228.cnt_le
#print axioms Found.Pnp2228.sumN_le
#print axioms Found.Pnp2228.zc_le
#print axioms Found.Pnp2228.mle_lin
#print axioms Found.Pnp2228.eLine
#print axioms Found.Pnp2228.line_diff
#print axioms Found.Pnp2228.line_same
#print axioms Found.Pnp2228.sub_zero_eq
#print axioms Found.Pnp2228.root_uniq
#print axioms Found.Pnp2228.PwNe
#print axioms Found.Pnp2228.cntL_zero
#print axioms Found.Pnp2228.cnt_one

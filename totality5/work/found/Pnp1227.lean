/-
  T330 piece 1227. found/Pnp1227 -- edge levels and a light level (route (a)-2, step (vii), PNP_MAP
  note 91 progress 24, step S3 of the PPST segregator theorem: with block maps bk l (l = 0, 1, ...)
  where equal blocks at level l stay equal at level l + 1, an edge (u, v) is separated at level l
  when bk l u and bk l v differ; its class is the coarsest separating level below K (isC). The
  classes of one edge add up to at most 1 (cls_sum), so the class counts of the edges into the
  vertices below N over the pages add up to at most r N (cls_total), and some level below K carries at
  most a 1/K share (light)).

  sep, sepK, isC, ec, ecl; ib_and_not, cls_tel, ib_le1, cls_sum, ec_sum, sumF_one, cls_total, light.
    * isC, ecl; cls_sum, cls_total, light.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1226

namespace Found.Pnp1227

open Found.Pnp677 (sumF argm min_avg)
open Found.Pnp678 (sum_congr sumF_add beq_self)
open Found.Pnp1223 (ib)
open Found.Pnp1225 (sum_swap sum_le sum_one)
open Found.Pnp1226 (sumG sum_sumG sumG_le sumG_const)

/-- Separated at level l. -/
def sep (bk : Nat -> Nat -> Nat) (l u v : Nat) : Bool := !(Nat.beq (bk l u) (bk l v))

/-- Separated at a level l below K. -/
def sepK (bk : Nat -> Nat -> Nat) (K l u v : Nat) : Bool := Nat.blt l K && sep bk l u v

/-- The class of (u, v) is l: separated at l, not at l + 1 below K. -/
def isC (bk : Nat -> Nat -> Nat) (K l u v : Nat) : Bool := sepK bk K l u v && !(sepK bk K (l + 1) u v)

/-- The class-l count of the edge of page pg into v. -/
def ec (bk : Nat -> Nat -> Nat) (K l v : Nat) (pg : Nat -> Option Nat) : Nat :=
  match pg v with
  | none => 0
  | some u => ib (isC bk K l u v)

/-- The number of class-l edges into the vertices below N. -/
def ecl (G : List (Nat -> Option Nat)) (bk : Nat -> Nat -> Nat) (K N l : Nat) : Nat :=
  sumF (fun v => sumG (fun pg => ec bk K l v pg) G) N

theorem ib_and_not (a b : Bool) (h : b = true -> a = true) : ib (a && !b) + ib b = ib a := by
  cases b with
  | true => rw [h rfl]; rfl
  | false => cases a <;> rfl

/-- Telescoping: the classes below n plus separation at n give separation at 0. -/
theorem cls_tel (bk : Nat -> Nat -> Nat) (K u v : Nat)
    (hn : forall l, sepK bk K (l + 1) u v = true -> sepK bk K l u v = true) :
    forall n, sumF (fun l => ib (isC bk K l u v)) n + ib (sepK bk K n u v) = ib (sepK bk K 0 u v)
  | 0 => Nat.zero_add _
  | n + 1 => by
    show sumF (fun l => ib (isC bk K l u v)) n + ib (isC bk K n u v) + ib (sepK bk K (n + 1) u v) = _
    rw [Nat.add_assoc]
    show sumF (fun l => ib (isC bk K l u v)) n + (ib (sepK bk K n u v && !(sepK bk K (n + 1) u v)) +
      ib (sepK bk K (n + 1) u v)) = _
    rw [ib_and_not _ _ (hn n)]
    exact cls_tel bk K u v hn n

theorem ib_le1 (b : Bool) : ib b <= 1 := by
  cases b with
  | true => exact Nat.le_refl 1
  | false => exact Nat.zero_le 1

theorem cls_sum (bk : Nat -> Nat -> Nat) (K u v : Nat)
    (hn : forall l, sepK bk K (l + 1) u v = true -> sepK bk K l u v = true) (n : Nat) :
    sumF (fun l => ib (isC bk K l u v)) n <= 1 :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_of_eq (cls_tel bk K u v hn n)) (ib_le1 _))

theorem ec_sum (bk : Nat -> Nat -> Nat) (K v : Nat) (pg : Nat -> Option Nat)
    (hn : forall l u, sepK bk K (l + 1) u v = true -> sepK bk K l u v = true) (n : Nat) :
    sumF (fun l => ec bk K l v pg) n <= 1 := by
  cases e : pg v with
  | none =>
    have z : forall n, sumF (fun l => ec bk K l v pg) n = 0 := fun n => zs e n
    rw [z n]; exact Nat.zero_le 1
  | some u =>
    have c : sumF (fun l => ec bk K l v pg) n = sumF (fun l => ib (isC bk K l u v)) n :=
      sum_congr n (fun l => by show (match pg v with | none => 0 | some u => ib (isC bk K l u v)) = _; rw [e])
    rw [c]; exact cls_sum bk K u v (fun l => hn l u) n
where zs (e : pg v = none) : forall n, sumF (fun l => ec bk K l v pg) n = 0
  | 0 => rfl
  | n + 1 => by
    show sumF (fun l => ec bk K l v pg) n + ec bk K n v pg = 0
    rw [zs e n]
    show 0 + (match pg v with | none => 0 | some u => ib (isC bk K n u v)) = 0
    rw [e]
    rfl

theorem sumF_one : forall N, sumF (fun _ => 1) N = N
  | 0 => rfl
  | N + 1 => by show sumF (fun _ => 1) N + 1 = N + 1; rw [sumF_one N]

/-- All classes below K together: at most r N edges. -/
theorem cls_total (G : List (Nat -> Option Nat)) (bk : Nat -> Nat -> Nat) (K N : Nat)
    (hn : forall l u v, sepK bk K (l + 1) u v = true -> sepK bk K l u v = true) :
    sumF (fun l => ecl G bk K N l) K <= G.length * N := by
  have e1 : sumF (fun l => ecl G bk K N l) K =
      sumF (fun v => sumG (fun pg => sumF (fun l => ec bk K l v pg) K) G) N := by
    show sumF (fun l => sumF (fun v => sumG (fun pg => ec bk K l v pg) G) N) K = _
    rw [<- sum_swap (fun l v => sumG (fun pg => ec bk K l v pg) G) K N]
    exact sum_congr N (fun v => sum_sumG (fun pg l => ec bk K l v pg) K G)
  rw [e1]
  have h2 : sumF (fun v => sumG (fun pg => sumF (fun l => ec bk K l v pg) K) G) N <=
      sumF (fun _ => G.length * 1) N :=
    sum_le _ _ (fun v => Nat.le_trans (sumG_le _ (fun _ => 1) G (fun pg _ => ec_sum bk K v pg (fun l u => hn l u v) K))
      (Nat.le_of_eq (sumG_const 1 G))) N
  refine Nat.le_trans h2 (Nat.le_of_eq ?_)
  rw [Nat.mul_one, Nat.mul_comm]
  exact mulS N
where mulS : forall N, sumF (fun _ => G.length) N = N * G.length
  | 0 => (Nat.zero_mul _).symm
  | N + 1 => by show sumF (fun _ => G.length) N + G.length = (N + 1) * G.length; rw [mulS N, Found.Pnp1222.e_cm, Nat.add_comm]

/-- Some level below K + 1 has at most a 1/(K+1) share of the edges. -/
theorem light (G : List (Nat -> Option Nat)) (bk : Nat -> Nat -> Nat) (K N : Nat)
    (hn : forall l u v, sepK bk (K + 1) (l + 1) u v = true -> sepK bk (K + 1) l u v = true) :
    Exists fun l => l < K + 1 /\ (K + 1) * ecl G bk (K + 1) N l <= G.length * N :=
  ⟨argm (fun l => ecl G bk (K + 1) N l) K, (min_avg _ K).1,
    Nat.le_trans (min_avg (fun l => ecl G bk (K + 1) N l) K).2 (cls_total G bk (K + 1) N hn)⟩

end Found.Pnp1227
#print axioms Found.Pnp1227.ib_and_not
#print axioms Found.Pnp1227.cls_tel
#print axioms Found.Pnp1227.ib_le1
#print axioms Found.Pnp1227.cls_sum
#print axioms Found.Pnp1227.ec_sum
#print axioms Found.Pnp1227.sumF_one
#print axioms Found.Pnp1227.cls_total
#print axioms Found.Pnp1227.light

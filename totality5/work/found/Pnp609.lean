/-
  T330 piece 609. found/Pnp609 -- the loop steps of the whole counting algorithm (route W,
  algorithmic side).

  loopQS is Pnp603.workQS with the base leaves costN replaced by the base loop steps loopN
  (Pnp608). The sums over the IMP-style trees are monotone in the leaf calls everywhere
  (procN_mono0, sumQT_mono0) and linear in a constant factor (sumQT_mul), so
      loopQS <= 2 * workQS                                                    (loopQS_le),
  and with Pnp606.imp_exp the loop steps of the counting algorithm are below 2^n by a factor
  exponential in n (loop_exp).
    * tSum_mono0, procN_mono0, sumQT_mono0, sumQT_mul, sum_mono0, ldist2, sum_mul2, loopQS, loopQS_le, m2, loop_exp.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp608
import found.Pnp606
import lib.Semi

namespace Found.Pnp609

open Found.Pnp9 (pow2)
open Found.Pnp327 (upd)
open Found.Pnp337 (DNF)
open Found.Pnp339 (DT ct)
open Found.Pnp364 (fsts)
open Found.Pnp365 (get vecFrom)
open Found.Pnp366 (stars)
open Found.Pnp383 (LC)
open Found.Pnp384 (Lay)
open Found.Pnp385 (lvD)
open Found.Pnp387 (AllT)
open Found.Pnp422 (ht)
open Found.Pnp439 (BL)
open Found.Pnp461 (pre)
open Found.Pnp469 (Ok)
open Found.Pnp471 (fill)
open Found.Pnp478 (sumL)
open Found.Pnp526 (costN)
open Found.Pnp535 (dv)
open Found.Pnp536 (Dc)
open Found.Pnp557 (tSum stepN)
open Found.Pnp571 (lpath)
open Found.Pnp572 (full)
open Found.Pnp591 (procN sumQT)
open Found.Pnp593 (procN_congr)
open Found.Pnp596 (selQ)
open Found.Pnp598 (nxQ)
open Found.Pnp601 (tS_st tS_sf tS_nn tSum_mul procN_mul)
open Found.Pnp603 (workQS)
open Found.Pnp606 (imp_exp)
open Found.Pnp608 (loopN loopN_le)

theorem tSum_mono0 (g g' : (Nat -> Option Bool) -> Nat) (H : forall r, g r <= g' r) :
    forall (T : DT) (rho : Nat -> Option Bool), tSum g T rho <= tSum g' T rho
  | .leaf _, rho => H rho
  | .node v l t, rho => by
    cases e : rho v with
    | some b =>
      cases b with
      | true => rw [tS_st g rho v l t e, tS_st g' rho v l t e]; exact tSum_mono0 g g' H t rho
      | false => rw [tS_sf g rho v l t e, tS_sf g' rho v l t e]; exact tSum_mono0 g g' H l rho
    | none =>
      rw [tS_nn g rho v l t e, tS_nn g' rho v l t e]
      exact Nat.add_le_add (tSum_mono0 g g' H l _) (tSum_mono0 g g' H t _)

theorem procN_mono0 (k : Nat) (D : DNF) (c c' : (Nat -> Option Bool) -> Nat) (H : forall r, c r <= c' r) :
    forall (f : Nat) (rho : Nat -> Option Bool), procN k D c f rho <= procN k D c' f rho
  | 0, rho => H rho
  | f + 1, rho => by
    show stepN (Nat.ble (ht (ct D rho)) k) (c rho)
        (tSum (fun r => procN k D c f r) (full (fsts (lpath (ct D rho)))) rho) <=
      stepN (Nat.ble (ht (ct D rho)) k) (c' rho)
        (tSum (fun r => procN k D c' f r) (full (fsts (lpath (ct D rho)))) rho)
    cases Nat.ble (ht (ct D rho)) k with
    | true => exact H rho
    | false => exact tSum_mono0 _ _ (fun r => procN_mono0 k D c c' H f r) _ rho

theorem sumQT_mono0 (g g' : List DT -> (Nat -> Option Bool) -> Nat) (H : forall Ts r, g Ts r <= g' Ts r)
    (k fuel : Nat) : forall (Ds : List DNF) (acc : List DT) (rho : Nat -> Option Bool),
      sumQT g k fuel Ds acc rho <= sumQT g' k fuel Ds acc rho
  | [], acc, rho => H acc rho
  | D :: Ds, acc, rho => procN_mono0 k D _ _ (fun r => sumQT_mono0 g g' H k fuel Ds (acc ++ [ct D r]) r) fuel rho

theorem sumQT_mul (B : Nat) (g : List DT -> (Nat -> Option Bool) -> Nat) (k fuel : Nat) :
    forall (Ds : List DNF) (acc : List DT) (rho : Nat -> Option Bool),
      sumQT (fun Ts r => B * g Ts r) k fuel Ds acc rho = B * sumQT g k fuel Ds acc rho
  | [], _, _ => rfl
  | D :: Ds, acc, rho => by
    show procN k D (fun r => sumQT (fun Ts r => B * g Ts r) k fuel Ds (acc ++ [ct D r]) r) fuel rho =
      B * procN k D (fun r => sumQT g k fuel Ds (acc ++ [ct D r]) r) fuel rho
    rw [procN_congr k D _ (fun r => B * sumQT g k fuel Ds (acc ++ [ct D r]) r)
      (fun r => sumQT_mul B g k fuel Ds (acc ++ [ct D r]) r), procN_mul]

theorem sum_mono0 {α : Type} (f g : α -> Nat) (H : forall x, f x <= g x) : forall X : List α, sumL f X <= sumL g X
  | [] => Nat.le_refl 0
  | x :: X => Nat.add_le_add (H x) (sum_mono0 f g H X)

theorem ldist2 (x y : Nat) : 2 * x + 2 * y = 2 * (x + y) := by lib_nat

theorem sum_mul2 {α : Type} (f : α -> Nat) : forall X : List α, sumL (fun x => 2 * f x) X = 2 * sumL f X
  | [] => rfl
  | x :: X => by
    show 2 * f x + sumL (fun x => 2 * f x) X = 2 * (f x + sumL f X)
    rw [sum_mul2 f X, ldist2]

/-- The loop steps of the counting algorithm at the base. -/
def loopQS (k fuel : Nat) (L D : Nat -> Nat) : Nat -> Bool -> LC -> Nat -> Nat
  | 0, _, f, n => loopN n [] f
  | t + 1, b, f, n => sumL (fun bs => sumQT (fun Ts s => loopQS k fuel L D t b (nxQ t b f n Ts s) (stars (vecFrom s 0 n)))
      k fuel (lvD (pre (t + 1) b f)) []
      (get (fill (selQ (fun _ => DT.leaf false) k fuel (lvD (pre (t + 1) b f)) (L n) (D n)) bs))) (BL (D n))

theorem loopQS_le (k fuel : Nat) (L D : Nat -> Nat) :
    forall (t : Nat) (b : Bool) (f : LC) (n : Nat), loopQS k fuel L D t b f n <= 2 * workQS k fuel L D t b f n
  | 0, _, f, n => loopN_le n [] f
  | t + 1, b, f, n => by
    show sumL (fun bs => sumQT (fun Ts s => loopQS k fuel L D t b (nxQ t b f n Ts s) (stars (vecFrom s 0 n)))
      k fuel (lvD (pre (t + 1) b f)) []
      (get (fill (selQ (fun _ => DT.leaf false) k fuel (lvD (pre (t + 1) b f)) (L n) (D n)) bs))) (BL (D n)) <=
      2 * sumL (fun bs => sumQT (fun Ts s => workQS k fuel L D t b (nxQ t b f n Ts s) (stars (vecFrom s 0 n)))
      k fuel (lvD (pre (t + 1) b f)) []
      (get (fill (selQ (fun _ => DT.leaf false) k fuel (lvD (pre (t + 1) b f)) (L n) (D n)) bs))) (BL (D n))
    rw [← sum_mul2]
    refine sum_mono0 _ _ (fun bs => ?_) _
    exact Nat.le_trans
      (sumQT_mono0 _ (fun Ts s => 2 * workQS k fuel L D t b (nxQ t b f n Ts s) (stars (vecFrom s 0 n)))
        (fun Ts s => loopQS_le k fuel L D t b _ _) k fuel _ [] _)
      (Nat.le_of_eq (sumQT_mul 2 _ k fuel _ [] _))

theorem m2 (W X : Nat) : 2 * W * X = 2 * (W * X) := by lib_nat

/-- The loop steps of the counting algorithm are below 2^n by a factor exponential in n. -/
theorem loop_exp (k : Nat) (t : Nat) (b : Bool) (f : LC) (n M q m d : Nat) (hl : Lay (t + 1) b f)
    (hO : AllT (Ok n k) f) (hM : (lvD f).length <= M) (hq1 : 1 <= q) (hq : M + 1 <= q ^ (k + 1))
    (hd : 1 + d = pow2 (k + 2)) (hn : (64 * q * (k + 1) + 1) ^ (t + 1) * ((k + 2) * m) <= n) :
    Exists fun q' => m <= q' /\
      loopQS k n (dv (64 * q * (k + 1) + 1)) (Dc (64 * q * (k + 1) + 1)) (t + 1) b f n * (d + 1) ^ q' <=
        2 * (2 ^ (t + 1) * 2 * 2 ^ n * d ^ q') := by
  obtain ⟨q', h1, h2⟩ := imp_exp k t b f n M q m d hl hO hM hq1 hq hd hn
  refine ⟨q', h1, Nat.le_trans (Nat.mul_le_mul_right _ (loopQS_le k n _ _ (t + 1) b f n)) ?_⟩
  rw [m2]
  exact Nat.mul_le_mul_left 2 h2

end Found.Pnp609

#print axioms Found.Pnp609.tSum_mono0
#print axioms Found.Pnp609.procN_mono0
#print axioms Found.Pnp609.sumQT_mono0
#print axioms Found.Pnp609.sumQT_mul
#print axioms Found.Pnp609.sum_mono0
#print axioms Found.Pnp609.ldist2
#print axioms Found.Pnp609.sum_mul2
#print axioms Found.Pnp609.loopQS_le
#print axioms Found.Pnp609.m2
#print axioms Found.Pnp609.loop_exp

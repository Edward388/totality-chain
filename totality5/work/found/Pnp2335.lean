/-
  T330 piece 2335. found/Pnp2335 -- the Batcher network does O(N log^2 N) element operations (cell 3, step count of
  the local record check).

  Lengths: evn/odd split a list (len_eo), the comparator layer cmp, the merge mrg and the sort srtB keep the total
  length (len_cmp, len_mrg, len_srtB), takeN/dropN split it (len_td). Costs: cM k a b counts the element operations of
  mrg k a b (each level splits and recombines the lists once), cS k l those of srtB k l. Bounds:
    cM_le : cM k a b + 1 <= (k + 1) (2 (|a| + |b|)) + 2^(k+1),
    cS_le : cS k l + 1 <= (k + 1)^2 (2 |l| + 2^(k+1)),
  so for |l| = 2^k the sort costs at most 4 (k+1)^2 2^k = O(N log^2 N) element operations. A register program that
  carries each element operation out in time proportional to the key length then runs the sorted record check in
  time O(N log^2 N) times the key length.
    * len_eo, len_cmp, len_mrg, len_td, len_srtB, cM, cS, ar_m0, ar_m1, cM_le, ar_s0, ar_s1, cS_le.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2311
import found.Pnp650
import lib.Semi

namespace Found.Pnp2335

set_option autoImplicit false

open Found.Pnp2311 (evn odd cmp mrg mn mx takeN dropN srtB add4)
open Found.Pnp650 (len_app)

theorem len_eo : forall l : List Nat, (evn l).length + (odd l).length = l.length
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: l => by
    show ((evn l).length + 1) + ((odd l).length + 1) = (l.length + 1) + 1
    rw [<- len_eo l]
    lib_nat

theorem len_cmp : forall (o e : List Nat), (cmp o e).length = o.length + e.length
  | [], e => (Nat.zero_add _).symm
  | _ :: _, [] => rfl
  | _ :: os, _ :: es => by
    show (cmp os es).length + 1 + 1 = (os.length + 1) + (es.length + 1)
    rw [len_cmp os es]
    lib_nat

theorem len_mrg : forall (k : Nat) (a b : List Nat), (mrg k a b).length = a.length + b.length
  | 0, [], b => (Nat.zero_add _).symm
  | 0, [_], [] => rfl
  | 0, [_], [_] => rfl
  | 0, [a], b1 :: b2 :: bs => len_app [a] (b1 :: b2 :: bs)
  | 0, a1 :: a2 :: as, b => by
    show (as ++ b).length + 1 + 1 = (as.length + 1 + 1) + b.length
    rw [len_app]
    lib_nat
  | k + 1, a, b => by
    have hE := len_mrg k (evn a) (evn b)
    have hO := len_mrg k (odd a) (odd b)
    have hs : ((evn a).length + (evn b).length) + ((odd a).length + (odd b).length) = a.length + b.length := by
      rw [add4, len_eo, len_eo]
    show (match mrg k (evn a) (evn b) with
      | [] => mrg k (odd a) (odd b)
      | e :: es => e :: cmp (mrg k (odd a) (odd b)) es).length = _
    revert hE
    cases mrg k (evn a) (evn b) with
    | nil =>
      intro h0
      show (mrg k (odd a) (odd b)).length = _
      rw [hO, <- hs, <- h0]
      exact (Nat.zero_add _).symm
    | cons e es =>
      intro h1
      show (cmp (mrg k (odd a) (odd b)) es).length + 1 = _
      rw [len_cmp, hO, <- hs, <- h1]
      show (odd a).length + (odd b).length + es.length + 1 = es.length + 1 + ((odd a).length + (odd b).length)
      lib_nat

theorem len_td : forall (n : Nat) (l : List Nat), (takeN n l).length + (dropN n l).length = l.length
  | 0, l => Nat.zero_add _
  | _ + 1, [] => rfl
  | n + 1, _ :: l => by
    show (takeN n l).length + 1 + (dropN n l).length = l.length + 1
    rw [<- len_td n l]
    lib_nat

theorem len_srtB : forall (k : Nat) (l : List Nat), (srtB k l).length = l.length
  | 0, _ => rfl
  | k + 1, l => by
    show (mrg k (srtB k (takeN (2 ^ k) l)) (srtB k (dropN (2 ^ k) l))).length = l.length
    rw [len_mrg, len_srtB k, len_srtB k, len_td]

/-- Element operations of the merge. -/
def cM : Nat -> List Nat -> List Nat -> Nat
  | 0, a, b => a.length + b.length + 1
  | k + 1, a, b => 2 * (a.length + b.length) + 1 + cM k (evn a) (evn b) + cM k (odd a) (odd b)

/-- Element operations of the sort. -/
def cS : Nat -> List Nat -> Nat
  | 0, l => l.length + 1
  | k + 1, l => l.length + cS k (takeN (2 ^ k) l) + cS k (dropN (2 ^ k) l) +
      cM k (srtB k (takeN (2 ^ k) l)) (srtB k (dropN (2 ^ k) l))

theorem ar_m0 (S : Nat) : S + 1 + 1 <= (0 + 1) * (2 * S) + 2 := by
  have e : (0 + 1) * (2 * S) + 2 = (S + 1 + 1) + S := by lib_nat
  rw [e]
  exact Nat.le_add_right _ _

theorem ar_m1 (S Se So E O k X : Nat) (hs : Se + So = S) (h1 : E + 1 <= (k + 1) * (2 * Se) + X)
    (h2 : O + 1 <= (k + 1) * (2 * So) + X) :
    2 * S + 1 + E + O + 1 <= (k + 1 + 1) * (2 * S) + X * 2 := by
  have e1 : 2 * S + 1 + E + O + 1 = 2 * S + (E + 1) + (O + 1) := by lib_nat
  rw [e1]
  refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left h1 _) h2) (Nat.le_of_eq ?_)
  rw [<- hs]
  lib_nat

theorem cM_le : forall (k : Nat) (a b : List Nat), cM k a b + 1 <= (k + 1) * (2 * (a.length + b.length)) + 2 ^ (k + 1)
  | 0, a, b => ar_m0 (a.length + b.length)
  | k + 1, a, b => by
    have h1 := cM_le k (evn a) (evn b)
    have h2 := cM_le k (odd a) (odd b)
    have hs : ((evn a).length + (evn b).length) + ((odd a).length + (odd b).length) = a.length + b.length := by
      rw [add4, len_eo, len_eo]
    exact ar_m1 _ _ _ _ _ k (2 ^ (k + 1)) hs h1 h2

theorem ar_s0 (n : Nat) : n + 1 + 1 <= (0 + 1) * (0 + 1) * (2 * n + 2 ^ (0 + 1)) := by
  have e : (0 + 1) * (0 + 1) * (2 * n + 2 ^ (0 + 1)) = (n + 1 + 1) + n := by
    show (0 + 1) * (0 + 1) * (2 * n + 2) = (n + 1 + 1) + n
    lib_nat
  rw [e]
  exact Nat.le_add_right _ _

theorem ar_s1 (n nT nD T D M k X : Nat) (hn : nT + nD = n) (hT : T + 1 <= (k + 1) * (k + 1) * (2 * nT + X))
    (hD : D + 1 <= (k + 1) * (k + 1) * (2 * nD + X)) (hM : M + 1 <= (k + 1) * (2 * n) + X) :
    n + T + D + M + 1 <= (k + 1 + 1) * (k + 1 + 1) * (2 * n + X * 2) := by
  have e1 : (k + 1 + 1) * (k + 1 + 1) * (2 * n + X * 2) =
      (n + ((k + 1) * (k + 1) * (2 * nT + X) + (k + 1) * (k + 1) * (2 * nD + X)) + ((k + 1) * (2 * n) + X)) +
        ((2 * k + 3) * n + (4 * k + 5) * X) := by
    rw [<- hn]
    lib_nat
  rw [e1]
  refine Nat.le_trans ?_ (Nat.le_add_right _ _)
  have e2 : n + T + D + M + 1 <= n + ((T + 1) + (D + 1)) + (M + 1) := by
    have e3 : n + ((T + 1) + (D + 1)) + (M + 1) = (n + T + D + M + 1) + 2 := by lib_nat
    rw [e3]
    exact Nat.le_add_right _ _
  exact Nat.le_trans e2 (Nat.add_le_add (Nat.add_le_add_left (Nat.add_le_add hT hD) _) hM)

theorem cS_le : forall (k : Nat) (l : List Nat), cS k l + 1 <= (k + 1) * (k + 1) * (2 * l.length + 2 ^ (k + 1))
  | 0, l => ar_s0 l.length
  | k + 1, l => by
    have hT := cS_le k (takeN (2 ^ k) l)
    have hD := cS_le k (dropN (2 ^ k) l)
    have hM := cM_le k (srtB k (takeN (2 ^ k) l)) (srtB k (dropN (2 ^ k) l))
    rw [len_srtB, len_srtB, len_td] at hM
    exact ar_s1 l.length _ _ _ _ _ k (2 ^ (k + 1)) (len_td (2 ^ k) l) hT hD hM

end Found.Pnp2335
#print axioms Found.Pnp2335.len_eo
#print axioms Found.Pnp2335.len_cmp
#print axioms Found.Pnp2335.len_mrg
#print axioms Found.Pnp2335.len_td
#print axioms Found.Pnp2335.len_srtB
#print axioms Found.Pnp2335.cM
#print axioms Found.Pnp2335.cS
#print axioms Found.Pnp2335.ar_m0
#print axioms Found.Pnp2335.ar_m1
#print axioms Found.Pnp2335.cM_le
#print axioms Found.Pnp2335.ar_s0
#print axioms Found.Pnp2335.ar_s1
#print axioms Found.Pnp2335.cS_le

/-
  T330 piece 1229. found/Pnp1229 -- the PPST segregator for given block maps (route (a)-2, step (vii),
  PNP_MAP note 91 progress 24, step S8 assembled: for r pages with no crossing edges, block maps
  bk 0, ..., bk (K+1) that are monotone and nested, blocks of level l with at most d l vertices below N
  and level-l block numbers below M l, and an in-degree threshold k, there are a level l <= K and a
  set J (the sources of the light level and the vertices of bad blocks) with |J below N| <= a + b,
  (K+1) a <= r N, b <= d l c and (k+1) c <= 2 r M l, such that every vertex below N has at most
  (k+1)^(M (l+1)) d l predecessors in G - J (segregator)).

  ib_or, cnt_or, cnt_blk, e_am, mul_sum, blk_count, or_l, or_r, sepK_down, segregator.
    * blk_count, segregator.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1224
import found.Pnp1226
import found.Pnp1228
import lib.Semi

namespace Found.Pnp1229

open Found.Pnp677 (sumF beq_eq)
open Found.Pnp678 (sum_congr beq_self)
open Found.Pnp1179 (pw)
open Found.Pnp1223 (Edge Pre ib cntB bad memB len_filt_rng)
open Found.Pnp1224 (blockL preds_bound)
open Found.Pnp1225 (cnt_sum sum_swap sum_le and_l and_r)
open Found.Pnp1226 (bad_count)
open Found.Pnp1227 (ecl light)
open Found.Pnp1228 (srcA srcA_count step_A le_sumF)
open Found.Pnp762 (Page)

theorem ib_or (a b : Bool) : ib (a || b) <= ib a + ib b := by
  cases a with
  | true => exact Nat.le_add_right 1 _
  | false => show ib b <= 0 + ib b; rw [Nat.zero_add]; exact Nat.le_refl _

theorem cnt_or (p q : Nat -> Bool) : forall N, cntB (fun u => p u || q u) N <= cntB p N + cntB q N
  | 0 => Nat.le_refl 0
  | N + 1 => by
    show cntB (fun u => p u || q u) N + ib (p N || q N) <= cntB p N + ib (p N) + (cntB q N + ib (q N))
    rw [Found.Pnp1225.ex4]
    exact Nat.add_le_add (cnt_or p q N) (ib_or _ _)

theorem cnt_blk (bk : Nat -> Nat) (p : Nat -> Bool) (N d Y : Nat) (hd : (blockL bk N Y).length <= d) :
    cntB (fun u => Nat.beq (bk u) Y && p Y) N <= ib (p Y) * d := by
  cases e : p Y with
  | true =>
    show cntB (fun u => Nat.beq (bk u) Y && true) N <= 1 * d
    rw [Nat.one_mul]
    have c : cntB (fun u => Nat.beq (bk u) Y && true) N = cntB (fun u => Nat.beq (bk u) Y) N := by
      rw [cnt_sum, cnt_sum]
      exact sum_congr N (fun u => by cases Nat.beq (bk u) Y <;> rfl)
    rw [c, <- len_filt_rng]
    exact hd
  | false =>
    show cntB (fun u => Nat.beq (bk u) Y && false) N <= 0 * d
    rw [Nat.zero_mul]
    have c : forall n, cntB (fun u => Nat.beq (bk u) Y && false) n = 0 := fun n => zc n
    rw [c N]; exact Nat.le_refl 0
where zc : forall n, cntB (fun u => Nat.beq (bk u) Y && false) n = 0
  | 0 => rfl
  | n + 1 => by
    show cntB (fun u => Nat.beq (bk u) Y && false) n + ib (Nat.beq (bk n) Y && false) = 0
    rw [zc n]; cases Nat.beq (bk n) Y <;> rfl

theorem e_am (a b d : Nat) : (a + b) * d = a * d + b * d := by lib_nat

theorem mul_sum (d : Nat) (f : Nat -> Nat) : forall M, sumF (fun Y => f Y * d) M = sumF f M * d
  | 0 => (Nat.zero_mul d).symm
  | M + 1 => by
    show sumF (fun Y => f Y * d) M + f M * d = (sumF f M + f M) * d
    rw [mul_sum d f M, e_am]

/-- The vertices below N in blocks with p: at most d times the number of such blocks. -/
theorem blk_count (bk : Nat -> Nat) (p : Nat -> Bool) (N M d : Nat) (hM : forall u, u < N -> bk u < M)
    (hd : forall Y, (blockL bk N Y).length <= d) : cntB (fun u => p (bk u)) N <= d * cntB p M := by
  rw [cnt_sum]
  have h1 : sumF (fun u => ib (p (bk u))) N <= sumF (fun u => sumF (fun Y => ib (Nat.beq (bk u) Y && p Y)) M) N :=
    sumLt N (fun u hu => by
      have k := le_sumF (fun Y => ib (Nat.beq (bk u) Y && p Y)) (bk u) M (hM u hu)
      have e : ib (Nat.beq (bk u) (bk u) && p (bk u)) = ib (p (bk u)) := by rw [beq_self]; rfl
      rw [e] at k; exact k)
  rw [<- sum_swap (fun u Y => ib (Nat.beq (bk u) Y && p Y)) N M] at h1
  refine Nat.le_trans h1 ?_
  have h2 := sum_le _ (fun Y => ib (p Y) * d) (fun Y => by
    show sumF (fun u => ib (Nat.beq (bk u) Y && p Y)) N <= ib (p Y) * d
    rw [<- cnt_sum]; exact cnt_blk bk p N d Y (hd Y)) M
  refine Nat.le_trans h2 ?_
  rw [mul_sum, cnt_sum, Nat.mul_comm]
  exact Nat.le_refl _
where sumLt : forall n, (forall u, u < n -> ib (p (bk u)) <= sumF (fun Y => ib (Nat.beq (bk u) Y && p Y)) M) ->
    sumF (fun u => ib (p (bk u))) n <= sumF (fun u => sumF (fun Y => ib (Nat.beq (bk u) Y && p Y)) M) n
  | 0, _ => Nat.le_refl 0
  | n + 1, h => Nat.add_le_add (sumLt n (fun u hu => h u (Nat.lt_succ_of_lt hu))) (h n (Nat.lt_succ_self n))

theorem or_l (a b : Bool) (h : (a || b) = false) : a = false := by
  cases a with
  | false => rfl
  | true => exact Bool.noConfusion h

theorem or_r (a b : Bool) (h : (a || b) = false) : b = false := by
  cases a with
  | false => exact h
  | true => exact Bool.noConfusion h

theorem sepK_down (bk : Nat -> Nat -> Nat) (K : Nat)
    (hnest : forall l u v, bk l u = bk l v -> bk (l + 1) u = bk (l + 1) v) :
    forall l u v, Found.Pnp1227.sepK bk K (l + 1) u v = true -> Found.Pnp1227.sepK bk K l u v = true := by
  intro l u v h
  have h1 := and_l _ _ h
  have h2 := and_r _ _ h
  show (Nat.blt l K && !(Nat.beq (bk l u) (bk l v))) = true
  have b1 : Nat.blt l K = true := Nat.ble_eq_true_of_le (Nat.le_of_succ_le (Nat.le_of_ble_eq_true h1))
  rw [b1]
  cases e : Nat.beq (bk l u) (bk l v) with
  | false => rfl
  | true =>
    have e2 := hnest l u v (beq_eq _ _ e)
    have h2' : (!(Nat.beq (bk (l + 1) u) (bk (l + 1) v))) = true := h2
    rw [e2, beq_self] at h2'
    exact Bool.noConfusion h2'

/-- The PPST segregator theorem for given block maps. -/
theorem segregator (G : List (Nat -> Option Nat)) (hP : forall pg, pg ∈ G -> Page pg)
    (N K k : Nat) (bk : Nat -> Nat -> Nat) (d M : Nat -> Nat)
    (hnest : forall l u v, bk l u = bk l v -> bk (l + 1) u = bk (l + 1) v)
    (hmono : forall l u v, u <= v -> bk l u <= bk l v)
    (hd : forall l X, (blockL (bk l) N X).length <= d l)
    (hM : forall l u, u < N -> bk l u < M l) :
    Exists fun l => l < K + 1 /\ Exists fun J : Nat -> Bool => Exists fun a => Exists fun b => Exists fun c =>
      cntB J N <= a + b /\ (K + 1) * a <= G.length * N /\ b <= d l * c /\ (k + 1) * c <= G.length * (M l + M l) /\
      forall v, v < N -> Exists fun L : List Nat => L.length <= pw (k + 1) (M (l + 1)) * d l /\
        forall u, Pre G J u v -> u ∈ L := by
  have hG : forall pg, pg ∈ G -> forall j w, pg j = some w -> w < j := fun pg h => (hP pg h).1
  obtain ⟨l, hl, hlight⟩ := light G bk K N (sepK_down bk (K + 1) hnest)
  let A := srcA G bk (K + 1) N l
  let bd := fun Y => bad G A (bk l) N (M l) k Y
  let J := fun u => A u || bd (bk l u)
  refine ⟨l, hl, J, ecl G bk (K + 1) N l, cntB (fun u => bd (bk l u)) N, cntB bd (M l),
    Nat.le_trans (cnt_or _ _ N) (Nat.add_le_add_right (srcA_count G bk (K + 1) N l) _), hlight,
    blk_count (bk l) bd N (M l) (d l) (hM l) (hd l), bad_count G hP A (bk l) (hmono l) N (M l) k, fun v hv => ?_⟩
  refine preds_bound G J A (bk l) (bk (l + 1)) N (M l) k (d l) (M (l + 1)) hG
    (fun x hx => or_l _ _ hx) (fun x hx => or_r _ _ hx) (hM l) (fun u w he hu hw hwN => ?_) (hd l)
    (fun x hx => Nat.le_of_lt (hM (l + 1) x hx)) v hv
  obtain ⟨pg, hpg, hpu⟩ := he
  exact step_A G bk (K + 1) N l hl (hnest l) (hmono (l + 1)) pg hpg u w hpu (hG pg hpg w u hpu) hwN (or_l _ _ hu)

end Found.Pnp1229
#print axioms Found.Pnp1229.ib_or
#print axioms Found.Pnp1229.cnt_or
#print axioms Found.Pnp1229.cnt_blk
#print axioms Found.Pnp1229.e_am
#print axioms Found.Pnp1229.mul_sum
#print axioms Found.Pnp1229.blk_count
#print axioms Found.Pnp1229.or_l
#print axioms Found.Pnp1229.or_r
#print axioms Found.Pnp1229.sepK_down
#print axioms Found.Pnp1229.segregator

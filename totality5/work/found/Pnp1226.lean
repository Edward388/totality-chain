/-
  T330 piece 1226. found/Pnp1226 -- few bad blocks (route (a)-2, step (vii), PNP_MAP note 91 progress
  24, steps S5 and S6 of the PPST segregator theorem: a source block of an edge into block Y comes
  from one page (src_inv, raw_inv); for a page with no crossing edges (Pnp762.Page) and a monotone
  block map the arc relation of that page has the PPST property (page_hc), so the in-degrees of the
  blocks below M add up to at most 2M per page and at most 2 r M for r pages (deg_sum); hence
  (k+1) times the number of bad blocks below M is at most 2 r M (bad_count)).

  sumG; mem1, src_inv, raw_inv, raw_page, lt_of_bk, le_ne_lt, page_hc, mem_sumG, ib_union, sum_sumG, sumG_le,
  sumG_const, deg_sum, e_mul, ib_bad, mul_cnt, bad_count.
    * sumG; raw_inv, page_hc, deg_sum, bad_count.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1225
import found.Pnp762
import lib.Semi

namespace Found.Pnp1226

open Found.Pnp677 (sumF)
open Found.Pnp678 (sum_congr sumF_add)
open Found.Pnp1222 (catMap catInv)
open Found.Pnp1223 (Edge srcs rawIn rng ib cntB bad memB memB_of memB_true mem_rawIn)
open Found.Pnp677 (beq_eq)
open Found.Pnp1225 (cnt_sum sum_swap sum_le indeg_sum)
open Found.Pnp762 (Page)

theorem mem1 {β : Type} {x w : β} (h : x ∈ [w]) : x = w := by
  cases h with
  | head => rfl
  | tail _ h' => exact nomatch h'

theorem src_inv (A : Nat -> Bool) (bk : Nat -> Nat) (Y b X : Nat) : forall G : List (Nat -> Option Nat),
    X ∈ srcs A bk Y b G -> Exists fun pg => pg ∈ G /\ Exists fun a => pg b = some a /\ A a = false /\
      bk a = X /\ Not (bk a = Y)
  | [], h => nomatch h
  | pg :: G, h => by
    cases Found.Pnp687.mem_app_inv _ (srcs A bk Y b G) h with
    | inr h2 =>
      obtain ⟨q, hq, a, h1, h2, h3, h4⟩ := src_inv A bk Y b X G h2
      exact ⟨q, List.Mem.tail _ hq, a, h1, h2, h3, h4⟩
    | inl h1 =>
      cases e1 : pg b with
      | none => rw [e1] at h1; exact nomatch h1
      | some a =>
        rw [e1] at h1
        cases e2 : A a with
        | true =>
          have h1' : X ∈ (match A a with | true => [] | false => match Nat.beq (bk a) Y with
            | true => [] | false => [bk a]) := h1
          rw [e2] at h1'; exact nomatch h1'
        | false =>
          have h1' : X ∈ (match A a with | true => [] | false => match Nat.beq (bk a) Y with
            | true => [] | false => [bk a]) := h1
          rw [e2] at h1'
          cases e3 : Nat.beq (bk a) Y with
          | true =>
            have h1'' : X ∈ (match Nat.beq (bk a) Y with | true => [] | false => [bk a]) := h1'
            rw [e3] at h1''; exact nomatch h1''
          | false =>
            have h1'' : X ∈ (match Nat.beq (bk a) Y with | true => [] | false => [bk a]) := h1'
            rw [e3] at h1''
            refine ⟨pg, List.Mem.head _, a, e1, e2, (Found.Pnp714.mem_one h1'').symm, fun e => ?_⟩
            rw [e, Found.Pnp678.beq_self] at e3
            exact Bool.noConfusion e3

theorem raw_inv (G : List (Nat -> Option Nat)) (A : Nat -> Bool) (bk : Nat -> Nat) (N Y X : Nat)
    (h : X ∈ rawIn G A bk N Y) : Exists fun pg => pg ∈ G /\ Exists fun b => b < N /\ bk b = Y /\
      Exists fun a => pg b = some a /\ A a = false /\ bk a = X /\ Not (bk a = Y) := by
  obtain ⟨b, hb, hx⟩ := catInv _ X (rng N) h
  cases e : Nat.beq (bk b) Y with
  | false =>
    have hx' : X ∈ (match Nat.beq (bk b) Y with | false => [] | true => srcs A bk Y b G) := hx
    rw [e] at hx'; exact nomatch hx'
  | true =>
    have hx' : X ∈ (match Nat.beq (bk b) Y with | false => [] | true => srcs A bk Y b G) := hx
    rw [e] at hx'
    obtain ⟨pg, hpg, a, h1, h2, h3, h4⟩ := src_inv A bk Y b X G hx'
    exact ⟨pg, hpg, b, rngLt b N hb, beq_eq _ _ e, a, h1, h2, h3, h4⟩
where rngLt (b : Nat) : forall N, b ∈ rng N -> b < N
  | 0, h => nomatch h
  | N + 1, h => by
    cases h with
    | head => exact Nat.lt_succ_self _
    | tail _ h' => exact Nat.lt_succ_of_lt (rngLt b N h')

theorem raw_page (G : List (Nat -> Option Nat)) (A : Nat -> Bool) (bk : Nat -> Nat) (N Y X : Nat)
    (h : X ∈ rawIn G A bk N Y) : Exists fun pg => pg ∈ G /\ X ∈ rawIn [pg] A bk N Y := by
  obtain ⟨pg, hpg, b, hb, hY, a, h1, h2, h3, h4⟩ := raw_inv G A bk N Y X h
  refine ⟨pg, hpg, ?_⟩
  have m := mem_rawIn [pg] A bk N a b hb ⟨pg, List.Mem.head _, h1⟩ h2 (by rw [hY]; exact h4)
  rw [<- h3, <- hY]; exact m

theorem lt_of_bk (bk : Nat -> Nat) (hm : forall u v, u <= v -> bk u <= bk v) (a b : Nat) (h : bk a < bk b) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl l => exact l
  | inr g => exact absurd (hm b a g) (Nat.not_le_of_gt h)

theorem le_ne_lt (a b : Nat) (h : a <= b) (hn : Not (a = b)) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl l => exact l
  | inr g => exact absurd (Nat.le_antisymm h g) hn

/-- The arc relation of one page has the PPST property. -/
theorem page_hc (pg : Nat -> Option Nat) (hp : Page pg) (A : Nat -> Bool) (bk : Nat -> Nat)
    (hm : forall u v, u <= v -> bk u <= bk v) (N : Nat) :
    forall W X Y Z, memB W (rawIn [pg] A bk N Y) = true -> memB X (rawIn [pg] A bk N Y) = true ->
      memB X (rawIn [pg] A bk N Z) = true -> W < X -> Y < Z -> False := by
  intro W X Y Z h1 h2 h3 hWX hYZ
  obtain ⟨p1, hp1, y1, _, hy1, w, ew, _, hw, _⟩ := raw_inv _ A bk N Y W (memB_true _ _ h1)
  obtain ⟨p2, hp2, y2, _, hy2, x, ex, _, hx, hxy⟩ := raw_inv _ A bk N Y X (memB_true _ _ h2)
  obtain ⟨p3, hp3, z, _, hz, x', ex', _, hx', _⟩ := raw_inv _ A bk N Z X (memB_true _ _ h3)
  have q1 : p1 = pg := mem1 hp1
  have q2 : p2 = pg := mem1 hp2
  have q3 : p3 = pg := mem1 hp3
  rw [q1] at ew; rw [q2] at ex; rw [q3] at ex'
  -- X < Y: the edge x -> y2 goes forward
  have hxy2 : x < y2 := hp.1 y2 x ex
  have hXY : X < Y := by
    rw [<- hx, <- hy2]
    exact le_ne_lt _ _ (hm x y2 (Nat.le_of_lt hxy2)) (by rw [hy2]; exact hxy)
  have l1 : w < x' := lt_of_bk bk hm w x' (by rw [hw, hx']; exact hWX)
  have l2 : x' < y1 := lt_of_bk bk hm x' y1 (by rw [hx', hy1]; exact hXY)
  have l3 : y1 < z := lt_of_bk bk hm y1 z (by rw [hy1, hz]; exact hYZ)
  exact absurd (hp.2 y1 z w x' ew ex' l1 l2) (Nat.not_le_of_gt l3)

/-- Sum of f over the pages. -/
def sumG (f : (Nat -> Option Nat) -> Nat) : List (Nat -> Option Nat) -> Nat
  | [] => 0
  | pg :: G => f pg + sumG f G

theorem mem_sumG (f : (Nat -> Option Nat) -> Nat) (pg : Nat -> Option Nat) :
    forall G : List (Nat -> Option Nat), pg ∈ G -> f pg <= sumG f G
  | [], h => nomatch h
  | q :: G, h => by
    cases h with
    | head => exact Nat.le_add_right _ _
    | tail _ h' => exact Nat.le_trans (mem_sumG f pg G h') (Nat.le_add_left _ _)

theorem ib_union (G : List (Nat -> Option Nat)) (A : Nat -> Bool) (bk : Nat -> Nat) (N Y X : Nat) :
    ib (memB X (rawIn G A bk N Y)) <= sumG (fun pg => ib (memB X (rawIn [pg] A bk N Y))) G := by
  cases e : memB X (rawIn G A bk N Y) with
  | false => exact Nat.zero_le _
  | true =>
    obtain ⟨pg, hpg, hm⟩ := raw_page G A bk N Y X (memB_true _ _ e)
    have k := mem_sumG (fun pg => ib (memB X (rawIn [pg] A bk N Y))) pg G hpg
    have e2 : ib (memB X (rawIn [pg] A bk N Y)) = 1 := by rw [memB_of _ _ hm]; rfl
    rw [e2] at k
    exact k

theorem sum_sumG (F : (Nat -> Option Nat) -> Nat -> Nat) (M : Nat) : forall G : List (Nat -> Option Nat),
    sumF (fun i => sumG (fun pg => F pg i) G) M = sumG (fun pg => sumF (F pg) M) G
  | [] => zeroS M
  | pg :: G => by
    show sumF (fun i => F pg i + sumG (fun pg => F pg i) G) M = sumF (F pg) M + sumG (fun pg => sumF (F pg) M) G
    rw [sumF_add, sum_sumG F M G]
where zeroS : forall M, sumF (fun _ => sumG (fun pg => F pg 0) []) M = 0
  | 0 => rfl
  | M + 1 => by show sumF (fun _ => 0) M + 0 = 0; exact (zeroS M)

theorem sumG_le (f g : (Nat -> Option Nat) -> Nat) : forall G : List (Nat -> Option Nat),
    (forall pg, pg ∈ G -> f pg <= g pg) -> sumG f G <= sumG g G
  | [], _ => Nat.le_refl 0
  | pg :: G, h => Nat.add_le_add (h pg (List.Mem.head _)) (sumG_le f g G (fun q hq => h q (List.Mem.tail _ hq)))

theorem sumG_const (c : Nat) : forall G : List (Nat -> Option Nat), sumG (fun _ => c) G = G.length * c
  | [] => (Nat.zero_mul c).symm
  | _ :: G => by
    show c + sumG (fun _ => c) G = (G.length + 1) * c
    rw [sumG_const c G, Found.Pnp1222.e_cm, Nat.add_comm]

/-- The in-degrees of all blocks below M add up to at most r (2M). -/
theorem deg_sum (G : List (Nat -> Option Nat)) (hP : forall pg, pg ∈ G -> Page pg) (A : Nat -> Bool) (bk : Nat -> Nat)
    (hm : forall u v, u <= v -> bk u <= bk v) (N M : Nat) :
    sumF (fun Y => cntB (fun X => memB X (rawIn G A bk N Y)) M) M <= G.length * (M + M) := by
  have h1 : sumF (fun Y => cntB (fun X => memB X (rawIn G A bk N Y)) M) M <=
      sumF (fun Y => sumF (fun X => sumG (fun pg => ib (memB X (rawIn [pg] A bk N Y))) G) M) M :=
    sum_le _ _ (fun Y => by
      rw [cnt_sum]
      exact sum_le _ _ (fun X => ib_union G A bk N Y X) M) M
  have h2 : sumF (fun Y => sumF (fun X => sumG (fun pg => ib (memB X (rawIn [pg] A bk N Y))) G) M) M =
      sumG (fun pg => sumF (fun Y => sumF (fun X => ib (memB X (rawIn [pg] A bk N Y))) M) M) G := by
    rw [<- sum_sumG (fun pg Y => sumF (fun X => ib (memB X (rawIn [pg] A bk N Y))) M) M G]
    exact sum_congr M (fun Y => sum_sumG (fun pg X => ib (memB X (rawIn [pg] A bk N Y))) M G)
  rw [h2] at h1
  refine Nat.le_trans h1 (Nat.le_trans (sumG_le _ (fun _ => M + M) G (fun pg hpg => ?_)) (Nat.le_of_eq (sumG_const _ G)))
  have k := indeg_sum (fun X Y => memB X (rawIn [pg] A bk N Y)) (page_hc pg (hP pg hpg) A bk hm N) M
  have e : sumF (fun Y => cntB (fun X => memB X (rawIn [pg] A bk N Y)) M) M =
      sumF (fun Y => sumF (fun X => ib (memB X (rawIn [pg] A bk N Y))) M) M :=
    sum_congr M (fun Y => cnt_sum _ M)
  rw [<- e]; exact k

theorem e_mul (k a b : Nat) : (k + 1) * (a + b) = (k + 1) * a + (k + 1) * b := by lib_nat

theorem ib_bad (k D : Nat) : (k + 1) * ib (Nat.blt k D) <= D := by
  cases e : Nat.blt k D with
  | false => show (k + 1) * 0 <= D; rw [Nat.mul_zero]; exact Nat.zero_le D
  | true =>
    show (k + 1) * 1 <= D
    rw [Nat.mul_one]
    exact Found.Pnp677.ble_le _ _ e

theorem mul_cnt (k : Nat) (p : Nat -> Bool) (D : Nat -> Nat) (h : forall Y, (k + 1) * ib (p Y) <= D Y) :
    forall M, (k + 1) * cntB p M <= sumF D M
  | 0 => by show (k + 1) * 0 <= 0; rw [Nat.mul_zero]; exact Nat.le_refl 0
  | M + 1 => by
    show (k + 1) * (cntB p M + ib (p M)) <= sumF D M + D M
    rw [e_mul]
    exact Nat.add_le_add (mul_cnt k p D h M) (h M)

/-- Few bad blocks: (k+1) #bad <= 2 r M. -/
theorem bad_count (G : List (Nat -> Option Nat)) (hP : forall pg, pg ∈ G -> Page pg) (A : Nat -> Bool) (bk : Nat -> Nat)
    (hm : forall u v, u <= v -> bk u <= bk v) (N M k : Nat) :
    (k + 1) * cntB (fun Y => bad G A bk N M k Y) M <= G.length * (M + M) :=
  Nat.le_trans (mul_cnt k _ _ (fun _ => ib_bad k _) M) (deg_sum G hP A bk hm N M)

end Found.Pnp1226
#print axioms Found.Pnp1226.mem1
#print axioms Found.Pnp1226.src_inv
#print axioms Found.Pnp1226.raw_inv
#print axioms Found.Pnp1226.raw_page
#print axioms Found.Pnp1226.lt_of_bk
#print axioms Found.Pnp1226.le_ne_lt
#print axioms Found.Pnp1226.page_hc
#print axioms Found.Pnp1226.mem_sumG
#print axioms Found.Pnp1226.ib_union
#print axioms Found.Pnp1226.sum_sumG
#print axioms Found.Pnp1226.sumG_le
#print axioms Found.Pnp1226.sumG_const
#print axioms Found.Pnp1226.deg_sum
#print axioms Found.Pnp1226.e_mul
#print axioms Found.Pnp1226.ib_bad
#print axioms Found.Pnp1226.mul_cnt
#print axioms Found.Pnp1226.bad_count

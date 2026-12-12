/-
  T330 piece 594. found/Pnp594 -- all leaves of the IMP-style trees over all restrictions with l
  stars (route W, algorithmic side: the leaf counts of Pnp589 by depth summed to the total, which
  is the number of leaf calls of Pnp593.sumQT_one).

  Every root-to-leaf path of the IMP-style tree at a restriction with l stars has length at most l
  (path_len: its variables are distinct round variables, Pnp584.codeQ_stars). Counting paths length
  by length gives all of them (sum_cnt), so the depth counts of Pnp588.leafPairsQ add up to the
  total number totL of leaves over V (tot_eq), and Pnp589.leaf_avgQ at depth l gives
      totL (VK (l+d) l) <= 2 cR (l+d) l                                    (total_leaves)
  when m + 1 <= q^(k+1), 1 <= c and 2 c <= d with c = q (8w) 2 (2l): on average at most two leaves
  per restriction, for any number m of DNFs with m + 1 <= q^(k+1).
    * ind, ind_zero_lt, ind_one, sumTo_add, sumTo_congr, sumTo_zero, cntLen, cnt_cons, sum_cnt,
      lt_mul_succ, path_len, len_lpq_cons, totL, tot_eq, r3, total_leaves.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp593

namespace Found.Pnp594

open Found.Pnp337 (Term DNF)
open Found.Pnp339 (DT vs)
open Found.Pnp350 (Cst)
open Found.Pnp365 (get)
open Found.Pnp368 (len_app len_map)
open Found.Pnp369 (VK cR vk_sound)
open Found.Pnp373 (filtB)
open Found.Pnp446 (fullP bindL fullP_follows)
open Found.Pnp569 (sumTo)
open Found.Pnp572 (seqQ)
open Found.Pnp573 (beq_ne)
open Found.Pnp584 (codeQ_stars)
open Found.Pnp587 (path_badQ)
open Found.Pnp588 (leafPairsQ)
open Found.Pnp589 (leaf_avgQ pow_mono)

def ind (m s : Nat) : Nat := match Nat.beq m s with
  | true => 1
  | false => 0

theorem ind_ne (m s : Nat) (h : m = s -> False) : ind m s = 0 := by
  show (match Nat.beq m s with
    | true => 1
    | false => 0) = 0
  rw [beq_ne m s h]

theorem ind_zero_lt (m : Nat) : forall S, S < m -> sumTo (ind m) S = 0
  | 0, h => ind_ne m 0 (fun e => by rw [e] at h; exact Nat.lt_irrefl 0 h)
  | S + 1, h => by
    show sumTo (ind m) S + ind m (S + 1) = 0
    rw [ind_zero_lt m S (Nat.lt_trans (Nat.lt_succ_self S) h),
      ind_ne m (S + 1) (fun e => by rw [e] at h; exact Nat.lt_irrefl _ h)]
    try rfl

theorem ind_one (m : Nat) : forall S, m <= S -> sumTo (ind m) S = 1
  | 0, h => by
    have e : m = 0 := Nat.le_antisymm h (Nat.zero_le _)
    show ind m 0 = 1
    rw [e]
    show (match Nat.beq 0 0 with
      | true => 1
      | false => 0) = 1
    rw [Found.Pnp10.beq_refl 0]
  | S + 1, h => by
    show sumTo (ind m) S + ind m (S + 1) = 1
    cases Nat.lt_or_ge S m with
    | inl hl =>
      have e : m = S + 1 := Nat.le_antisymm h (Nat.succ_le_of_lt hl)
      rw [ind_zero_lt m S hl, e]
      show 0 + (match Nat.beq (S + 1) (S + 1) with
        | true => 1
        | false => 0) = 1
      rw [Found.Pnp10.beq_refl (S + 1)]
      try rfl
    | inr hg =>
      rw [ind_one m S hg, ind_ne m (S + 1) (fun e => by
        rw [e] at hg; exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self S) hg))]
      try rfl

theorem r4 (A B x y : Nat) : (A + B) + (x + y) = (A + x) + (B + y) := by lib_nat

theorem sumTo_add (a b : Nat -> Nat) : forall S, sumTo (fun s => a s + b s) S = sumTo a S + sumTo b S
  | 0 => rfl
  | S + 1 => by
    show sumTo (fun s => a s + b s) S + (a (S + 1) + b (S + 1)) = (sumTo a S + a (S + 1)) + (sumTo b S + b (S + 1))
    rw [sumTo_add a b S, r4]

theorem sumTo_congr (a b : Nat -> Nat) (h : forall s, a s = b s) : forall S, sumTo a S = sumTo b S
  | 0 => h 0
  | S + 1 => by
    show sumTo a S + a (S + 1) = sumTo b S + b (S + 1)
    rw [sumTo_congr a b h S, h (S + 1)]

theorem sumTo_zero (a : Nat -> Nat) (h : forall s, a s = 0) : forall S, sumTo a S = 0
  | 0 => h 0
  | S + 1 => by
    show sumTo a S + a (S + 1) = 0
    rw [sumTo_zero a h S, h (S + 1)]

/-- The number of paths of length s in X. -/
def cntLen (X : List (List (Nat × Bool))) (s : Nat) : Nat := (filtB (fun p => Nat.beq p.length s) X).length

theorem cnt_cons (x : List (Nat × Bool)) (X : List (List (Nat × Bool))) (s : Nat) :
    cntLen (x :: X) s = ind x.length s + cntLen X s := by
  show (match Nat.beq x.length s with
    | true => x :: filtB (fun p => Nat.beq p.length s) X
    | false => filtB (fun p => Nat.beq p.length s) X).length =
    (match Nat.beq x.length s with
    | true => 1
    | false => 0) + cntLen X s
  cases Nat.beq x.length s with
  | true => exact Nat.add_comm (cntLen X s) 1
  | false => exact (Nat.zero_add (cntLen X s)).symm

/-- Counting paths length by length gives all of them. -/
theorem sum_cnt (S : Nat) : forall X : List (List (Nat × Bool)), (forall p, p ∈ X -> p.length <= S) ->
    sumTo (cntLen X) S = X.length
  | [], _ => sumTo_zero _ (fun _ => rfl) S
  | x :: X, h => by
    rw [sumTo_congr _ (fun s => ind x.length s + cntLen X s) (cnt_cons x X) S, sumTo_add,
      ind_one x.length S (h x (List.Mem.head X)), sum_cnt S X (fun p hp => h p (List.Mem.tail x hp))]
    try exact Nat.add_comm 1 X.length

theorem lt_mul_succ (k x : Nat) : x < (k + 1) * (x + 1) := by
  have h1 : 1 * (x + 1) <= (k + 1) * (x + 1) := Nat.mul_le_mul_right (x + 1) (Nat.succ_le_succ (Nat.zero_le k))
  rw [Nat.one_mul] at h1
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self x) h1

/-- A root-to-leaf path at a restriction with l stars has length at most l. -/
theorem path_len (h : (Nat -> Option Bool) -> DT) (hh : forall sigma, Exists fun c => h sigma = .leaf c)
    (k fuel : Nat) (Ds : List DNF) (n l : Nat) (hcs : forall D, D ∈ Ds -> forall t, t ∈ D -> Cst t)
    (hn : forall D, D ∈ Ds -> forall t : Term, t ∈ D -> forall u, u ∈ vs t -> u < n)
    (v : List (Option Bool)) (hv : v ∈ VK n l) (p : List (Nat × Bool)) (hp : p ∈ fullP (seqQ h k fuel Ds (get v))) :
    p.length <= l := by
  obtain ⟨c, hf⟩ := fullP_follows _ p hp
  obtain ⟨rs, hc, _, _, hd, hl, _, _, hlt, _, _⟩ :=
    path_badQ Ds h hh k fuel hcs Ds (fun _ x => x) n p.length hn v p c hf (lt_mul_succ k p.length)
  have vs' := vk_sound n l v hv
  have hst := codeQ_stars Ds v n vs'.1 rs hc hd hlt
  rw [hl, vs'.2] at hst
  rw [← hst]
  exact Nat.le_add_left _ _

theorem len_lpq_cons (h : (Nat -> Option Bool) -> DT) (k fuel : Nat) (Ds : List DNF) (s : Nat)
    (v : List (Option Bool)) (V : List (List (Option Bool))) :
    (leafPairsQ h k fuel Ds s (v :: V)).length =
      cntLen (fullP (seqQ h k fuel Ds (get v))) s + (leafPairsQ h k fuel Ds s V).length := by
  show ((filtB (fun p => Nat.beq p.length s) (fullP (seqQ h k fuel Ds (get v)))).map (fun p => (v, p)) ++
    leafPairsQ h k fuel Ds s V).length = _
  rw [len_app, len_map]
  try rfl

/-- The number of leaves of the IMP-style trees over V. -/
def totL (h : (Nat -> Option Bool) -> DT) (k fuel : Nat) (Ds : List DNF) : List (List (Option Bool)) -> Nat
  | [] => 0
  | v :: V => (fullP (seqQ h k fuel Ds (get v))).length + totL h k fuel Ds V

theorem tot_eq (h : (Nat -> Option Bool) -> DT) (k fuel : Nat) (Ds : List DNF) (S : Nat) :
    forall V : List (List (Option Bool)),
      (forall v, v ∈ V -> forall p, p ∈ fullP (seqQ h k fuel Ds (get v)) -> p.length <= S) ->
      sumTo (fun s => (leafPairsQ h k fuel Ds s V).length) S = totL h k fuel Ds V
  | [], _ => sumTo_zero _ (fun _ => rfl) S
  | v :: V, hV => by
    rw [sumTo_congr _ (fun s => cntLen (fullP (seqQ h k fuel Ds (get v))) s + (leafPairsQ h k fuel Ds s V).length)
      (fun s => len_lpq_cons h k fuel Ds s v V) S, sumTo_add,
      sum_cnt S _ (hV v (List.Mem.head V)), tot_eq h k fuel Ds S V (fun u hu => hV u (List.Mem.tail v hu))]
    try rfl

theorem r3 (B P : Nat) : B * (P * 2) = (2 * B) * P := by lib_nat

/-- All leaves of the IMP-style trees over the restrictions with l stars: at most 2 cR (l+d) l. -/
theorem total_leaves (h : (Nat -> Option Bool) -> DT) (hh : forall sigma, Exists fun c => h sigma = .leaf c)
    (k fuel : Nat) (Ds : List DNF) (l d w q : Nat) (hcs : forall D, D ∈ Ds -> forall t, t ∈ D -> Cst t)
    (hn : forall D, D ∈ Ds -> forall t : Term, t ∈ D -> forall u, u ∈ vs t -> u < l + d)
    (hw : forall D, D ∈ Ds -> forall t, t ∈ D -> t.length <= w) (hq1 : 1 <= q) (hq : Ds.length + 1 <= q ^ (k + 1))
    (hc : 1 <= q * (w * 4 * 2) * 2 * (2 * l))
    (hd : 2 * (q * (w * 4 * 2) * 2 * (2 * l)) <= d) :
    totL h k fuel Ds (VK (l + d) l) <= 2 * cR (l + d) l := by
  have ha := leaf_avgQ h hh k fuel Ds l d w q hcs hn hw hq1 hq hc hd l (Nat.le_refl l)
  rw [tot_eq h k fuel Ds l (VK (l + d) l)
    (fun v hv p hp => path_len h hh k fuel Ds (l + d) l hcs hn v hv p hp)] at ha
  have h1 := Nat.le_trans (Nat.le_add_right _ _) ha
  have e : cR (l + d) l * 2 ^ (l + 1) = (2 * cR (l + d) l) * 2 ^ l := r3 (cR (l + d) l) (2 ^ l)
  rw [e] at h1
  exact Found.Pnp101.cancel_r (pow_mono 2 (Nat.succ_le_succ (Nat.zero_le 1)) 0 l (Nat.zero_le l)) h1

end Found.Pnp594

#print axioms Found.Pnp594.ind_ne
#print axioms Found.Pnp594.ind_zero_lt
#print axioms Found.Pnp594.ind_one
#print axioms Found.Pnp594.r4
#print axioms Found.Pnp594.sumTo_add
#print axioms Found.Pnp594.sumTo_congr
#print axioms Found.Pnp594.sumTo_zero
#print axioms Found.Pnp594.cnt_cons
#print axioms Found.Pnp594.sum_cnt
#print axioms Found.Pnp594.lt_mul_succ
#print axioms Found.Pnp594.path_len
#print axioms Found.Pnp594.len_lpq_cons
#print axioms Found.Pnp594.tot_eq
#print axioms Found.Pnp594.r3
#print axioms Found.Pnp594.total_leaves

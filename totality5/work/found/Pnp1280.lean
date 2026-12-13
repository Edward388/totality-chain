/-
  T330 piece 1280. found/Pnp1280 -- the needed blocks of a check and their forward values (route
  (a)-2, step (viii), part (b), PNP_MAP note 91 progress 34: the checker of block j marks the blocks
  it needs by a backward sweep (Need: j, and every predecessor off J of a needed block off J). A
  needed block other than j is a predecessor of j in G - J when the predecessor lists are edges of G
  (need_pre), so with the segregator list L of j the number of needed blocks below N is at most
  |L| + 1 (need_count, from cnt_list: a predicate true only on members of a list counts at most its
  length). A forward sweep that gives every needed block off J the value F of its predecessors' values
  (g on J) gives the recomputed values (fv_sound)).

  Need, vf; cnt_zero, ib_split, beq_one, cnt_list, need_pre, need_count, fv_sound.
    * Need; cnt_list, need_pre, need_count, fv_sound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1279
import found.Pnp1230
import found.Pnp1225

namespace Found.Pnp1280

open Found.Pnp690 (look look_congr)
open Found.Pnp716 (compJ)
open Found.Pnp1223 (Edge Pre cntB ib)
open Found.Pnp1279 (eq_of_beq beq_self)

/-- The blocks the check of block j needs. -/
inductive Need (pr : Nat -> List Nat) (J : Nat -> Bool) (j : Nat) : Nat -> Prop
  | root : Need pr J j j
  | step (i u : Nat) : Need pr J j i -> J i = false -> u ∈ pr i -> J u = false -> Need pr J j u

theorem cnt_zero (p : Nat -> Bool) : forall N, (forall u, u < N -> p u = false) -> cntB p N = 0
  | 0, _ => rfl
  | N + 1, h => by
    show cntB p N + ib (p N) = 0
    rw [cnt_zero p N (fun u hu => h u (Nat.lt_succ_of_lt hu)), h N (Nat.lt_succ_self N)]
    rfl

theorem ib_split (p : Nat -> Bool) (x u : Nat) :
    ib (p u) <= ib (Nat.beq x u) + ib (p u && !(Nat.beq x u)) := by
  cases p u with
  | false => exact Nat.zero_le _
  | true =>
    cases Nat.beq x u with
    | true => exact Nat.le_refl 1
    | false => exact Nat.le_refl 1

theorem beq_one (x : Nat) (X1 X2 : Nat) (h1 : Nat.beq x X1 = true) (h2 : Nat.beq x X2 = true) (h : X1 < X2) : False := by
  rw [<- eq_of_beq x X1 h1, <- eq_of_beq x X2 h2] at h
  exact Nat.lt_irrefl x h

/-- A predicate true only on members of a list counts at most its length. -/
theorem cnt_list : forall (L : List Nat) (p : Nat -> Bool) (N : Nat), (forall u, u < N -> p u = true -> u ∈ L) ->
    cntB p N <= L.length
  | [], p, N, h => by
    rw [cnt_zero p N (fun u hu => by
      cases hp : p u with
      | false => rfl
      | true => exact nomatch (h u hu hp))]
    exact Nat.le_refl 0
  | x :: L, p, N, h => by
    refine Nat.le_trans (Found.Pnp1230.cnt_add p (fun u => Nat.beq x u) (fun u => p u && !(Nat.beq x u))
      (ib_split p x) N) ?_
    have k1 : cntB (fun u => Nat.beq x u) N <= 1 :=
      (Found.Pnp1225.cnt_le1 (fun u => Nat.beq x u) (beq_one x) N).1
    have k2 : cntB (fun u => p u && !(Nat.beq x u)) N <= L.length := by
      refine cnt_list L _ N (fun u hu hq => ?_)
      cases hp : p u with
      | false => rw [hp] at hq; exact Bool.noConfusion hq
      | true =>
        cases hb : Nat.beq x u with
        | true => rw [hp, hb] at hq; exact Bool.noConfusion hq
        | false =>
          cases h u hu hp with
          | head => rw [beq_self] at hb; exact Bool.noConfusion hb
          | tail _ h' => exact h'
    refine Nat.le_trans (Nat.add_le_add k1 k2) ?_
    show 1 + L.length <= L.length + 1
    rw [Nat.add_comm]
    exact Nat.le_refl _

/-- A needed block other than j is a predecessor of j in G - J. -/
theorem need_pre (G : List (Nat -> Option Nat)) (pr : Nat -> List Nat) (J : Nat -> Bool) (j : Nat)
    (hE : forall i u, u ∈ pr i -> J i = false -> J u = false -> Edge G u i) (u : Nat) (h : Need pr J j u) :
    u = j \/ Pre G J u j := by
  induction h with
  | root => exact Or.inl rfl
  | step i u _ hi hu hJu ih =>
    have e : Pre G J u i := Pre.edge u i (hE i u hu hi hJu) hJu hi
    cases ih with
    | inl q => rw [<- q]; exact Or.inr e
    | inr q => exact Or.inr (Pre.trans u i j e q)

/-- The needed blocks below N number at most |L| + 1. -/
theorem need_count (G : List (Nat -> Option Nat)) (pr : Nat -> List Nat) (J : Nat -> Bool) (j : Nat)
    (hE : forall i u, u ∈ pr i -> J i = false -> J u = false -> Edge G u i) (needB : Nat -> Bool)
    (hn : forall u, needB u = true -> Need pr J j u) (L : List Nat) (hL : forall u, Pre G J u j -> u ∈ L) (N : Nat) :
    cntB needB N <= L.length + 1 :=
  cnt_list (j :: L) needB N (fun u _ hu => by
    cases need_pre G pr J j hE u (hn u hu) with
    | inl q => rw [q]; exact List.Mem.head _
    | inr q => exact List.Mem.tail _ (hL u q))

/-- The value used for u: g on J, fv off J. -/
def vf {α : Type} (J : Nat -> Bool) (g fv : Nat -> α) (u : Nat) : α :=
  match J u with
  | true => g u
  | false => fv u

/-- Forward values on a needed set closed under predecessors off J are the recomputed values. -/
theorem fv_sound {α : Type} (d : α) (pr : Nat -> List Nat) (F : Nat -> List α -> α) (J : Nat -> Bool) (g : Nat -> α)
    (hpr : forall j i, i ∈ pr j -> i < j) (need : Nat -> Bool)
    (hcl : forall i, need i = true -> J i = false -> forall u, u ∈ pr i -> J u = false -> need u = true)
    (fv : Nat -> α) (hfv : forall i, need i = true -> J i = false -> fv i = F i (look (vf J g fv) (pr i))) :
    forall n i, i < n -> need i = true -> J i = false -> fv i = compJ d pr F J g n i
  | 0, i, h, _, _ => absurd h (Nat.not_lt_zero i)
  | n + 1, i, hi, hn, hJ => by
    show fv i = (match J i with | true => g i | false => F i (look (compJ d pr F J g n) (pr i)))
    rw [hJ, hfv i hn hJ]
    refine congrArg (F i) (look_congr _ _ (pr i) (fun u hu => ?_))
    have hun : u < n := Nat.lt_of_lt_of_le (hpr i u hu) (Nat.le_of_lt_succ hi)
    cases hn' : n with
    | zero => rw [hn'] at hun; exact absurd hun (Nat.not_lt_zero u)
    | succ n' =>
      cases hJu : J u with
      | true =>
        show (match J u with | true => g u | false => fv u) =
          (match J u with | true => g u | false => F u (look (compJ d pr F J g n') (pr u)))
        rw [hJu]
      | false =>
        have ih := fv_sound d pr F J g hpr need hcl fv hfv n u hun (hcl i hn hJ u hu hJu) hJu
        rw [hn'] at ih
        show (match J u with | true => g u | false => fv u) = _
        rw [hJu]
        exact ih

end Found.Pnp1280

#print axioms Found.Pnp1280.cnt_zero
#print axioms Found.Pnp1280.ib_split
#print axioms Found.Pnp1280.beq_one
#print axioms Found.Pnp1280.cnt_list
#print axioms Found.Pnp1280.need_pre
#print axioms Found.Pnp1280.need_count
#print axioms Found.Pnp1280.fv_sound

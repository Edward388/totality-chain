/-
  T330 piece 208. found/Pnp208 -- the Tseitin formula has few distinct clauses.

    * ND: lists of pairwise distinct clauses; dd_nd, dd_sub; remC, nd_le: a list of distinct
      clauses inside K is no longer than K;
    * rs u y k E: the bits of y on the edges at u; clZ: the clause of a bit pattern;
      clG_clZ: clG u y k E = clZ u (rs u y k E) k E;
    * KZ u: the clauses of all 2^{deg u} patterns at u; Kall m; ts_in_Kall;
    * ts_distinct: the Tseitin formula has at most sum over u < m of 2^{deg u} distinct clauses;
    * q_distinct: for the hypercube, at most 2^d 2^{2d} distinct clauses, so Pnp207.q_size is an
      exponential lower bound for a family of polynomial size.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp207

namespace Found.Pnp208

open Found.RootComp (Lit Clause CNF)
open Found.Pnp8 (allBits InL allBits_complete)
open Found.Pnp9 (pow2 length_allBits)
open Found.Pnp62 (memC beqCl beqCl_eq)
open Found.Pnp66 (beqCl_refl memC_app)
open Found.Pnp93 (memC_app_l memC_app_r memC_head memC_cons_r)
open Found.Pnp98 (consIf)
open Found.Pnp100 (dd)
open Found.Pnp191 (asg headB)
open Found.Pnp189 (Edges incB)
open Found.Pnp197 (clG blockY ts)
open Found.Pnp198 (degL block_form)
open Found.Pnp204 (p2 Q)

/-! ## Distinct lists -/

def ND : List Clause -> Prop
  | [] => True
  | C :: L => memC C L = false /\ ND L

theorem dd_sub (D : Clause) : forall L : List Clause, memC D (dd L) = true -> memC D L = true
  | [], h => h
  | C :: L, h => by
    have h' : memC D (consIf (!(memC C (dd L))) C (dd L)) = true := h
    cases e : memC C (dd L) with
    | true =>
      rw [e] at h'
      exact memC_cons_r D C L (dd_sub D L h')
    | false =>
      rw [e] at h'
      have h2 : (beqCl C D || memC D (dd L)) = true := h'
      cases eb : beqCl C D with
      | true =>
        rw [← beqCl_eq C D eb]
        exact memC_head C L
      | false =>
        rw [eb] at h2
        exact memC_cons_r D C L (dd_sub D L h2)

theorem dd_nd : forall L : List Clause, ND (dd L)
  | [] => True.intro
  | C :: L => by
    show ND (consIf (!(memC C (dd L))) C (dd L))
    cases e : memC C (dd L) with
    | true => exact dd_nd L
    | false => exact And.intro e (dd_nd L)

def remC (x : Clause) : List Clause -> List Clause
  | [] => []
  | y :: K => cond (beqCl y x) K (y :: remC x K)

theorem rem_len (x : Clause) : forall K : List Clause, memC x K = true -> (remC x K).length + 1 = K.length
  | [], h => Bool.noConfusion h
  | y :: K, h => by
    have h' : (beqCl y x || memC x K) = true := h
    show (cond (beqCl y x) K (y :: remC x K)).length + 1 = K.length + 1
    cases e : beqCl y x with
    | true => rfl
    | false =>
      rw [e] at h'
      show (remC x K).length + 1 + 1 = K.length + 1
      rw [rem_len x K h']

theorem rem_mem (x D : Clause) (hD : beqCl x D = false) : forall K : List Clause, memC D K = true -> memC D (remC x K) = true
  | [], h => h
  | y :: K, h => by
    have h' : (beqCl y D || memC D K) = true := h
    show memC D (cond (beqCl y x) K (y :: remC x K)) = true
    cases e : beqCl y x with
    | true =>
      have yx : y = x := beqCl_eq y x e
      cases eD : beqCl y D with
      | true => rw [yx] at eD; rw [hD] at eD; exact Bool.noConfusion eD
      | false => rw [eD] at h'; exact h'
    | false =>
      show (beqCl y D || memC D (remC x K)) = true
      cases eD : beqCl y D with
      | true => rfl
      | false => rw [eD] at h'; exact rem_mem x D hD K h'

theorem nd_le : forall (L K : List Clause), ND L -> (forall D, memC D L = true -> memC D K = true) -> L.length <= K.length
  | [], _, _, _ => Nat.zero_le _
  | x :: L, K, hn, hs => by
    have hx : memC x K = true := hs x (memC_head x L)
    have ih := nd_le L (remC x K) hn.2 (fun D hD => by
      cases e : beqCl x D with
      | true =>
        rw [← beqCl_eq x D e, hn.1] at hD
        exact Bool.noConfusion hD
      | false => exact rem_mem x D e K (hs D (memC_cons_r D x L hD)))
    rw [← rem_len x K hx]
    exact Nat.succ_le_succ ih

/-! ## Clauses from patterns -/

def tailB : List Bool -> List Bool
  | [] => []
  | _ :: z => z

def rs (u : Nat) (y : Nat -> Bool) : Nat -> Edges -> List Bool
  | _, [] => []
  | k, e :: E => cond (incB u e) (y k :: rs u y (k + 1) E) (rs u y (k + 1) E)

def clZ (u : Nat) : List Bool -> Nat -> Edges -> Clause
  | _, _, [] => []
  | z, k, e :: E => cond (incB u e) ((!(headB z), k) :: clZ u (tailB z) (k + 1) E) (clZ u z (k + 1) E)

theorem clG_clZ (u : Nat) (y : Nat -> Bool) : forall (E : Edges) (k : Nat), clG u y k E = clZ u (rs u y k E) k E
  | [], _ => rfl
  | e :: E, k => by
    show cond (incB u e) ((!(y k), k) :: clG u y (k + 1) E) (clG u y (k + 1) E) =
      clZ u (cond (incB u e) (y k :: rs u y (k + 1) E) (rs u y (k + 1) E)) k (e :: E)
    cases h : incB u e with
    | true =>
      show (!(y k), k) :: clG u y (k + 1) E = cond (incB u e) _ _
      rw [h, clG_clZ u y E (k + 1)]
      rfl
    | false =>
      show clG u y (k + 1) E = cond (incB u e) _ _
      rw [h, clG_clZ u y E (k + 1)]
      rfl

theorem len_rs (u : Nat) (y : Nat -> Bool) : forall (E : Edges) (k : Nat), (rs u y k E).length = degL u E
  | [], _ => rfl
  | e :: E, k => by
    show (cond (incB u e) (y k :: rs u y (k + 1) E) (rs u y (k + 1) E)).length = Found.Pnp65.bv (incB u e) + degL u E
    cases incB u e with
    | true =>
      show (rs u y (k + 1) E).length + 1 = 1 + degL u E
      rw [len_rs u y E (k + 1), Nat.add_comm]
    | false =>
      show (rs u y (k + 1) E).length = 0 + degL u E
      rw [len_rs u y E (k + 1), Nat.zero_add]

def mapCl (f : List Bool -> Clause) : List (List Bool) -> List Clause
  | [] => []
  | z :: A => f z :: mapCl f A

theorem len_mapCl (f : List Bool -> Clause) : forall A, (mapCl f A).length = A.length
  | [] => rfl
  | _ :: A => congrArg Nat.succ (len_mapCl f A)

theorem mem_mapCl (f : List Bool -> Clause) (z : List Bool) : forall A, InL z A -> memC (f z) (mapCl f A) = true
  | [], h => nomatch h
  | x :: A, h => by
    cases h with
    | inl e => rw [e]; exact memC_head (f x) _
    | inr t => exact memC_cons_r (f z) (f x) _ (mem_mapCl f z A t)

section
variable (E : Edges) (chi : Nat -> Bool)

def KZ (u : Nat) : List Clause := mapCl (fun z => clZ u z 0 E) (allBits (degL u E))

def Kall : Nat -> List Clause
  | 0 => []
  | m + 1 => Kall m ++ KZ E m

theorem block_in (u : Nat) (C : Clause) (Y : List (List Bool)) (h : memC C (blockY E chi u Y) = true) :
    memC C (KZ E u) = true := by
  cases block_form E chi u C Y h with
  | intro y hy =>
    rw [hy, clG_clZ]
    have t := allBits_complete (rs u (asg y) 0 E)
    rw [len_rs] at t
    exact mem_mapCl (fun z => clZ u z 0 E) _ _ t

theorem ts_in_Kall : forall (m : Nat) (C : Clause), memC C (ts E chi m) = true -> memC C (Kall E m) = true
  | 0, _, h => h
  | m + 1, C, h => by
    cases memC_app C _ (ts E chi m) h with
    | inl h1 => exact memC_app_l C _ _ (ts_in_Kall m C h1)
    | inr h2 => exact memC_app_r C _ _ (block_in E chi m C _ h2)

theorem len_appC (B : List Clause) : forall A : List Clause, (A ++ B).length = A.length + B.length
  | [] => (Nat.zero_add _).symm
  | _ :: A => by
    show (A ++ B).length + 1 = A.length + 1 + B.length
    rw [len_appC B A, Nat.add_right_comm]

def degSum : Nat -> Nat
  | 0 => 0
  | m + 1 => degSum m + pow2 (degL m E)

theorem len_Kall : forall m, (Kall E m).length = degSum E m
  | 0 => rfl
  | m + 1 => by
    show (Kall E m ++ KZ E m).length = degSum E m + pow2 (degL m E)
    rw [len_appC, len_Kall m]
    show _ + (mapCl _ (allBits (degL m E))).length = _
    rw [len_mapCl, length_allBits]

/-- The Tseitin formula has at most sum over u < m of 2^{deg u} distinct clauses. -/
theorem ts_distinct (m : Nat) : (dd (ts E chi m)).length <= degSum E m := by
  rw [← len_Kall]
  exact nd_le _ _ (dd_nd _) (fun D hD => ts_in_Kall E chi m D (dd_sub D _ hD))

end

theorem pow2_mono (a : Nat) : forall b, a <= b -> pow2 a <= pow2 b
  | 0, h => by
    cases a with
    | zero => exact Nat.le_refl 1
    | succ a => exact absurd h (Nat.not_succ_le_zero a)
  | b + 1, h => by
    cases Found.Pnp115.lt_succ_cases (Nat.lt_succ_of_le h) with
    | inl lt => exact Nat.le_trans (pow2_mono a b (Nat.le_of_lt_succ lt)) (Nat.le_add_right _ _)
    | inr eq => rw [eq]; exact Nat.le_refl _

theorem degSum_le (E : Edges) (D : Nat) (hd : forall u, degL u E <= D) : forall m, degSum E m <= m * pow2 D
  | 0 => Nat.zero_le _
  | m + 1 => by
    show degSum E m + pow2 (degL m E) <= (m + 1) * pow2 D
    rw [Nat.succ_mul]
    exact Nat.add_le_add (degSum_le E D hd m) (pow2_mono _ _ (hd m))

/-- The Tseitin formula of the hypercube Q_d has at most 2^d 2^{2d} distinct clauses. -/
theorem q_distinct (chi : Nat -> Bool) (d : Nat) :
    (dd (ts (Q d) chi (p2 d))).length <= p2 d * pow2 (2 * d) :=
  Nat.le_trans (ts_distinct (Q d) chi (p2 d)) (degSum_le (Q d) (2 * d) (fun u => Found.Pnp205.deg_q d u) (p2 d))

end Found.Pnp208

#print axioms Found.Pnp208.dd_sub
#print axioms Found.Pnp208.dd_nd
#print axioms Found.Pnp208.rem_len
#print axioms Found.Pnp208.rem_mem
#print axioms Found.Pnp208.nd_le
#print axioms Found.Pnp208.clG_clZ
#print axioms Found.Pnp208.len_rs
#print axioms Found.Pnp208.len_mapCl
#print axioms Found.Pnp208.mem_mapCl
#print axioms Found.Pnp208.block_in
#print axioms Found.Pnp208.ts_in_Kall
#print axioms Found.Pnp208.len_appC
#print axioms Found.Pnp208.len_Kall
#print axioms Found.Pnp208.ts_distinct
#print axioms Found.Pnp208.pow2_mono
#print axioms Found.Pnp208.degSum_le
#print axioms Found.Pnp208.q_distinct

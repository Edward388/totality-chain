/-
  T330 piece 2526. found/Pnp2526 -- W37 attack (pp), step 1: over F_3, AND_n has full degree.
  Walls avoided: W53 is attacked in the bounded bottom fan-in case (Tardos-Barrington 1998, Comput. Complexity 7,
  Thm 6 and Cor 2; original checked: author's version at renyi.hu/~tardos/david.pdf). This piece is the degree
  fact under their Corollary 2: a sum of characters chi_S over F_3 in which every S misses some variable below n
  (degree < n) never equals AND_n.
  Proof by the top Walsh coefficient: top n t is the entry of the table t at the all-ones index. It is linear
  (top_add, top_sc). The transform of a character chi_S is a point table at S (Pnp2466.W_chi), whose top entry is 0
  when S misses a variable (top_delta_low), so the top Walsh coefficient of a low-degree sum is 0 (top_low). The top
  Walsh coefficient of AND_n is +-1, never 0 (nzb_top_and). Hence no low-degree sum is AND_n (deg_and), stated for
  tables and for functions (deg_andF).
    * top, top_add, top_sc, top_zero, Low, top_delta_low, AllLow, z_sc0, top_low, nzb_top_and, deg_and, deg_andF.
  CIC dependence: none.
-/
import found.Pnp2469
namespace Found.Pnp2526
set_option autoImplicit false
open Found.Pnp2466
open Found.Pnp2466.Z3
open Found.Pnp2468 (emb tab tab_congr tab_and emb_and)
open Found.Pnp2469 (sumF tab_sumF)

/-- The entry of a table at the all-ones index. -/
def top : (n : Nat) -> Tab n -> Z3
  | 0, a => a
  | n + 1, (_, b) => top n b

theorem top_add : forall (n : Nat) (t u : Tab n), top n (tadd n t u) = zadd (top n t) (top n u)
  | 0, _, _ => rfl
  | n + 1, (_, b), (_, d) => top_add n b d

theorem top_sc (c : Z3) : forall (n : Nat) (t : Tab n), top n (tsc c n t) = zmul c (top n t)
  | 0, _ => rfl
  | n + 1, (_, b) => top_sc c n b

theorem top_zero : forall n : Nat, top n (zero n) = a0
  | 0 => rfl
  | n + 1 => top_zero n

/-- S misses some variable below n (the character has degree less than n). -/
def Low (n : Nat) (S : Nat -> Bool) : Prop := Exists fun i : Nat => i < n /\ S i = false

theorem top_delta_low : forall (n : Nat) (S : Nat -> Bool) (c : Z3), Low n S -> top n (deltaT n S c) = a0
  | 0, _, _, ⟨_, hi, _⟩ => absurd hi (Nat.not_succ_le_zero _)
  | n + 1, S, c, ⟨i, hi, hs⟩ => by
    cases h : S 0 with
    | false =>
      show top (n + 1) (cond (S 0) (zero n, deltaT n (sh S) c) (deltaT n (sh S) c, zero n)) = a0
      rw [h]
      exact top_zero n
    | true =>
      show top (n + 1) (cond (S 0) (zero n, deltaT n (sh S) c) (deltaT n (sh S) c, zero n)) = a0
      rw [h]
      show top n (deltaT n (sh S) c) = a0
      cases i with
      | zero => exact absurd (h.symm.trans hs) (fun e => Bool.noConfusion e)
      | succ j => exact top_delta_low n (sh S) c ⟨j, Nat.lt_of_succ_lt_succ hi, hs⟩

def AllLow (n : Nat) : List (Prod Z3 (Nat -> Bool)) -> Prop
  | [] => True
  | p :: L => Low n p.2 /\ AllLow n L

theorem z_sc0 : forall c : Z3, zadd (zmul c a0) a0 = a0
  | a0 => rfl
  | a1 => rfl
  | a2 => rfl

/-- **A sum of characters of degree less than n has top Walsh coefficient 0.** -/
theorem top_low (n : Nat) : forall L : List (Prod Z3 (Nat -> Bool)), AllLow n L -> top n (W n (sumChi n L)) = a0
  | [], _ => by show top n (W n (zero n)) = a0; rw [W_zero, top_zero]
  | p :: L, h => by
    show top n (W n (tadd n (tsc p.1 n (chiT n p.2)) (sumChi n L))) = a0
    rw [W_add, W_sc, W_chi, top_add, top_sc, top_delta_low n p.2 _ h.1, top_low n L h.2]
    exact z_sc0 p.1

/-- **The top Walsh coefficient of AND_n is nonzero.** -/
theorem nzb_top_and : forall n : Nat, nzb (top n (W n (andT n))) = 1
  | 0 => rfl
  | n + 1 => by
    show nzb (top n (tadd n (W n (zero n)) (tsc a2 n (W n (andT n))))) = 1
    rw [top_add, top_sc, W_zero, top_zero]
    show nzb (zmul a2 (top n (W n (andT n)))) = 1
    rw [z_nz2]
    exact nzb_top_and n

/-- **No sum of characters of degree less than n is AND_n over F_3.** -/
theorem deg_and (n : Nat) (L : List (Prod Z3 (Nat -> Bool))) (h : AllLow n L) (e : sumChi n L = andT n) : False := by
  have t := nzb_top_and n
  rw [← e, top_low n L h] at t
  exact Nat.noConfusion t

theorem deg_andF (n : Nat) (L : List (Prod Z3 (Nat -> Bool))) (h : AllLow n L)
    (e : forall x : Nat -> Bool, sumF n L x = emb (Found.Pnp2468.andB n x)) : False := by
  have e1 : tab n (sumF n L) = andT n := by
    rw [tab_congr n _ (Found.Pnp2468.andF n) (fun x => by rw [e x, emb_and]), tab_and]
  rw [tab_sumF] at e1
  exact deg_and n L h e1

end Found.Pnp2526

#print axioms Found.Pnp2526.top_add
#print axioms Found.Pnp2526.top_sc
#print axioms Found.Pnp2526.top_zero
#print axioms Found.Pnp2526.top_delta_low
#print axioms Found.Pnp2526.z_sc0
#print axioms Found.Pnp2526.top_low
#print axioms Found.Pnp2526.nzb_top_and
#print axioms Found.Pnp2526.deg_and
#print axioms Found.Pnp2526.deg_andF

/-
  T330 piece 143. found/Pnp143 -- restrictions as sequences (proof complexity ladder, step 3:
  counting restrictions for the matching switching lemma).

  With holes 0..N-1 and pigeons 0..N, a restriction is a sequence rho in allSeq (N+1) (N+1):
  pigeon i sits in hole rho i when rho i < N and is free when rho i = N. Its pair list is
  tp N rho (N+1). Proved:
    * mem_tp, tp_mem: the pairs of a sequence;
    * tp_mt: an injective sequence gives a matching over rng (N+1) x rng N;
    * agree_le1: at most one sequence of allSeq c n agrees with a given function below n;
    * seq_eq_of_pairs: two sequences with the same pairs agree on all pigeons.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp142

namespace Found.Pnp143

open Found.Pnp65 (bv cntI)
open Found.Pnp90 (allI)
open Found.Pnp115 (lsum mem_cons_cases beq_eq lt_succ_cases)
open Found.Pnp124 (allSeq allSeq_rng rng mem_rng mem_rng_of extF extF_at forced_count good)
open Found.Pnp125 (blt_of_lt lt_of_blt)
open Found.Pnp133 (Cons Compat Mt)
open Found.Pnp139 (bsel)

def tp (N : Nat) (rho : Nat -> Nat) : Nat -> List (Nat × Nat)
  | 0 => []
  | i + 1 => bsel (Nat.blt (rho i) N) ((i, rho i) :: tp N rho i) (tp N rho i)

theorem mem_tp (N : Nat) (rho : Nat -> Nat) (x : Nat × Nat) : forall k, x ∈ tp N rho k ->
    x.1 < k /\ rho x.1 < N /\ x.2 = rho x.1
  | 0, h => nomatch h
  | k + 1, h => by
    have h' : x ∈ bsel (Nat.blt (rho k) N) ((k, rho k) :: tp N rho k) (tp N rho k) := h
    cases e : Nat.blt (rho k) N with
    | true =>
      rw [e] at h'
      cases mem_cons_cases h' with
      | inl q => rw [q]; exact And.intro (Nat.lt_succ_self k) (And.intro (lt_of_blt _ _ e) rfl)
      | inr h2 =>
        have r := mem_tp N rho x k h2
        exact And.intro (Nat.lt_succ_of_lt r.1) r.2
    | false =>
      rw [e] at h'
      have r := mem_tp N rho x k h'
      exact And.intro (Nat.lt_succ_of_lt r.1) r.2

theorem tp_mem (N : Nat) (rho : Nat -> Nat) (i : Nat) (hr : rho i < N) : forall k, i < k -> (i, rho i) ∈ tp N rho k
  | 0, h => absurd h (Nat.not_lt_zero i)
  | k + 1, h => by
    show (i, rho i) ∈ bsel (Nat.blt (rho k) N) ((k, rho k) :: tp N rho k) (tp N rho k)
    cases lt_succ_cases h with
    | inl l =>
      cases Nat.blt (rho k) N with
      | true => exact List.Mem.tail _ (tp_mem N rho i hr k l)
      | false => exact tp_mem N rho i hr k l
    | inr e =>
      rw [e, blt_of_lt _ _ (e ▸ hr)]
      exact List.Mem.head _

/-- Injective on the matched pigeons. -/
def InjR (N : Nat) (rho : Nat -> Nat) : Prop :=
  forall i i', i < N + 1 -> i' < N + 1 -> rho i < N -> rho i = rho i' -> i = i'

theorem tp_mt (N : Nat) (rho : Nat -> Nat) (hi : InjR N rho) : Mt (rng (N + 1)) (rng N) (tp N rho (N + 1)) := by
  refine Mt.mk (fun x hx => ?_) (fun x hx y hy => ?_)
  · have r := mem_tp N rho x (N + 1) hx
    exact And.intro (mem_rng_of _ _ r.1) (mem_rng_of _ _ (r.2.2 ▸ r.2.1))
  · have rx := mem_tp N rho x (N + 1) hx
    have ry := mem_tp N rho y (N + 1) hy
    refine And.intro (fun e => ?_) (fun e => ?_)
    · rw [rx.2.2, ry.2.2, e]
    · have q := hi x.1 y.1 rx.1 ry.1 rx.2.1 (rx.2.2.symm.trans (e.trans ry.2.2))
      exact q

theorem cntI_all : forall n, cntI (fun _ => true) n = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (cntI_all n)

/-- At most one sequence agrees with g below n. -/
theorem agree_le1 (c : Nat) (hc : 1 <= c) (g : Nat -> Nat) (n : Nat) :
    lsum (fun f => bv (allI (fun i => Nat.beq (f i) (g i)) n)) (allSeq c n) <= 1 := by
  have fc := forced_count c (fun p f => Nat.beq (f p) (g p)) (fun _ => true)
    (fun p f f' h => by rw [h p (Nat.le_refl p)])
    (fun p f _ v w hv hw => by
      have a : v = g p := by
        have t := beq_eq _ _ hv
        rw [extF_at] at t
        exact t
      have b : w = g p := by
        have t := beq_eq _ _ hw
        rw [extF_at] at t
        exact t
      exact a.trans b.symm) n
  rw [cntI_all] at fc
  refine Found.Pnp101.cancel_r (Found.Pnp99.pow_pos' hc n) ?_
  exact Nat.le_trans fc (Nat.le_of_eq (Found.Pnp115.one_mul' _).symm)

/-- Two sequences with the same pairs agree on all pigeons. -/
theorem seq_eq_of_pairs (N : Nat) (r1 r2 : Nat -> Nat) (h1 : r1 ∈ allSeq (N + 1) (N + 1)) (h2 : r2 ∈ allSeq (N + 1) (N + 1))
    (hs : forall x, x ∈ tp N r1 (N + 1) -> x ∈ tp N r2 (N + 1))
    (hs' : forall x, x ∈ tp N r2 (N + 1) -> x ∈ tp N r1 (N + 1)) :
    forall i, i < N + 1 -> r1 i = r2 i := fun i hi => by
  cases Nat.lt_or_ge (r1 i) N with
  | inl l => exact (mem_tp N r2 _ _ (hs _ (tp_mem N r1 i l (N + 1) hi))).2.2
  | inr g1 =>
    cases Nat.lt_or_ge (r2 i) N with
    | inl l2 => exact ((mem_tp N r1 _ _ (hs' _ (tp_mem N r2 i l2 (N + 1) hi))).2.2).symm
    | inr g2 =>
      have a := allSeq_rng _ _ r1 h1 i hi
      have b := allSeq_rng _ _ r2 h2 i hi
      exact (Nat.le_antisymm (Nat.le_of_lt_succ a) g1).trans (Nat.le_antisymm (Nat.le_of_lt_succ b) g2).symm

end Found.Pnp143

#print axioms Found.Pnp143.mem_tp
#print axioms Found.Pnp143.tp_mem
#print axioms Found.Pnp143.tp_mt
#print axioms Found.Pnp143.cntI_all
#print axioms Found.Pnp143.agree_le1
#print axioms Found.Pnp143.seq_eq_of_pairs

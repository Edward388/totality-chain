/-
  T330 piece 1473. found/Pnp1473 -- predecessors below their block (route (a)-2, PNP_MAP note 91
  progress 106): a claim that passes the last-toucher check LCk at block j + 1 names a node below
  j + 1, and the default j is below j + 1 too, so every member of the claim predecessor list
  prP k C j is below j once the claims of block j pass LCk (prp_lt). With it the hypothesis
  "every predecessor is below its block" of Pnp1472.cons_rec comes from the universal LCk clause
  (cons_recL).

  dflt_lt, prc_lt, prp_lt, cons_recL.
    * prp_lt, cons_recL.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1472

namespace Found.Pnp1473

open Found.Pnp741 (dflt)
open Found.Pnp1286 (LCk clm)
open Found.Pnp1287 (prC prP)
open Found.Pnp1467 (mem_app)
open Found.Pnp1279 (CovW Cons)
open Found.Pnp1466 (wOf)
open Found.Pnp1472 (wRec vR cons_rec)

theorem dflt_lt (p : Nat -> Bool) (fl : Bool) (u j : Nat) (h : LCk p (j + 1) fl u 0) :
    dflt (clm fl u) j < j + 1 := by
  cases fl with
  | false => exact Nat.lt_succ_self j
  | true => exact h.1

theorem prc_lt (C : Nat -> Nat -> Prod Bool Nat) (j : Nat) (p : Nat -> Nat -> Nat -> Bool) :
    forall k, (forall r e, r < k -> e < 2 -> LCk (p r e) (j + 1) (C r e).1 (C r e).2 0) ->
      forall u, u ∈ prC C j k -> u < j + 1
  | 0, _, _, h => nomatch h
  | k + 1, hv, u, h => by
    cases mem_app u (prC C j k) _ h with
    | inl h1 => exact prc_lt C j p k (fun r e hr he => hv r e (Nat.lt_succ_of_lt hr) he) u h1
    | inr h2 =>
      cases h2 with
      | head => exact dflt_lt (p k 0) _ _ j (hv k 0 (Nat.lt_succ_self k) (Nat.zero_lt_succ 1))
      | tail _ h3 =>
        cases h3 with
        | head => exact dflt_lt (p k 1) _ _ j (hv k 1 (Nat.lt_succ_self k) (Nat.lt_succ_self 1))
        | tail _ h4 => exact nomatch h4

/-- Every claim predecessor of a block whose claims pass LCk is below the block. -/
theorem prp_lt (k : Nat) (C : Nat -> Nat -> Nat -> Prod Bool Nat) (p : Nat -> Nat -> Nat -> Nat -> Bool) :
    forall j, (forall r e, r < k -> e < 2 -> LCk (p j r e) j (C j r e).1 (C j r e).2 0) ->
      forall u, u ∈ prP k C j -> u < j
  | 0, _, _, h => nomatch h
  | j + 1, hv, u, h => by
    cases h with
    | head => exact Nat.lt_succ_self j
    | tail _ h' => exact prc_lt (C (j + 1)) j (p (j + 1)) k hv u h'

/-- Pnp1472.cons_rec for claim predecessor lists, the bound coming from the LCk clause. -/
theorem cons_recL {α : Type} (d : α) (k : Nat) (C : Nat -> Nat -> Nat -> Prod Bool Nat)
    (p : Nat -> Nat -> Nat -> Nat -> Bool) (F : Nat -> List α -> α) (J : Nat -> Bool) (g : Nat -> α)
    (blk : Nat -> Nat) (n : Nat) (hinc : forall t, t + 1 < n -> blk t < blk (t + 1))
    (hL : forall i, i < n -> forall r e, r < k -> e < 2 -> LCk (p (blk i) r e) (blk i) (C (blk i) r e).1 (C (blk i) r e).2 0)
    (hJ : forall i, i < n -> J (blk i) = false)
    (hC : forall i, i < n -> CovW (prP k C) J (wOf blk (vR d (prP k C) F J g blk) n) (blk i)) :
    Cons d (prP k C) F J g (wRec d (prP k C) F J g blk n) :=
  cons_rec d (prP k C) F J g blk n hinc (fun i hi u hu => prp_lt k C p (blk i) (hL i hi) u hu) hJ hC

end Found.Pnp1473

#print axioms Found.Pnp1473.dflt_lt
#print axioms Found.Pnp1473.prc_lt
#print axioms Found.Pnp1473.prp_lt
#print axioms Found.Pnp1473.cons_recL

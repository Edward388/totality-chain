/-
  T330 piece 3661. found/Pnp3661 -- chain 3, step c5d-15o: the layer indices of window 4's layer list are primes.
  Every entry of glOf S R ps kd n t L carries the index kAt R ps kd l; by window 4's kAt_ok it is at least 1 and prime
  when kd and the first R entries of ps are (prime_glOf). With the index bound of lay_glOf (Pnp3648), vb_vecsQP
  (Pnp3660) on window 4's layer list needs only uniform numeric conditions over the indices q <= K (vb_vecsGl).
    * prime_glOf, vb_vecsGl.
  Lean 4 core only, proofs by hand, no axioms.
-/
import found.Pnp3660
import found.Pnp3648

namespace Found.Pnp3661
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3001 (VB)
open Found.Pnp3215 (Mz)
open Found.Pnp3251 (WF)
open Found.Pnp3259 (EW envB)
open Found.Pnp3276 (envQ)
open Found.Pnp3306 (glTy encGL)
open Found.Pnp3310 (vTy)
open Found.Pnp3347 (tupT frontAt qTy)
open Found.Pnp3653 (fA)

/-- **every layer index of glOf is a prime at least 1.** -/
theorem prime_glOf (S : List LibAccTimedSlots.Slot) (R : Nat) (ps : List Nat) (kd n t : Nat)
    (hkd : 1 <= kd /\ LibZp.Prime1 kd)
    (hps : forall i, i < R -> 1 <= LibAccPrimeList.nthD ps i /\ LibZp.Prime1 (LibAccPrimeList.nthD ps i)) :
    forall (L : Nat) (y : Ty.D glTy), List.Mem y ((LibAccToLCGL.glOf S R ps kd n t L).map encGL) ->
      Nat.le 1 y.2.1 /\ LibZp.Prime1 y.2.1
  | 0, _, h => nomatch h
  | L + 1, _, .head _ => LibAccToLCGL.kAt_ok R ps kd hkd hps (L + 1)
  | L + 1, y, .tail _ h => prime_glOf S R ps kd n t hkd hps L y h

variable {G : List Ty}

/-- **the seed vectors over a layer list term denoting glOf, from uniform conditions over the indices.** -/
theorem vb_vecsGl (Gt : Tm G (.list glTy)) (eT BT tT : Tm G .nat) (r : Env G)
    (S : List LibAccTimedSlots.Slot) (R : Nat) (ps : List Nat) (kd n t L K : Nat)
    (hden : den Gt r = (LibAccToLCGL.glOf S R ps kd n t L).map encGL)
    (hkd : 1 <= kd /\ LibZp.Prime1 kd)
    (hps : forall i, i < R -> 1 <= LibAccPrimeList.nthD ps i /\ LibZp.Prime1 (LibAccPrimeList.nthD ps i))
    (hkK : kd <= K) (hpK : forall i, i < R -> LibAccPrimeList.nthD ps i <= K)
    (e0 B0 t0 X N Z : Nat)
    (he0 : den eT r = e0) (hB0 : den BT r = B0) (ht0 : den tT r = t0)
    (hl : VB (WF (Mz Z)) Gt r) (he : VB (WF (Mz Z)) eT r) (hB : VB (WF (Mz Z)) BT r) (ht : VB (WF (Mz Z)) tT r)
    (hn : (cV (vc (.list vTy) ([] : Ty.D (.list vTy)))).length <= WF (Mz Z))
    (hKX : Nat.le (K + 1) X) (hKN : Nat.le (K + 1) N)
    (h2 : Nat.le (e0 + 1) X) (h4 : Nat.le B0 X) (h5 : Nat.le t0 X) (hN2 : Nat.le (e0 + 1) N)
    (hZ : forall q, q <= K -> (cV (envCode (envQ q e0 B0 t0))).length <= Z)
    (h14 : envB (EW X N) 14 <= Z) (h8 : envB (EW X N) 8 <= Z)
    (hEK : forall q, q <= K -> Nat.le (Nat.pow (Nat.succ q) (e0 + 1)) Z)
    (hK : forall q, q <= K ->
      Nat.le (Nat.pow (Nat.mul (Nat.pow (Nat.succ q) (e0 + 1)) (Nat.pow (Nat.succ q) (e0 + 1))) t0) Z)
    (htc : forall x, List.Mem x (den Gt r) ->
      (cV (vc qTy (den (tupT (fA eT BT tT).1 (fA eT BT tT).2.1 (fA eT BT tT).2.2.1 (fA eT BT tT).2.2.2) (Env.cons x r)))).length <= WF (Mz Z))
    (hres : forall x, List.Mem x (den Gt r) ->
      (cV (vc (.list (.list (.list .nat)))
        (den (frontAt (fA eT BT tT).1 (fA eT BT tT).2.1 (fA eT BT tT).2.2.1 (fA eT BT tT).2.2.2) (Env.cons x r)))).length <= WF (Mz Z))
    (hc : (cV (vc (.list vTy) (LibAccFqRounds.mapL (fun x => den (frontAt (fA eT BT tT).1 (fA eT BT tT).2.1
      (fA eT BT tT).2.2.1 (fA eT BT tT).2.2.2) (Env.cons x r)) (den Gt r)))).length <= WF (Mz Z)) :
    VB (WF (Mz Z)) (Found.Pnp3348.vecsQT Gt eT BT tT) r := by
  have hlay : forall x, List.Mem x (den Gt r) -> Nat.le x.2.1 K := fun x hx =>
    (Found.Pnp3648.lay_glOf S R ps kd n t K hkK hpK L x (hden ▸ hx)).2.2
  refine Found.Pnp3660.vb_vecsQP Gt eT BT tT r e0 B0 t0 X N Z he0 hB0 ht0 hl he hB ht hn
    (fun x hx => prime_glOf S R ps kd n t hkd hps L x (hden ▸ hx))
    (fun x hx => ⟨Nat.le_trans (Nat.succ_le_succ (hlay x hx)) hKX, Nat.le_trans (Nat.succ_le_succ (hlay x hx)) hKN⟩)
    h2 h4 h5 hN2 (fun x hx => hZ x.2.1 (hlay x hx)) h14 h8 (fun x hx => hEK x.2.1 (hlay x hx))
    (fun x hx => hK x.2.1 (hlay x hx)) htc hres hc

end Found.Pnp3661

#print axioms Found.Pnp3661.prime_glOf
#print axioms Found.Pnp3661.vb_vecsGl

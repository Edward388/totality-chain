/-
  lib/TraceNonzero.lean — T46 shared library: an element of nonzero trace, found by search (characteristic p,
  no zero divisors, decidable equality):
    split_trace       every list either contains θ with Tr_(e+1)(θ) ≠ 0 or has trace 0 throughout
    trace_nonzero     distinct L with p^e < |L| ⇒ ∃ θ ∈ L, Tr_(e+1)(θ) ≠ 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TrPRoots

namespace LibTraceNonzero
open DetChain LibRing LibASFrob

variable {R : Type} [DecidableEq R] (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

theorem split_trace (e : Nat) : ∀ L : List R,
    (∃ θ, θ ∈ L ∧ trc K k θ (e + 1) ≠ K.zero) ∨ (∀ a, a ∈ L → trc K k a (e + 1) = K.zero)
  | [] => Or.inr (fun _ h => nomatch h)
  | b :: L =>
    match decEq (trc K k b (e + 1)) K.zero with
    | isFalse hb => Or.inl ⟨b, List.Mem.head _, hb⟩
    | isTrue hb =>
      match split_trace e L with
      | Or.inl ⟨θ, hθ, hn⟩ => Or.inl ⟨θ, List.Mem.tail _ hθ, hn⟩
      | Or.inr hall => Or.inr (fun a ha => by
          cases ha with
          | head => exact hb
          | tail _ h => exact hall a h)

include hp hc in
/-- **More than p^e distinct elements contain one of nonzero trace.** -/
theorem trace_nonzero (hK : NoZD K) (h10 : K.one ≠ K.zero) (k' : Nat) (hk : k = k' + 1) (e : Nat) (L : List R)
    (hd : LibPoly.Dist L) (hL : (k + 1) ^ e < L.length) : ∃ θ, θ ∈ L ∧ trc K k θ (e + 1) ≠ K.zero :=
  match split_trace K k e L with
  | Or.inl h => h
  | Or.inr hall => absurd (LibTrPRoots.trace_roots_bound K k hp hc hK h10 k' hk e L hd hall) (Nat.not_le_of_gt hL)

end LibTraceNonzero

#print axioms LibTraceNonzero.split_trace
#print axioms LibTraceNonzero.trace_nonzero

/-
  lib/AddH90Full.lean — T46 shared library: additive Hilbert 90 for every degree (characteristic p = k+1 ≥ 2).
  If nonzero elements are invertible and F_(p^(e+1)) has more than p^e distinct elements in R (listed in L), then
    add_h90_full   Tr_(e+1)(a) = 0 ⇒ ∃ c, c^p − c = a
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TraceNonzero

namespace LibAddH90Full
open DetChain LibRing LibASFrob

variable {R : Type} [DecidableEq R] (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

include hp hc in
/-- **Additive Hilbert 90 in every degree.** -/
theorem add_h90_full (hK : NoZD K) (h10 : K.one ≠ K.zero) (hinv : ∀ x : R, x ≠ K.zero → ∃ y, K.mul x y = K.one)
    (k' : Nat) (hk : k = k' + 1) (e : Nat) (L : List R) (hd : LibPoly.Dist L) (hL : (k + 1) ^ e < L.length)
    (hfix : ∀ θ, θ ∈ L → pw K θ ((k + 1) ^ (e + 1)) = θ) (a : R) (ha : trc K k a (e + 1) = K.zero) :
    ∃ c : R, sub K (pw K c (k + 1)) c = a :=
  match LibTraceNonzero.trace_nonzero K k hp hc hK h10 k' hk e L hd hL with
  | ⟨θ, hθ, hn⟩ =>
    match hinv _ hn with
    | ⟨v, hv⟩ => LibAddH90Trace.add_h90_trace K k hp hc a θ v (e + 1) (hfix θ hθ) hv ha

end LibAddH90Full

#print axioms LibAddH90Full.add_h90_full

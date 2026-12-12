/-
  lib/BWNonzero.lean — T46 shared library: a Hilbert 90 witness that is not zero (no zero divisors, characteristic
  p = k+1 ≥ 2, decidable equality). For z ≠ 0:
    bW_roots_bound   distinct θ ∈ L all with b_θ = 0 (degree e+1) ⇒ |L| ≤ p^e
    bW_nonzero       distinct L with p^e < |L| ⇒ ∃ θ ∈ L, b_θ ≠ 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.BPoly

namespace LibBWNonzero
open DetChain LibRing LibPolyCRing LibNormFp LibH90Witness LibBPoly

variable {R : Type} [DecidableEq R] (K : CRing R) (k : Nat)

theorem bW_roots_bound (hK : NoZD K) (h10 : K.one ≠ K.zero) (k' : Nat) (hk : k = k' + 1) (z : R) (hz : z ≠ K.zero)
    (e : Nat) (L : List R) (hd : LibPoly.Dist L) (hr : ∀ a, a ∈ L → bW K k z a (e + 1) = K.zero) :
    L.length ≤ (k + 1) ^ e := by
  have ht := top_BP K k h10 k' hk z e
  have hN : nrmF K k z e ≠ K.zero := fun h0 => hz (LibNormNonzero.nrm_eq_zero K k hK h10 z e h0)
  have h1 : LibSylvRes.cf K (BP K k z (e + 1)).1 ((k + 1) ^ e) ≠ K.zero := by rw [ht.1]; exact hN
  have hlen := LibPtRootBound.len_of_top K (BP K k z (e + 1)).1 (BP K k z (e + 1)).2 _ h1 ht.2
  have hf : BP K k z (e + 1) ≠ (polyR K).zero := fun h0 => h1 (by rw [h0]; rfl)
  have hb := LibPtRootBound.root_bound K hK h10 _ hf L hd (fun a ha => by rw [evP_BP]; exact hr a ha)
  rw [hlen] at hb
  exact Nat.le_of_succ_le_succ hb

theorem split_bW (z : R) (e : Nat) : ∀ L : List R,
    (∃ θ, θ ∈ L ∧ bW K k z θ (e + 1) ≠ K.zero) ∨ (∀ a, a ∈ L → bW K k z a (e + 1) = K.zero)
  | [] => Or.inr (fun _ h => nomatch h)
  | b :: L =>
    match decEq (bW K k z b (e + 1)) K.zero with
    | isFalse hb => Or.inl ⟨b, List.Mem.head _, hb⟩
    | isTrue hb =>
      match split_bW z e L with
      | Or.inl ⟨θ, hθ, hn⟩ => Or.inl ⟨θ, List.Mem.tail _ hθ, hn⟩
      | Or.inr hall => Or.inr (fun a ha => by
          cases ha with
          | head => exact hb
          | tail _ h => exact hall a h)

theorem bW_nonzero (hK : NoZD K) (h10 : K.one ≠ K.zero) (k' : Nat) (hk : k = k' + 1) (z : R) (hz : z ≠ K.zero)
    (e : Nat) (L : List R) (hd : LibPoly.Dist L) (hL : (k + 1) ^ e < L.length) :
    ∃ θ, θ ∈ L ∧ bW K k z θ (e + 1) ≠ K.zero :=
  match split_bW K k z e L with
  | Or.inl h => h
  | Or.inr hall => absurd (bW_roots_bound K k hK h10 k' hk z hz e L hd hall) (Nat.not_le_of_gt hL)

end LibBWNonzero

#print axioms LibBWNonzero.bW_roots_bound
#print axioms LibBWNonzero.split_bW
#print axioms LibBWNonzero.bW_nonzero

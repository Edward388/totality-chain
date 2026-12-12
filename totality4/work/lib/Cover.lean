/-
  lib/Cover.lean — T46 shared library, cycle 97: interval covering (covering argument in the parameter β).

  Ordered ring (K, P), total order htot, w ≥ 0 (by induction, without a floor function):
    center a w k        a + k·2w + w
    cover               a ≤ t ≤ a + (n+1)·2w ⇒ ∃ k ≤ n, |t − center k| ≤ w
    cover_prop          if Q holds on the boxes (|t − center k| ≤ w) for all k ≤ n, then Q holds on all of [a, a + (n+1)·2w]
  (agent3 open/CERT_MIDDLE_RANGE.md "Covering in β … to be proved": from per-box certificates to the whole interval.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TMOps

namespace LibCover
open DetChain LibRing LibCS LibGron LibCauchy LibTM

variable {R : Type} (K : CRing R) (P : Pos K) (htot : ∀ x, P.nn x ∨ P.nn (K.neg x))

def center (a w : R) (k : Nat) : R := K.add (K.add a (K.mul (castN K k) (K.add w w))) w

include htot in
/-- **Covering.** -/
theorem cover {w : R} (hw : P.nn w) : ∀ (n : Nat) (a t : R), le K P a t →
    le K P t (K.add a (K.mul (castN K (n + 1)) (K.add w w))) →
    ∃ k, k ≤ n ∧ Close K P w t (center K a w k)
  | 0, a, t, h1, h2 => by
    refine ⟨0, Nat.le_refl 0, ?_, ?_⟩
    · unfold le; unfold le at h2
      rw [show sub K w (sub K t (center K a w 0)) = sub K (K.add a (K.mul (castN K 1) (K.add w w))) t by
        show _ = sub K (K.add a (K.mul (K.add K.one K.zero) (K.add w w))) t
        show sub K w (sub K t (K.add (K.add a (K.mul K.zero (K.add w w))) w)) = _; lib_ring]
      exact h2
    · unfold le; unfold le at h1
      rw [show sub K w (sub K (center K a w 0) t) = sub K t a by
        show sub K w (sub K (K.add (K.add a (K.mul K.zero (K.add w w))) w) t) = _; lib_ring]
      exact h1
  | n + 1, a, t, h1, h2 => by
    cases htot (sub K t (K.add a (K.add w w))) with
    | inr hle =>
      refine ⟨0, Nat.zero_le _, ?_, ?_⟩
      · unfold le
        rw [show sub K w (sub K t (center K a w 0)) = K.neg (sub K t (K.add a (K.add w w))) by
          show sub K w (sub K t (K.add (K.add a (K.mul K.zero (K.add w w))) w)) = _; lib_ring]
        exact hle
      · unfold le; unfold le at h1
        rw [show sub K w (sub K (center K a w 0) t) = sub K t a by
          show sub K w (sub K (K.add (K.add a (K.mul K.zero (K.add w w))) w) t) = _; lib_ring]
        exact h1
    | inl hge =>
      have h1' : le K P (K.add a (K.add w w)) t := by
        unfold le; exact hge
      have h2' : le K P t (K.add (K.add a (K.add w w)) (K.mul (castN K (n + 1)) (K.add w w))) := by
        unfold le; unfold le at h2
        rw [show sub K (K.add (K.add a (K.add w w)) (K.mul (castN K (n + 1)) (K.add w w))) t
          = sub K (K.add a (K.mul (castN K (n + 1 + 1)) (K.add w w))) t by
            show _ = sub K (K.add a (K.mul (K.add K.one (castN K (n + 1))) (K.add w w))) t; lib_ring]
        exact h2
      obtain ⟨k, hk, hc⟩ := cover hw n (K.add a (K.add w w)) t h1' h2'
      refine ⟨k + 1, Nat.succ_le_succ hk, ?_⟩
      rw [show center K a w (k + 1) = center K (K.add a (K.add w w)) w k by
        show K.add (K.add a (K.mul (K.add K.one (castN K k)) (K.add w w))) w = _
        unfold center; lib_ring]
      exact hc

include htot in
/-- **Holds on every box ⇒ holds on the whole interval.** -/
theorem cover_prop {w : R} (hw : P.nn w) (n : Nat) (a : R) (Q : R → Prop)
    (hQ : ∀ k, k ≤ n → ∀ t, Close K P w t (center K a w k) → Q t)
    (t : R) (h1 : le K P a t) (h2 : le K P t (K.add a (K.mul (castN K (n + 1)) (K.add w w)))) : Q t := by
  obtain ⟨k, hk, hc⟩ := cover K P htot hw n a t h1 h2
  exact hQ k hk t hc

end LibCover

#print axioms LibCover.cover
#print axioms LibCover.cover_prop

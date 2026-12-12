/-
  ns/TeleSum.lean — T37 cycle 941 (goal G624c, piece 1): telescoping bounds for the lattice sums of ForceSob, over any
  commutative ring with a nonnegative cone (ℚ included).
    tele_le     a_n + b_{n+1} ≤ b_n for all n  ⇒  Σ_{n<N} a_n + b_N ≤ b_0
    basel_le    z_0 ≤ w_0 = 1, z_{n+1} + w_{n+1} ≤ w_n, w ≥ 0  ⇒  Σ_{n<N} z_n ≤ 2
                (with z_n = 1/(n+1)², w_n = 1/(n+1): the Basel partial sums are bounded uniformly in N, since
                1/(n+2)² ≤ 1/((n+1)(n+2)) = 1/(n+1) − 1/(n+2)).
  The shell count of the lattice cube (24n² + 2 points with |k|_∞ = n) then gives Σ_{0<|k|_∞≤N} |k|^{−4} ≤ C
  uniformly in N.

  Lean 4 core plus NSChain (Cone, Le, sumN), ns/DyadicLarge, lib/RingTac.
-/
import ns.DyadicLarge
import lib.RingTac

namespace TeleSum
open DetChain NSChain LibRing DyadicLarge

section Gen
variable {R : Type} (K : CRing R) (P : Cone K)

theorem tele_le (a b : Nat → R) (h : ∀ n, Le K P (K.add (a n) (b (n + 1))) (b n)) :
    ∀ N, Le K P (K.add (sumN K a N) (b N)) (b 0)
  | 0 => ⟨K.zero, P.nn_zero, by show K.add (K.add K.zero (b 0)) K.zero = b 0; lib_ring⟩
  | N + 1 => by
    have ih := tele_le a b h N
    cases h N with
    | intro d hd => cases ih with
      | intro d' hd' =>
        refine ⟨K.add d d', P.nn_add _ _ hd.1 hd'.1, ?_⟩
        show K.add (K.add (K.add (sumN K a N) (a N)) (b (N + 1))) (K.add d d') = b 0
        rw [← hd'.2, ← hd.2]; lib_ring

theorem basel_le (z w : Nat → R) (hw : ∀ n, P.nn (w n)) (hw0 : w 0 = K.one) (hz0 : Le K P (z 0) K.one)
    (h : ∀ n, Le K P (K.add (z (n + 1)) (w (n + 1))) (w n)) :
    ∀ N, Le K P (sumN K z N) (K.add K.one K.one)
  | 0 => ⟨K.add K.one K.one, P.nn_add _ _ (by have := P.nn_sq K.one; rwa [K.one_mul] at this)
      (by have := P.nn_sq K.one; rwa [K.one_mul] at this), by show K.add K.zero _ = _; lib_ring⟩
  | N + 1 => by
    -- Σ_{n<N+1} z_n = z_0 + Σ_{n<N} z_{n+1} ≤ 1 + (w_0 − w_N) ≤ 1 + 1
    have t := tele_le K P (fun n => z (n + 1)) w h N
    have shift : ∀ M, sumN K z (M + 1) = K.add (z 0) (sumN K (fun n => z (n + 1)) M) := by
      intro M
      induction M with
      | zero => show K.add K.zero (z 0) = K.add (z 0) K.zero; lib_ring
      | succ M ih =>
        show K.add (sumN K z (M + 1)) (z (M + 1)) = K.add (z 0) (K.add (sumN K (fun n => z (n + 1)) M) (z (M + 1)))
        rw [ih]; lib_ring
    rw [shift]
    rw [hw0] at t
    cases t with
    | intro d hd => cases hz0 with
      | intro d0 hd0 =>
        refine ⟨K.add d0 (K.add d (w N)), P.nn_add _ _ hd0.1 (P.nn_add _ _ hd.1 (hw N)), ?_⟩
        rw [← hd.2]
        calc _ = K.add (K.add (z 0) d0) (K.add (K.add (sumN K (fun n => z (n + 1)) N) (w N)) d) := by lib_ring
          _ = K.add K.one (K.add (K.add (sumN K (fun n => z (n + 1)) N) (w N)) d) := by rw [hd0.2]
          _ = _ := by rw [hd.2]

end Gen

end TeleSum

#print axioms TeleSum.tele_le
#print axioms TeleSum.basel_le

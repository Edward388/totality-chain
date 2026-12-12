/-
  ns/RealBridge.lean — T37 cycle 1866 (goal G860a, real layer): the NS ordered ring (OrdR, cone order Le) as a positive
  cone of the shared Cauchy-real library (lib/CauchySeq), and a squared rate with an Archimedean hypothesis gives a
  Cauchy sequence in the library sense:
    posO              the cone of O as LibCS.Pos
    le_of_Le          Le x y  ⇒  le x y
    close_of_sq       (a − b)² ≤ q², q ≥ 0  ⇒  Close q a b
    close_mono        Close e a b, e ≤ e'  ⇒  Close e' a b
    cauchy_of_sq_rate (s_{j+J} − s_j)² ≤ b_j for all j, J, and for every e > 0 some q, N with q + q ≤ e and b_N ≤ q²
                      ⇒  Cauchy s
  This turns the explicit moduli of DyadicCoef/StepCauchy into elements of the Cauchy reals (lib/CReal).
  Lean 4 core plus ns/DyadicSmallGlobal, lib/CauchySeq.
-/
import ns.DyadicSmallGlobal
import lib.CauchySeq

namespace RealBridge
open DetChain NSChain DyadicSmallGlobal LibRing LibCS LibGron LibCauchy

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

def posO : Pos K := { nn := O.nn, nn_sq := O.nn_sq, nn_add := O.nn_add, nn_mul := O.nn_mul, nn_zero := O.nn_zero }

theorem le_of_Le {x y : R} (h : Le K O.toCone x y) : LibGron.le K (posO K O) x y := by
  cases h with
  | intro d hd =>
    show O.nn (sub K y x)
    rw [← hd.2, show sub K (K.add x d) x = d by lib_ring]
    exact hd.1

theorem close_of_sq (a b q : R) (hq : O.nn q)
    (h : Le K O.toCone (K.mul (sub K a b) (sub K a b)) (K.mul q q)) : Close K (posO K O) q a b := by
  have h1 := le_of_sq_le K O (sub K a b) q hq h
  have e : K.mul (sub K b a) (sub K b a) = K.mul (sub K a b) (sub K a b) := by lib_ring
  have h2 := le_of_sq_le K O (sub K b a) q hq (by rw [e]; exact h)
  exact ⟨le_of_Le K O h1, le_of_Le K O h2⟩

theorem le_dest' {m p : Nat} (h : m ≤ p) : ∃ d, m + d = p := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    cases ih with
    | intro d hd => exact ⟨d + 1, congrArg Nat.succ hd⟩

theorem close_mono (P : Pos K) {e e' a b : R} (h : Close K P e a b) (he : LibGron.le K P e e') : Close K P e' a b :=
  ⟨LibGron.le_trans K P h.1 he, LibGron.le_trans K P h.2 he⟩

theorem cauchy_of_sq_rate (s b : Nat → R)
    (hb : ∀ j J, Le K O.toCone (K.mul (sub K (s (j + J)) (s j)) (sub K (s (j + J)) (s j))) (b j))
    (arch : ∀ e, PosE K (posO K O) e → ∃ q N, O.nn q ∧ Le K O.toCone (K.add q q) e ∧ Le K O.toCone (b N) (K.mul q q)) :
    Cauchy K (posO K O) s := by
  intro e he
  cases arch e he with
  | intro q hq' =>
    cases hq' with
    | intro N hN =>
      refine ⟨N, fun m n hm hn => ?_⟩
      cases le_dest' hm with
      | intro k hk =>
        cases le_dest' hn with
        | intro k' hk' =>
          have c1 := close_of_sq K O (s (N + k)) (s N) q hN.1 (le_trans' K O.toCone _ _ _ (hb N k) hN.2.2)
          have c2 := close_of_sq K O (s (N + k')) (s N) q hN.1 (le_trans' K O.toCone _ _ _ (hb N k') hN.2.2)
          rw [hk] at c1
          rw [hk'] at c2
          exact close_mono K (posO K O) (close_tri K (posO K O) c1 (close_symm K (posO K O) c2)) (le_of_Le K O hN.2.1)

end Gen
end RealBridge

#print axioms RealBridge.le_of_Le
#print axioms RealBridge.close_of_sq
#print axioms RealBridge.le_dest'
#print axioms RealBridge.close_mono
#print axioms RealBridge.cauchy_of_sq_rate

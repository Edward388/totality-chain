/-
  ns/TwoLevel.lean — T37 cycle 833 (goal G543): the time-summed absorption lemma for the semi-implicit low modes,
  over any ordered ring (ℚ included): if for every t
    4E_{t+1} + 7G_{t+1} ≤ 4E_t + G_t + 4R_t
  (from SemiWStep2 + LowMode: the new-state dissipation 2G_{t+1} minus a quarter of G_{t+1} + G_t), then with
  Φ_t = 4E_t + G_t,
    Φ_T + 6·Σ_{t<T} G_{t+1} ≤ Φ_0 + 4·Σ_{t<T} R_t.

  Lean 4 core plus NSChain (sumN), ns/DyadicLarge (le_add'), lib/RingTac.
-/
import ns.DyadicLarge
import lib.RingTac

namespace TwoLevel
open DetChain NSChain LibRing DyadicLarge

section Gen
variable {R : Type} (K : CRing R) (P : Cone K)

def c4 (y : R) : R := K.add (K.add y y) (K.add y y)
def c6 (y : R) : R := K.add (K.add (K.add y y) (K.add y y)) (K.add y y)
def c7 (y : R) : R := K.add (c6 K y) y

theorem two_level (E G Rr : Nat → R)
    (st : ∀ t, Le K P (K.add (c4 K (E (t + 1))) (c7 K (G (t + 1)))) (K.add (K.add (c4 K (E t)) (G t)) (c4 K (Rr t)))) :
    ∀ T, Le K P (K.add (K.add (c4 K (E T)) (G T)) (c6 K (sumN K (fun t => G (t + 1)) T)))
      (K.add (K.add (c4 K (E 0)) (G 0)) (c4 K (sumN K Rr T)))
  | 0 => by
    refine ⟨K.zero, P.nn_zero, ?_⟩
    show K.add (K.add (K.add (c4 K (E 0)) (G 0)) (c6 K K.zero)) K.zero = K.add (K.add (c4 K (E 0)) (G 0)) (c4 K K.zero)
    unfold c4 c6; lib_ring
  | T + 1 => by
    have ih := two_level E G Rr st T
    have s := le_add' K P _ _ _ _ (st T) (le_refl' K P (c6 K (sumN K (fun t => G (t + 1)) T)))
    have s2 := le_add' K P _ _ _ _ ih (le_refl' K P (c4 K (Rr T)))
    have l : K.add (K.add (c4 K (E (T + 1))) (G (T + 1))) (c6 K (K.add (sumN K (fun t => G (t + 1)) T) (G (T + 1))))
        = K.add (K.add (c4 K (E (T + 1))) (c7 K (G (T + 1)))) (c6 K (sumN K (fun t => G (t + 1)) T)) := by
      unfold c7; unfold c6; unfold c4; lib_ring
    have r1 : K.add (K.add (K.add (c4 K (E T)) (G T)) (c4 K (Rr T))) (c6 K (sumN K (fun t => G (t + 1)) T))
        = K.add (K.add (K.add (c4 K (E T)) (G T)) (c6 K (sumN K (fun t => G (t + 1)) T))) (c4 K (Rr T)) := by
      unfold c4 c6; lib_ring
    have r2 : K.add (K.add (K.add (c4 K (E 0)) (G 0)) (c4 K (sumN K Rr T))) (c4 K (Rr T))
        = K.add (K.add (c4 K (E 0)) (G 0)) (c4 K (K.add (sumN K Rr T) (Rr T))) := by
      unfold c4; lib_ring
    show Le K P (K.add (K.add (c4 K (E (T + 1))) (G (T + 1))) (c6 K (K.add (sumN K (fun t => G (t + 1)) T) (G (T + 1)))))
      (K.add (K.add (c4 K (E 0)) (G 0)) (c4 K (K.add (sumN K Rr T) (Rr T))))
    rw [l, ← r2]; rw [r1] at s
    exact le_trans' K P _ _ _ s s2

end Gen

end TwoLevel

#print axioms TwoLevel.two_level

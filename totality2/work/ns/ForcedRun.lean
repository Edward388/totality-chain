/-
  ns/ForcedRun.lean — T37 cycle 122: the forced Leray inequality along a whole run.

  Lean 4 core plus ns/ForcedLeray, lib/Gronwall (le arithmetic), lib/RingTac. If every step satisfies
      2E_{t+1} + hν D_t ≤ 2E_t + c F_t      (ForcedLeray.forced_step, c = h/ν)
  then for every T
      2E_T + hν Σ_{t<T} D_t ≤ 2E_0 + c Σ_{t<T} F_t.
  With F_t = ‖f‖² constant: energy grows at most linearly, and the total dissipation is bounded by the
  initial energy plus the work of the force — every truncation, every dimension.
-/
import ns.ForcedLeray

namespace ForcedRun
open DetChain NSChain LibRing LibCS LibGron

variable {R : Type} (K : CRing R) (P : Pos K)

def acc (d : Nat → R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (acc d n) (d n)

theorem run (E D F : Nat → R) (hnu c : R)
    (step : ∀ t, le K P (K.add (K.add (E (t + 1)) (E (t + 1))) (K.mul hnu (D t)))
                        (K.add (K.add (E t) (E t)) (K.mul c (F t)))) :
    ∀ T, le K P (K.add (K.add (E T) (E T)) (K.mul hnu (acc K D T)))
                (K.add (K.add (E 0) (E 0)) (K.mul c (acc K F T)))
  | 0 => by
    unfold le
    rw [show sub K (K.add (K.add (E 0) (E 0)) (K.mul c (acc K F 0))) (K.add (K.add (E 0) (E 0)) (K.mul hnu (acc K D 0)))
        = K.zero by show sub K (K.add (K.add (E 0) (E 0)) (K.mul c K.zero)) (K.add (K.add (E 0) (E 0)) (K.mul hnu K.zero)) = K.zero; lib_ring]
    exact P.nn_zero
  | T + 1 => by
    have ih := run E D F hnu c step T
    have s := step T
    unfold le at ih s ⊢
    rw [show sub K (K.add (K.add (E 0) (E 0)) (K.mul c (acc K F (T + 1))))
          (K.add (K.add (E (T + 1)) (E (T + 1))) (K.mul hnu (acc K D (T + 1))))
        = K.add (sub K (K.add (K.add (E 0) (E 0)) (K.mul c (acc K F T))) (K.add (K.add (E T) (E T)) (K.mul hnu (acc K D T))))
            (sub K (K.add (K.add (E T) (E T)) (K.mul c (F T))) (K.add (K.add (E (T + 1)) (E (T + 1))) (K.mul hnu (D T)))) by
      show sub K (K.add (K.add (E 0) (E 0)) (K.mul c (K.add (acc K F T) (F T))))
          (K.add (K.add (E (T + 1)) (E (T + 1))) (K.mul hnu (K.add (acc K D T) (D T)))) = _
      lib_ring]
    exact P.nn_add _ _ ih s

end ForcedRun

#print axioms ForcedRun.run

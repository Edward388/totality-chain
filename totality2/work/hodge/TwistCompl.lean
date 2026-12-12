/-
  hodge/TwistCompl.lean — T41 cycle 1438 (goal G827 — done): complex conjugation commutes with the Galois action.
  For m = m' + 1, a unit t and entries in (0, m):
    twist_compl   t·(m − c) = m − t·c
  (PairTwist.twist_pair entrywise). So conjugation acts on Galois orbits of Hodge characters, and t ↦ −t is the
  same as conjugation on each orbit.

  Lean 4 core plus hodge/PairTwist, hodge/GaloisOrbit (twist).
-/
import hodge.PairTwist
import hodge.GaloisOrbit

namespace TwistCompl
open PairsSplit

theorem twist_compl (m' t : Nat) (hg : Nat.gcd t (m' + 1) = 1) : ∀ c : List Nat, c.all (inR (m' + 1)) = true →
    GaloisOrbit.twist (m' + 1) t (c.map (fun x => m' + 1 - x))
      = (GaloisOrbit.twist (m' + 1) t c).map (fun x => m' + 1 - x)
  | [], _ => rfl
  | x :: c, hr => by
    have hr' : (inR (m' + 1) x && c.all (inR (m' + 1))) = true := hr
    have hx0 : 0 < x := Nat.le_of_ble_eq_true (andL (andL hr'))
    have hxm : x < m' + 1 := Nat.le_of_ble_eq_true (andR (andL hr'))
    have ih := twist_compl m' t hg c (andR hr')
    show (t * (m' + 1 - x)) % (m' + 1) :: GaloisOrbit.twist (m' + 1) t (c.map (fun x => m' + 1 - x))
      = (m' + 1 - (t * x) % (m' + 1)) :: (GaloisOrbit.twist (m' + 1) t c).map (fun x => m' + 1 - x)
    rw [PairTwist.twist_pair m' t x hg hx0 hxm, ih]

end TwistCompl

#print axioms TwistCompl.twist_compl

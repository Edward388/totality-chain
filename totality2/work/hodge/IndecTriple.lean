/-
  hodge/IndecTriple.lean — T41 cycle 744 (goal G457): a three-element character with no entry m/2 is
  indecomposable, for every m ≥ 2; so every Triple-family character [a, h+a, 2h−2a] with no entry equal to h is
  indecomposable.

  Lean 4 core plus hodge/PairReduce (single_iff), hodge/Triple (triple_bal), hodge/Indecomp (indec, splits).
    indec3_eq     indec m [x, y, z] as an explicit Boolean formula (rfl: splits of a 3-list)
    and_false'    b && false = false
    single_false  0 < x < m, x + x ≠ m ⇒ bal m [x] = false
    indec_triple  no entry equals m/2 ⇒ indec m [x, y, z] = true
-/
import hodge.PairReduce
import hodge.Triple

namespace IndecTriple
open Indecomp PairReduce

theorem indec3_eq (m x y z : Nat) : indec m [x, y, z] =
    (true && (!(bal m [y, z] && bal m [x]) && (!(bal m [x, z] && bal m [y]) && (!(bal m [z] && bal m [x, y])
      && (!(bal m [x, y] && bal m [z]) && (!(bal m [y] && bal m [x, z]) && (!(bal m [x] && bal m [y, z])
      && (true && true)))))))) := rfl

theorem and_false' (b : Bool) : (b && false) = false := by cases b <;> rfl

theorem single_false (n x : Nat) (hx0 : 0 < x) (hx : x < n + 2) (hne : x + x ≠ n + 2) :
    bal (n + 2) [x] = false := by
  cases e : bal (n + 2) [x] with
  | false => rfl
  | true => exact absurd ((single_iff n x hx0 hx).1 e) hne

theorem indec_triple (n x y z : Nat) (hx0 : 0 < x) (hx : x < n + 2) (hy0 : 0 < y) (hy : y < n + 2)
    (hz0 : 0 < z) (hz : z < n + 2) (nx : x + x ≠ n + 2) (ny : y + y ≠ n + 2) (nz : z + z ≠ n + 2) :
    indec (n + 2) [x, y, z] = true := by
  rw [indec3_eq, single_false n x hx0 hx nx, single_false n y hy0 hy ny, single_false n z hz0 hz nz,
    and_false', and_false', and_false']
  rfl

end IndecTriple

#print axioms IndecTriple.indec3_eq
#print axioms IndecTriple.and_false'
#print axioms IndecTriple.single_false
#print axioms IndecTriple.indec_triple

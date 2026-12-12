/-
  hodge/Indec4.lean — T41 cycle 754 (goal G467): a four-element character with no entry m/2 and no two entries
  summing to m is indecomposable, every m ≥ 2. In particular the ThirdFam characters [a, a+k, a+2k, 3k−3a] for odd
  m = 3k (e.g. [1, 4, 6, 7] at m = 9, as in IndecSmall) are indecomposable when no two entries sum to m.

  Lean 4 core plus hodge/IndecTriple (and_false', single_false), hodge/PairIff (pair_iff), hodge/Indecomp.
    indec4_eq     indec m [w, x, y, z] as an explicit Boolean formula (rfl)
    indec4_of     singletons and pairs unbalanced ⇒ indecomposable
    pair_false    0 < u, v < m, u + v ≠ m ⇒ bal m [u, v] = false
    indec4        the arithmetic form
-/
import hodge.IndecTriple

namespace Indec4
open Indecomp IndecTriple PairIff

theorem indec4_eq (m w x y z : Nat) : indec m [w, x, y, z] = (true && (!(bal m [x, y, z] && bal m [w]) && (!(bal m [w, y, z] && bal m [x]) && (!(bal m [y, z] && bal m [w, x]) && (!(bal m [w, x, z] && bal m [y]) && (!(bal m [x, z] && bal m [w, y]) && (!(bal m [w, z] && bal m [x, y]) && (!(bal m [z] && bal m [w, x, y]) && (!(bal m [w, x, y] && bal m [z]) && (!(bal m [x, y] && bal m [w, z]) && (!(bal m [w, y] && bal m [x, z]) && (!(bal m [y] && bal m [w, x, z]) && (!(bal m [w, x] && bal m [y, z]) && (!(bal m [x] && bal m [w, y, z]) && (!(bal m [w] && bal m [x, y, z]) && (true && true)))))))))))))))) := rfl

theorem indec4_of (m w x y z : Nat)
    (sw : bal m [w] = false) (sx : bal m [x] = false) (sy : bal m [y] = false) (sz : bal m [z] = false)
    (pwx : bal m [w, x] = false) (pwy : bal m [w, y] = false) (pwz : bal m [w, z] = false)
    (pxy : bal m [x, y] = false) (pxz : bal m [x, z] = false) (pyz : bal m [y, z] = false) :
    indec m [w, x, y, z] = true := by
  rw [indec4_eq, sw, sx, sy, sz, pwx, pwy, pwz, pxy, pxz, pyz, and_false', and_false', and_false', and_false', and_false' (bal m [w, x, y])]
  rfl

theorem pair_false (n u v : Nat) (hu0 : 0 < u) (hv0 : 0 < v) (hu : u < n + 2) (hv : v < n + 2)
    (hne : u + v ≠ n + 2) : bal (n + 2) [u, v] = false := by
  cases e : bal (n + 2) [u, v] with
  | false => rfl
  | true => exact absurd ((pair_iff n u v hu0 hv0 hu hv).1 e) hne

theorem indec4 (n w x y z : Nat) (hw0 : 0 < w) (hx0 : 0 < x) (hy0 : 0 < y) (hz0 : 0 < z)
    (hw : w < n + 2) (hx : x < n + 2) (hy : y < n + 2) (hz : z < n + 2)
    (nw : w + w ≠ n + 2) (nx : x + x ≠ n + 2) (ny : y + y ≠ n + 2) (nz : z + z ≠ n + 2)
    (qwx : w + x ≠ n + 2) (qwy : w + y ≠ n + 2) (qwz : w + z ≠ n + 2)
    (qxy : x + y ≠ n + 2) (qxz : x + z ≠ n + 2) (qyz : y + z ≠ n + 2) :
    indec (n + 2) [w, x, y, z] = true :=
  indec4_of _ w x y z (single_false n w hw0 hw nw) (single_false n x hx0 hx nx) (single_false n y hy0 hy ny)
    (single_false n z hz0 hz nz) (pair_false n w x hw0 hx0 hw hx qwx) (pair_false n w y hw0 hy0 hw hy qwy)
    (pair_false n w z hw0 hz0 hw hz qwz) (pair_false n x y hx0 hy0 hx hy qxy) (pair_false n x z hx0 hz0 hx hz qxz)
    (pair_false n y z hy0 hz0 hy hz qyz)

end Indec4

#print axioms Indec4.indec4_eq
#print axioms Indec4.indec4_of
#print axioms Indec4.pair_false
#print axioms Indec4.indec4

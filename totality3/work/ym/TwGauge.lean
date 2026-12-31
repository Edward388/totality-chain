/-
  ym/TwGauge — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 20): the form of a slice for a flat background with
  commuting phases does not change under gauge changes of first order at the two times.
    ga       a_μ + D_μ g, D_μ g the difference of g in the direction μ
    ts_g     **the time part does not change for a + D g, a' + D h, k + g − h**
    cs_g     **the curl does not change for a + D g**
    fix_z    a field can be given the third component 0 on the sites of a line in the third direction: g the sum of −a_3 along the line
  So the form may be computed in any gauge, the tree gauge of the slice or the transverse one of ym/TwSlice, if k is changed with it.  The determinants of
  these changes of coordinates and the condition that g has the phases of the box are not treated here (on a closed line the last link stays).
  Over every commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwSlice

namespace TwGauge

open YMChain
open TwMode (Cx cm ca cn cq cxe)
open TwCurl (mo cd cs)
open TwSlice (ts)

variable {R : Type} (K : DetChain.CRing R)

/-- x + (u − v) -/
def ga (x u v : Cx R) : Cx R := ca K x (ca K u (cm K (mo K) v))

/-- the time part of one link: u = g at the end, v = g at the start, u', v' the same for h -/
theorem cd_t (a b k' k u v u' v' : Cx R) : cd K (ga K a u v) (ga K b u' v') (ga K k' u u') (ga K k v v') = cd K a b k' k := by
  cases a
  cases b
  cases k'
  cases k
  cases u
  cases v
  cases u'
  cases v'
  apply cxe
  · dsimp only [cd, ga, ca, cm, mo]
    lib_ring
  · dsimp only [cd, ga, ca, cm, mo]
    lib_ring

/-- one plaquette: g at its four corners, s opposite to o -/
theorem cd_c (a' a b' b s p q o : Cx R) : cd K (ga K a' s p) (ga K a q o) (ga K b' s q) (ga K b p o) = cd K a' a b' b := by
  cases a'
  cases a
  cases b'
  cases b
  cases s
  cases p
  cases q
  cases o
  apply cxe
  · dsimp only [cd, ga, ca, cm, mo]
    lib_ring
  · dsimp only [cd, ga, ca, cm, mo]
    lib_ring

section
variable (a1 a2 a3 b1 b2 b3 k g h : Nat → Nat → Nat → Cx R)

/-- the changed fields -/
def g1 (a g : Nat → Nat → Nat → Cx R) (x y z : Nat) : Cx R := ga K (a x y z) (g (x + 1) y z) (g x y z)
def g2 (a g : Nat → Nat → Nat → Cx R) (x y z : Nat) : Cx R := ga K (a x y z) (g x (y + 1) z) (g x y z)
def g3 (a g : Nat → Nat → Nat → Cx R) (x y z : Nat) : Cx R := ga K (a x y z) (g x y (z + 1)) (g x y z)
def gk (k g h : Nat → Nat → Nat → Cx R) (x y z : Nat) : Cx R := ga K (k x y z) (g x y z) (h x y z)

/-- **the time part** -/
theorem ts_g (x y z : Nat) : ts K (g1 K a1 g) (g2 K a2 g) (g3 K a3 g) (g1 K b1 h) (g2 K b2 h) (g3 K b3 h) (gk K k g h) x y z = ts K a1 a2 a3 b1 b2 b3 k x y z := by
  unfold TwSlice.ts g1 g2 g3 gk
  rw [cd_t, cd_t, cd_t]

/-- **the curl** -/
theorem cs_g (x y z : Nat) : cs K (g1 K a1 g) (g2 K a2 g) (g3 K a3 g) x y z = cs K a1 a2 a3 x y z := by
  unfold TwCurl.cs g1 g2 g3
  rw [cd_c, cd_c, cd_c]
end

/-- minus the sum of a along the line -/
def ln (a : Nat → Cx R) : Nat → Cx R
  | 0 => ⟨K.zero, K.zero⟩
  | z + 1 => ca K (ln a z) (cm K (mo K) (a z))

/-- **a line on which the field is 0** -/
theorem fix_z (a : Nat → Nat → Nat → Cx R) (x y z : Nat) : g3 K a (fun x y z => ln K (fun z => a x y z) z) x y z = ⟨K.zero, K.zero⟩ := by
  show ga K (a x y z) (ca K (ln K (fun z => a x y z) z) (cm K (mo K) (a x y z))) (ln K (fun z => a x y z) z) = _
  generalize ln K (fun z => a x y z) z = l
  generalize a x y z = b
  cases l
  cases b
  apply cxe
  · dsimp only [ga, ca, cm, mo]
    lib_ring
  · dsimp only [ga, ca, cm, mo]
    lib_ring

end TwGauge
#print axioms TwGauge.cd_t
#print axioms TwGauge.cd_c
#print axioms TwGauge.ts_g
#print axioms TwGauge.cs_g
#print axioms TwGauge.fix_z

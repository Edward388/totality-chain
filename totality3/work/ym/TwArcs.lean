/-
  ym/TwArcs — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 84): the triangular map for a chain closed in time.
  A closed chain is folded into two arcs from the site 0 to the opposite site n + 1: the two sites at the same distance from 0 form the pair f_t; the sites
  0 and n + 1 are single, f_0 = (x, 0), f_{n+1} = (y, 0).  So it is an open chain of pairs, and ym/TwPair applies.
    lnk      the link <c x, r y> is y_1 (l_11 x_1 + l_12 x_2) + y_2 (l_21 x_1 + l_22 x_2), l = r c
    dgl      l diagonal: the two arcs run beside each other, b x_1 y_1 + b' x_2 y_2
    opn      at the site 0: x (b y_1 + b' y_2); cls  at the site n + 1: y (b x_1 + b' x_2)
    st0      the map keeps f_0 = (x, 0) when s_0 has no entry below the diagonal
    stn      the map keeps f_{n+1} = (y, 0) when the lower rows of c_n and c'_n are 0 and s_{n+1} has no entry below the diagonal
    arcs     **a closed chain is carried into a closed chain, with the same value of the form**
  So the map of ym/TwMove exists for one polarisation of one mode on a closed chain as soon as the pivots exist.  Both polarisations on a closed chain need
  blocks of size 4 and are not treated; the pivots and their sizes for the background of the box are not treated either.
  Over every commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwPair

namespace TwArcs

open YMChain QBinom UVRec GaussLoss
open TwPair

variable {R : Type} (K : DetChain.CRing R)

/-- r c -/
def pr (r : Sy R) (m : Bl R) : Bl R where
  p := K.add (K.mul r.a m.p) (K.mul r.b m.u)
  q := K.add (K.mul r.a m.q) (K.mul r.b m.v)
  u := K.add (K.mul r.b m.p) (K.mul r.c m.u)
  v := K.add (K.mul r.b m.q) (K.mul r.c m.v)

theorem lnk (r : Sy R) (m : Bl R) (x y : R × R) : bi K r (ap K m x) y =
    K.add (K.mul y.1 (K.add (K.mul (pr K r m).p x.1) (K.mul (pr K r m).q x.2))) (K.mul y.2 (K.add (K.mul (pr K r m).u x.1) (K.mul (pr K r m).v x.2))) := by
  unfold bi ap pr
  dsimp only
  lib_ring

/-- **two arcs beside each other** -/
theorem dgl (r : Sy R) (m : Bl R) (x y : R × R) (b b' : R) (h1 : (pr K r m).p = b) (h2 : (pr K r m).q = K.zero) (h3 : (pr K r m).u = K.zero) (h4 : (pr K r m).v = b') :
    bi K r (ap K m x) y = K.add (K.mul b (K.mul x.1 y.1)) (K.mul b' (K.mul x.2 y.2)) := by
  rw [lnk, h1, h2, h3, h4]
  lib_ring

/-- **the site 0** -/
theorem opn (r : Sy R) (m : Bl R) (x y : R × R) (b b' : R) (h1 : (pr K r m).p = b) (h3 : (pr K r m).u = b') (hx : x.2 = K.zero) :
    bi K r (ap K m x) y = K.mul x.1 (K.add (K.mul b y.1) (K.mul b' y.2)) := by
  rw [lnk, h1, h3, hx]
  lib_ring

/-- **the opposite site** -/
theorem cls (r : Sy R) (m : Bl R) (x y : R × R) (b b' : R) (h1 : (pr K r m).p = b) (h2 : (pr K r m).q = b') (hy : y.2 = K.zero) :
    bi K r (ap K m x) y = K.mul y.1 (K.add (K.mul b x.1) (K.mul b' x.2)) := by
  rw [lnk, h1, h2, hy]
  lib_ring

theorem low (m : Bl R) (x : R × R) (hm : m.u = K.zero) (hx : x.2 = K.zero) : (ap K m x).2 = K.zero := by
  show K.add (K.mul m.u x.1) (K.mul m.v x.2) = K.zero
  rw [hm, hx]
  lib_ring

theorem row (m : Bl R) (x : R × R) (hu : m.u = K.zero) (hv : m.v = K.zero) : (ap K m x).2 = K.zero := by
  show K.add (K.mul m.u x.1) (K.mul m.v x.2) = K.zero
  rw [hu, hv]
  lib_ring

theorem st0 (c c' s : Nat → Bl R) (f : Nat → R × R) (hs : (s 0).u = K.zero) (h0 : (f 0).2 = K.zero) : (mp K c c' s f 0).2 = K.zero := low K _ _ hs h0

theorem stn (c c' s : Nat → Bl R) (f : Nat → R × R) (n : Nat) (hu : (c n).u = K.zero) (hv : (c n).v = K.zero) (hu' : (c' n).u = K.zero) (hv' : (c' n).v = K.zero)
    (hs : (s (n + 1)).u = K.zero) (hn : (f (n + 1)).2 = K.zero) : (mp K c c' s f (n + 1)).2 = K.zero := by
  have g : (gd K c f n).2 = K.zero := by
    show K.add (f (n + 1)).2 (K.neg (ap K (c n) (f n)).2) = K.zero
    rw [hn, row K _ _ hu hv]
    lib_ring
  show K.add (ap K (c' n) (mp K c c' s f n)).2 (ap K (s (n + 1)) (gd K c f n)).2 = K.zero
  rw [row K _ _ hu' hv', low K _ _ hs g]
  lib_ring

/-- **closed chains are carried into closed chains** -/
theorem arcs (P r P' r' : Nat → Sy R) (c c' s : Nat → Bl R) (f : Nat → R × R) (n : Nat) (hP : ∀ t, P t = sa K (r t) (tq K (c t) (r (t + 1))))
    (hP' : ∀ t, P' t = sa K (r' t) (tq K (c' t) (r' (t + 1)))) (hs : ∀ t, tq K (s t) (r' t) = r t) (hu : (c n).u = K.zero) (hv : (c n).v = K.zero)
    (hu' : (c' n).u = K.zero) (hv' : (c' n).v = K.zero) (s0 : (s 0).u = K.zero) (sn : (s (n + 1)).u = K.zero) (h0 : (f 0).2 = K.zero) (hn : (f (n + 1)).2 = K.zero) :
    ((mp K c c' s f 0).2 = K.zero ∧ (mp K c c' s f (n + 1)).2 = K.zero) ∧ qf K P' r' c' (mp K c c' s f) (n + 1) = qf K P r c f (n + 1) :=
  ⟨⟨st0 K c c' s f s0 h0, stn K c c' s f n hu hv hu' hv' sn hn⟩, car K P r P' r' c c' s f hP hP' hs (n + 1)⟩

end TwArcs
#print axioms TwArcs.lnk
#print axioms TwArcs.dgl
#print axioms TwArcs.opn
#print axioms TwArcs.cls
#print axioms TwArcs.low
#print axioms TwArcs.row
#print axioms TwArcs.st0
#print axioms TwArcs.stn
#print axioms TwArcs.arcs

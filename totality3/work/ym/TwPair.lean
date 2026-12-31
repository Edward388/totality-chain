/-
  ym/TwPair — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 83): the triangular map for two coupled polarisations.
  The field at t has two components; the pivots r_t are symmetric 2×2 blocks, the coefficients c_t and the scales s_t arbitrary 2×2 blocks.
  The form of the first n + 1 sites is Σ_{t<n} (<f_t, P_t f_t> − 2 <c_t f_t, r_{t+1} f_{t+1}>) + <f_n, r_n f_n> with P_t = r_t + c_tᵀ r_{t+1} c_t; so the link
  is the block r_{t+1} c_t, which need not be symmetric nor commute with the others: a background which turns is allowed.
    nn       a block r = lᵀ l gives a form without negative values
    tq       <v, (cᵀ r c) v> = <c v, r (c v)>
    sqs      **the form is <f_0, r_0 f_0> + Σ_{t<n} <g_t, r_{t+1} g_t>, g_t = f_{t+1} − c_t f_t**
    car      **the map f'_0 = s_0 f_0, f'_{t+1} = c'_t f'_t + s_{t+1} g_t with s_tᵀ r'_t s_t = r_t carries the form for one background into the other**
    inv      with s'_t s_t = 1 the map with the roles exchanged is the inverse
    den      det(s_t)² det(r'_t) = det(r_t), and the products: the square of the density is the ratio of the determinants
  This is ym/TwTria for both polarisations of one mode.  Existence of the pivots and sizes of the blocks for the background of the box are not treated here.
  Over every commutative ring (nn: ordered).  Lean 4 core only, no axioms.
-/
import ym.TwRel

namespace TwPair

open YMChain QBinom UVRec GaussLoss
open TwLog (Hr)
open TwTwo (Pi)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- a symmetric block -/
structure Sy (R : Type) where
  a : R
  b : R
  c : R
/-- a block -/
structure Bl (R : Type) where
  p : R
  q : R
  u : R
  v : R

/-- the block on a vector -/
def ap (m : Bl R) (x : R × R) : R × R := (K.add (K.mul m.p x.1) (K.mul m.q x.2), K.add (K.mul m.u x.1) (K.mul m.v x.2))
def ad (x y : R × R) : R × R := (K.add x.1 y.1, K.add x.2 y.2)
def sb (x y : R × R) : R × R := (K.add x.1 (K.neg y.1), K.add x.2 (K.neg y.2))
/-- <x, r y> -/
def bi (r : Sy R) (x y : R × R) : R := K.add (K.mul x.1 (K.add (K.mul r.a y.1) (K.mul r.b y.2))) (K.mul x.2 (K.add (K.mul r.b y.1) (K.mul r.c y.2)))
/-- cᵀ r c -/
def tq (m : Bl R) (r : Sy R) : Sy R where
  a := K.add (K.mul m.p (K.add (K.mul r.a m.p) (K.mul r.b m.u))) (K.mul m.u (K.add (K.mul r.b m.p) (K.mul r.c m.u)))
  b := K.add (K.mul m.p (K.add (K.mul r.a m.q) (K.mul r.b m.v))) (K.mul m.u (K.add (K.mul r.b m.q) (K.mul r.c m.v)))
  c := K.add (K.mul m.q (K.add (K.mul r.a m.q) (K.mul r.b m.v))) (K.mul m.v (K.add (K.mul r.b m.q) (K.mul r.c m.v)))
def sa (r s : Sy R) : Sy R := ⟨K.add r.a s.a, K.add r.b s.b, K.add r.c s.c⟩
def dts (r : Sy R) : R := K.add (K.mul r.a r.c) (K.neg (K.mul r.b r.b))
def dtb (m : Bl R) : R := K.add (K.mul m.p m.v) (K.neg (K.mul m.q m.u))

theorem tqa (m : Bl R) (r : Sy R) (x : R × R) : bi K (tq K m r) x x = bi K r (ap K m x) (ap K m x) := by
  unfold bi tq ap
  dsimp only
  lib_ring

theorem nn (l : Bl R) (x : R × R) :
    O.le K.zero (bi K (tq K l ⟨K.one, K.zero, K.one⟩) x x) := by
  refine O.le_trans _ _ _ (nn_add K O _ _ (TwistGap.sq0 K O (ap K l x).1) (TwistGap.sq0 K O (ap K l x).2)) (R2aAbs.leq K O _ _ ?_)
  rw [tqa]
  unfold bi
  dsimp only
  generalize (ap K l x).1 = y
  generalize (ap K l x).2 = z
  lib_ring

/-- the form -/
def qf (P r : Nat → Sy R) (c : Nat → Bl R) (f : Nat → R × R) (n : Nat) : R :=
  K.add (Hr K (fun t => K.add (bi K (P t) (f t) (f t)) (K.neg (K.mul (tw K) (bi K (r (t + 1)) (ap K (c t) (f t)) (f (t + 1)))))) n) (bi K (r n) (f n) (f n))
/-- f_{t+1} − c_t f_t -/
def gd (c : Nat → Bl R) (f : Nat → R × R) (t : Nat) : R × R := sb K (f (t + 1)) (ap K (c t) (f t))

theorem one (r r1 : Sy R) (m : Bl R) (x y : R × R) :
    K.add (K.add (bi K (sa K r (tq K m r1)) x x) (K.neg (K.mul (tw K) (bi K r1 (ap K m x) y)))) (bi K r1 y y) =
      K.add (bi K r x x) (bi K r1 (sb K y (ap K m x)) (sb K y (ap K m x))) := by
  have s : bi K (sa K r (tq K m r1)) x x = K.add (bi K r x x) (bi K r1 (ap K m x) (ap K m x)) := by
    rw [← tqa]
    generalize tq K m r1 = w
    unfold bi sa
    dsimp only
    lib_ring
  rw [s]
  generalize ap K m x = z
  generalize bi K r x x = e
  unfold bi sb tw
  dsimp only
  lib_ring

/-- **the sum of squares** -/
theorem sqs (P r : Nat → Sy R) (c : Nat → Bl R) (f : Nat → R × R) (hP : ∀ t, P t = sa K (r t) (tq K (c t) (r (t + 1)))) : ∀ n,
    qf K P r c f n = K.add (bi K (r 0) (f 0) (f 0)) (Hr K (fun t => bi K (r (t + 1)) (gd K c f t) (gd K c f t)) n)
  | 0 => by
    show K.add K.zero (bi K (r 0) (f 0) (f 0)) = K.add (bi K (r 0) (f 0) (f 0)) K.zero
    generalize bi K (r 0) (f 0) (f 0) = x
    lib_ring
  | n + 1 => by
    have h := sqs P r c f hP n
    have o := one K (r n) (r (n + 1)) (c n) (f n) (f (n + 1))
    rw [← hP n] at o
    unfold qf at h
    show K.add (K.add (Hr K (fun t => K.add (bi K (P t) (f t) (f t)) (K.neg (K.mul (tw K) (bi K (r (t + 1)) (ap K (c t) (f t)) (f (t + 1)))))) n)
        (K.add (bi K (P n) (f n) (f n)) (K.neg (K.mul (tw K) (bi K (r (n + 1)) (ap K (c n) (f n)) (f (n + 1))))))) (bi K (r (n + 1)) (f (n + 1)) (f (n + 1))) =
      K.add (bi K (r 0) (f 0) (f 0)) (K.add (Hr K (fun t => bi K (r (t + 1)) (gd K c f t) (gd K c f t)) n) (bi K (r (n + 1)) (gd K c f n) (gd K c f n)))
    refine (K.add_assoc _ _ _).trans ?_
    rw [o]
    show _ = K.add _ (K.add _ (bi K (r (n + 1)) (sb K (f (n + 1)) (ap K (c n) (f n))) (sb K (f (n + 1)) (ap K (c n) (f n)))))
    refine Eq.trans ?_ (K.add_assoc _ _ _)
    rw [← h]
    exact (K.add_assoc _ _ _).symm

/-- **the map** -/
def mp (c c' s : Nat → Bl R) (f : Nat → R × R) : Nat → R × R
  | 0 => ap K (s 0) (f 0)
  | t + 1 => ad K (ap K (c' t) (mp c c' s f t)) (ap K (s (t + 1)) (gd K c f t))

theorem pex (x y : R × R) (h1 : x.1 = y.1) (h2 : x.2 = y.2) : x = y := by
  cases x with
  | mk a b =>
    cases y with
    | mk c d =>
      cases h1
      cases h2
      rfl

theorem gmp (c c' s : Nat → Bl R) (f : Nat → R × R) (t : Nat) : gd K c' (mp K c c' s f) t = ap K (s (t + 1)) (gd K c f t) := by
  show sb K (ad K (ap K (c' t) (mp K c c' s f t)) (ap K (s (t + 1)) (gd K c f t))) (ap K (c' t) (mp K c c' s f t)) = _
  generalize ap K (c' t) (mp K c c' s f t) = x
  generalize ap K (s (t + 1)) (gd K c f t) = y
  refine pex _ _ ?_ ?_
  · show K.add (K.add x.1 y.1) (K.neg x.1) = y.1
    lib_ring
  · show K.add (K.add x.2 y.2) (K.neg x.2) = y.2
    lib_ring

/-- **the form is carried** -/
theorem car (P r P' r' : Nat → Sy R) (c c' s : Nat → Bl R) (f : Nat → R × R) (hP : ∀ t, P t = sa K (r t) (tq K (c t) (r (t + 1))))
    (hP' : ∀ t, P' t = sa K (r' t) (tq K (c' t) (r' (t + 1)))) (hs : ∀ t, tq K (s t) (r' t) = r t) (n : Nat) : qf K P' r' c' (mp K c c' s f) n = qf K P r c f n := by
  rw [sqs K P r c f hP, sqs K P' r' c' _ hP']
  have a : bi K (r' 0) (mp K c c' s f 0) (mp K c c' s f 0) = bi K (r 0) (f 0) (f 0) := by
    rw [← hs 0]
    exact (tqa K _ _ _).symm
  rw [a]
  refine congrArg (K.add _) (TwTria.hcg K _ _ (fun t => ?_) n)
  rw [gmp, ← hs (t + 1)]
  exact (tqa K _ _ _).symm

/-- s' s = 1 -/
def isi (m n : Bl R) : Prop :=
  (K.add (K.mul m.p n.p) (K.mul m.q n.u) = K.one ∧ K.add (K.mul m.p n.q) (K.mul m.q n.v) = K.zero) ∧
    (K.add (K.mul m.u n.p) (K.mul m.v n.u) = K.zero ∧ K.add (K.mul m.u n.q) (K.mul m.v n.v) = K.one)

theorem isa (m n : Bl R) (h : isi K m n) (x : R × R) : ap K m (ap K n x) = x := by
  refine pex _ _ ?_ ?_
  · show K.add (K.mul m.p (K.add (K.mul n.p x.1) (K.mul n.q x.2))) (K.mul m.q (K.add (K.mul n.u x.1) (K.mul n.v x.2))) = x.1
    have e : K.add (K.mul m.p (K.add (K.mul n.p x.1) (K.mul n.q x.2))) (K.mul m.q (K.add (K.mul n.u x.1) (K.mul n.v x.2))) =
        K.add (K.mul (K.add (K.mul m.p n.p) (K.mul m.q n.u)) x.1) (K.mul (K.add (K.mul m.p n.q) (K.mul m.q n.v)) x.2) := by lib_ring
    rw [e, h.1.1, h.1.2]
    lib_ring
  · show K.add (K.mul m.u (K.add (K.mul n.p x.1) (K.mul n.q x.2))) (K.mul m.v (K.add (K.mul n.u x.1) (K.mul n.v x.2))) = x.2
    have e : K.add (K.mul m.u (K.add (K.mul n.p x.1) (K.mul n.q x.2))) (K.mul m.v (K.add (K.mul n.u x.1) (K.mul n.v x.2))) =
        K.add (K.mul (K.add (K.mul m.u n.p) (K.mul m.v n.u)) x.1) (K.mul (K.add (K.mul m.u n.q) (K.mul m.v n.v)) x.2) := by lib_ring
    rw [e, h.2.1, h.2.2]
    lib_ring

/-- **the inverse** -/
theorem inv (c c' s s' : Nat → Bl R) (f : Nat → R × R) (h : ∀ t, isi K (s' t) (s t)) : ∀ t, mp K c' c s' (mp K c c' s f) t = f t
  | 0 => isa K _ _ (h 0) _
  | t + 1 => by
    show ad K (ap K (c t) (mp K c' c s' (mp K c c' s f) t)) (ap K (s' (t + 1)) (gd K c' (mp K c c' s f) t)) = f (t + 1)
    rw [inv c c' s s' f h t, gmp, isa K _ _ (h (t + 1))]
    unfold gd
    generalize ap K (c t) (f t) = x
    refine pex _ _ ?_ ?_
    · show K.add x.1 (K.add (f (t + 1)).1 (K.neg x.1)) = (f (t + 1)).1
      lib_ring
    · show K.add x.2 (K.add (f (t + 1)).2 (K.neg x.2)) = (f (t + 1)).2
      lib_ring

theorem dq (m : Bl R) (r : Sy R) : dts K (tq K m r) = K.mul (K.mul (dtb K m) (dtb K m)) (dts K r) := by
  unfold dts tq dtb
  dsimp only
  lib_ring

/-- **the density** -/
theorem den (r r' : Nat → Sy R) (s : Nat → Bl R) (hs : ∀ t, tq K (s t) (r' t) = r t) (n : Nat) :
    K.mul (K.mul (Pi K (fun t => dtb K (s t)) n) (Pi K (fun t => dtb K (s t)) n)) (Pi K (fun t => dts K (r' t)) n) = Pi K (fun t => dts K (r t)) n :=
  TwTria.den K (fun t => dts K (r t)) (fun t => dts K (r' t)) (fun t => dtb K (s t)) (fun t => by rw [← hs t, dq]) n

end TwPair
#print axioms TwPair.tqa
#print axioms TwPair.nn
#print axioms TwPair.one
#print axioms TwPair.sqs
#print axioms TwPair.pex
#print axioms TwPair.gmp
#print axioms TwPair.car
#print axioms TwPair.isa
#print axioms TwPair.inv
#print axioms TwPair.dq
#print axioms TwPair.den

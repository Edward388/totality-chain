/-
  ym/TwTria — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 80): the triangular map which carries the quadratic
  form of a chain for one background into that for another.
  The form of the first n + 1 sites is Σ_{t<n} (p_t f_t² − 2 b_t f_t f_{t+1}) + r_n f_n², with pivots taken from the far end: r_{t+1} c_t = b_t,
  p_t = r_t + b_t c_t.
    sqs      **the form is r_0 f_0² + Σ_{t<n} r_{t+1} (f_{t+1} − c_t f_t)²**
    mp       the map: f'_0 = s_0 f_0, f'_{t+1} = c'_t f'_t + s_{t+1} (f_{t+1} − c_t f_t); the value at t depends on f_0, ..., f_t only
    car      **if s_t² r'_t = r_t, the form with p', b' at f' is the form with p, b at f**, exactly, for every n
    inv      the map with the roles exchanged and s'_t s_t = 1 is the inverse
    den      Π s_t² Π r'_t = Π r_t: the square of the density Π s_t is the ratio of the determinants
    dev      f'_{t+1} − f_{t+1} = c'_t (f'_t − f_t) + (c'_t − c_t) f_t + (s_{t+1} − 1)(f_{t+1} − c_t f_t): a recursion with the factor c' < 1, so the map
             is near 1 when the pivots of the two backgrounds are near each other, uniformly in the length
  This is the map T of ym/TwMove for one polarisation of one mode.  Sizes of dev for the background of the box, and the terms of higher order after the
  map, are not treated here.  Over every commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwMove

namespace TwTria

open YMChain QBinom UVRec GaussLoss
open TwLog (Hr)
open TwTwo (Pi)

variable {R : Type} (K : DetChain.CRing R)

/-- the form -/
def qf (p b r f : Nat → R) (n : Nat) : R :=
  K.add (Hr K (fun t => K.add (K.mul (p t) (K.mul (f t) (f t))) (K.neg (K.mul (K.mul (tw K) (b t)) (K.mul (f t) (f (t + 1)))))) n) (K.mul (r n) (K.mul (f n) (f n)))
/-- f_{t+1} − c_t f_t -/
def gd (c f : Nat → R) (t : Nat) : R := K.add (f (t + 1)) (K.neg (K.mul (c t) (f t)))

/-- **the sum of squares** -/
theorem sqs (p b r c f : Nat → R) (hc : ∀ t, K.mul (r (t + 1)) (c t) = b t) (hp : ∀ t, p t = K.add (r t) (K.mul (b t) (c t))) : ∀ n,
    qf K p b r f n = K.add (K.mul (r 0) (K.mul (f 0) (f 0))) (Hr K (fun t => K.mul (r (t + 1)) (K.mul (gd K c f t) (gd K c f t))) n)
  | 0 => by
    show K.add K.zero (K.mul (r 0) (K.mul (f 0) (f 0))) = K.add (K.mul (r 0) (K.mul (f 0) (f 0))) K.zero
    lib_ring
  | n + 1 => by
    have h := sqs p b r c f hc hp n
    unfold qf at h
    show K.add (K.add (Hr K (fun t => K.add (K.mul (p t) (K.mul (f t) (f t))) (K.neg (K.mul (K.mul (tw K) (b t)) (K.mul (f t) (f (t + 1)))))) n)
        (K.add (K.mul (p n) (K.mul (f n) (f n))) (K.neg (K.mul (K.mul (tw K) (b n)) (K.mul (f n) (f (n + 1))))))) (K.mul (r (n + 1)) (K.mul (f (n + 1)) (f (n + 1)))) =
      K.add (K.mul (r 0) (K.mul (f 0) (f 0))) (K.add (Hr K (fun t => K.mul (r (t + 1)) (K.mul (gd K c f t) (gd K c f t))) n) (K.mul (r (n + 1)) (K.mul (gd K c f n) (gd K c f n))))
    have e : ∀ a z w : R, K.add (K.mul z w) (K.add a (K.mul (r (n + 1)) (K.mul (gd K c f n) (gd K c f n)))) = K.add (K.add (K.mul z w) a) (K.mul (r (n + 1)) (K.mul (gd K c f n) (gd K c f n))) := fun a z w => by lib_ring
    rw [e, ← h, hp n, ← hc n]
    unfold gd tw
    generalize Hr K (fun t => K.add (K.mul (p t) (K.mul (f t) (f t))) (K.neg (K.mul (K.mul (K.add K.one K.one) (b t)) (K.mul (f t) (f (t + 1)))))) n = x
    lib_ring

/-- **the map** -/
def mp (c c' s f : Nat → R) : Nat → R
  | 0 => K.mul (s 0) (f 0)
  | t + 1 => K.add (K.mul (c' t) (mp c c' s f t)) (K.mul (s (t + 1)) (gd K c f t))

theorem gmp (c c' s f : Nat → R) (t : Nat) : gd K c' (mp K c c' s f) t = K.mul (s (t + 1)) (gd K c f t) := by
  show K.add (K.add (K.mul (c' t) (mp K c c' s f t)) (K.mul (s (t + 1)) (gd K c f t))) (K.neg (K.mul (c' t) (mp K c c' s f t))) = _
  lib_ring

theorem hcg (f g : Nat → R) (h : ∀ t, f t = g t) : ∀ n, Hr K f n = Hr K g n
  | 0 => rfl
  | n + 1 => by
    show K.add (Hr K f n) (f n) = K.add (Hr K g n) (g n)
    rw [hcg f g h n, h n]

/-- **the form is carried** -/
theorem car (p b r c p' b' r' c' s f : Nat → R) (hc : ∀ t, K.mul (r (t + 1)) (c t) = b t) (hp : ∀ t, p t = K.add (r t) (K.mul (b t) (c t)))
    (hc' : ∀ t, K.mul (r' (t + 1)) (c' t) = b' t) (hp' : ∀ t, p' t = K.add (r' t) (K.mul (b' t) (c' t))) (hs : ∀ t, K.mul (K.mul (s t) (s t)) (r' t) = r t) (n : Nat) :
    qf K p' b' r' (mp K c c' s f) n = qf K p b r f n := by
  rw [sqs K p b r c f hc hp, sqs K p' b' r' c' _ hc' hp']
  have a : K.mul (r' 0) (K.mul (mp K c c' s f 0) (mp K c c' s f 0)) = K.mul (r 0) (K.mul (f 0) (f 0)) := by
    rw [← hs 0]
    show K.mul (r' 0) (K.mul (K.mul (s 0) (f 0)) (K.mul (s 0) (f 0))) = _
    lib_ring
  rw [a]
  refine congrArg (K.add _) (hcg K _ _ (fun t => ?_) n)
  rw [gmp, ← hs (t + 1)]
  generalize gd K c f t = g
  lib_ring

/-- **the inverse** -/
theorem inv (c c' s s' f : Nat → R) (h : ∀ t, K.mul (s' t) (s t) = K.one) : ∀ t, mp K c' c s' (mp K c c' s f) t = f t
  | 0 => by
    show K.mul (s' 0) (K.mul (s 0) (f 0)) = f 0
    have e : K.mul (s' 0) (K.mul (s 0) (f 0)) = K.mul (K.mul (s' 0) (s 0)) (f 0) := by lib_ring
    rw [e, h]
    exact K.one_mul _
  | t + 1 => by
    show K.add (K.mul (c t) (mp K c' c s' (mp K c c' s f) t)) (K.mul (s' (t + 1)) (gd K c' (mp K c c' s f) t)) = f (t + 1)
    rw [inv c c' s s' f h t, gmp]
    have e : K.mul (s' (t + 1)) (K.mul (s (t + 1)) (gd K c f t)) = K.mul (K.mul (s' (t + 1)) (s (t + 1))) (gd K c f t) := by
      generalize gd K c f t = g
      lib_ring
    rw [e, h]
    unfold gd
    lib_ring

/-- **the density** -/
theorem den (r r' s : Nat → R) (hs : ∀ t, K.mul (K.mul (s t) (s t)) (r' t) = r t) : ∀ n, K.mul (K.mul (Pi K s n) (Pi K s n)) (Pi K r' n) = Pi K r n
  | 0 => by
    show K.mul (K.mul K.one K.one) K.one = K.one
    lib_ring
  | n + 1 => by
    show K.mul (K.mul (K.mul (s n) (Pi K s n)) (K.mul (s n) (Pi K s n))) (K.mul (r' n) (Pi K r' n)) = K.mul (r n) (Pi K r n)
    rw [← den r r' s hs n, ← hs n]
    generalize Pi K s n = x
    generalize Pi K r' n = y
    lib_ring

/-- **the distance from the identity** -/
theorem dev (c c' s f : Nat → R) (t : Nat) : K.add (mp K c c' s f (t + 1)) (K.neg (f (t + 1))) =
    K.add (K.add (K.mul (c' t) (K.add (mp K c c' s f t) (K.neg (f t)))) (K.mul (K.add (c' t) (K.neg (c t))) (f t))) (K.mul (K.add (s (t + 1)) (K.neg K.one)) (gd K c f t)) := by
  show K.add (K.add (K.mul (c' t) (mp K c c' s f t)) (K.mul (s (t + 1)) (gd K c f t))) (K.neg (f (t + 1))) = _
  unfold gd
  generalize mp K c c' s f t = m
  lib_ring

end TwTria
#print axioms TwTria.sqs
#print axioms TwTria.gmp
#print axioms TwTria.hcg
#print axioms TwTria.car
#print axioms TwTria.inv
#print axioms TwTria.den
#print axioms TwTria.dev

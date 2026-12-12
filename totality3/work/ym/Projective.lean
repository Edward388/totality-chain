/-
  ym/Projective — T45, middle range (Taylor-model route), step 1: the Migdal step is projective.

    scaleL s a          entrywise multiple
    cgc_scale           c_n(s·a, s'·b) = s s' · c_n(a, b)
    lmap_ext            lists built from equal functions are equal
    nprod_scale         normalise(s·a · s'·b) = normalise(a·b)   (s, s' > 0)
    decM_scale          decimation is homogeneous of degree 4: decM(s·a) = s⁴ · decM(a)
  Consequence (next step): the iterated Migdal map is U^k(A)/U^k(A)₀ with U polynomial, so Taylor-model brackets need no
  inverse inside the chain.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.CertWilson

namespace Projective

open YMChain LinkIntegral SU2Char MigdalCone

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

def scaleL (s : R) (a : List R) : List R := a.map (K.mul s)

theorem dot_scale (s : R) (f : Nat → R) : ∀ (m : Nat) (a : List R), dot K m (scaleL K s a) f = K.mul s (dot K m a f)
  | _, [] => by show K.zero = K.mul s K.zero; rw [DetChain.mul_zero]
  | m, c :: a => by
    show K.add (K.mul (K.mul s c) (f m)) (dot K (m + 1) (scaleL K s a) f) = K.mul s (K.add (K.mul c (f m)) (dot K (m + 1) a f))
    rw [dot_scale s f (m + 1) a]; lib_ring

theorem cgc_scale (s s' : R) (a b : List R) (n : Nat) :
    cgc K (scaleL K s a) (scaleL K s' b) n = K.mul (K.mul s s') (cgc K a b n) := by
  show dot K 0 (scaleL K s a) (fun j => dot K 0 (scaleL K s' b) _) = _
  rw [dot_scale]
  rw [dot_ext K _ (fun j => K.mul s' (dot K 0 b (fun k => cN K (Fusion.cg j k n)))) (fun j => dot_scale K s' _ 0 b) 0 a]
  rw [dot_fsmul]
  show _ = K.mul (K.mul s s') (dot K 0 a (fun j => dot K 0 b _))
  lib_ring

theorem lmap_ext (f g : Nat → R) (h : ∀ n, f n = g n) : ∀ m L, lmap f m L = lmap g m L
  | _, 0 => rfl
  | m, L + 1 => by show f m :: lmap f (m + 1) L = g m :: lmap g (m + 1) L; rw [h m, lmap_ext f g h (m + 1) L]

include F in
theorem mul_ne (x y : R) (hx : x ≠ K.zero) (hy : y ≠ K.zero) : K.mul x y ≠ K.zero := by
  intro e
  apply hy
  calc y = K.mul (K.mul (F.inv x) x) y := by rw [K.mul_comm (F.inv x), F.mul_inv x hx, K.one_mul]
    _ = K.mul (F.inv x) (K.mul x y) := by lib_ring
    _ = K.zero := by rw [e, DetChain.mul_zero]

theorem inv_mul (x y : R) (hx : x ≠ K.zero) (hy : y ≠ K.zero) : F.inv (K.mul x y) = K.mul (F.inv x) (F.inv y) := by
  refine (SU2CharExp.inv_uniq K O F _ _ (mul_ne K O F x y hx hy) ?_).symm
  calc K.mul (K.mul x y) (K.mul (F.inv x) (F.inv y)) = K.mul (K.mul x (F.inv x)) (K.mul y (F.inv y)) := by lib_ring
    _ = K.one := by rw [F.mul_inv x hx, F.mul_inv y hy, K.one_mul]

/-- **The normalised product does not see positive scalings.** -/
theorem nprod_scale (s s' : R) (hs : s ≠ K.zero) (hs' : s' ≠ K.zero) (a b : List R)
    (hc : cgc K a b 0 ≠ K.zero) (L : Nat) :
    nprod K O F (scaleL K s a) (scaleL K s' b) L = nprod K O F a b L := by
  apply lmap_ext
  intro n
  rw [cgc_scale, cgc_scale]
  have ss : K.mul s s' ≠ K.zero := mul_ne K O F s s' hs hs'
  have pn : K.mul (K.mul s s') (cgc K a b 0) ≠ K.zero := mul_ne K O F _ _ ss hc
  rw [inv_mul K O F _ _ ss hc]
  have e := F.mul_inv _ ss
  calc K.mul (K.mul (K.mul s s') (cgc K a b n)) (K.mul (F.inv (K.mul s s')) (F.inv (cgc K a b 0)))
      = K.mul (K.mul (K.mul s s') (F.inv (K.mul s s'))) (K.mul (cgc K a b n) (F.inv (cgc K a b 0))) := by lib_ring
    _ = _ := by rw [e, K.one_mul]

theorem pw4_mul (s x : R) : pwR K (K.mul s x) 4 = K.mul (pwR K s 4) (pwR K x 4) := GKS2.pwR_mul K s x 4

/-- **Decimation is homogeneous of degree 4.** -/
theorem decM_scale (s : R) : ∀ (m : Nat) (a : List R), decM K O F m (scaleL K s a) = scaleL K (pwR K s 4) (decM K O F m a)
  | _, [] => rfl
  | m, c :: a => by
    show K.mul (pwR K (K.mul s c) 4) _ :: decM K O F (m + 1) (scaleL K s a)
      = K.mul (pwR K s 4) (K.mul (pwR K c 4) _) :: scaleL K (pwR K s 4) (decM K O F (m + 1) a)
    rw [decM_scale s (m + 1) a, pw4_mul, K.mul_assoc]

end Projective

#print axioms Projective.nprod_scale
#print axioms Projective.decM_scale

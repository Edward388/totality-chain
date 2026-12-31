/-
  ym/TwDuo — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 61): one mode along the whole open chain, both
  polarisations together.
  Bk bundles the numbers of the background along the chain (the rates g, h, u, v, the constant κ of the phases and its barrier y), Pl those of one
  polarisation (diagonal p, links b, lowering l, loss lam of the link, 3 δ = l − lam + κ, barrier x), as in ym/TwLine.line.
    ln       the inequality of ym/TwLine for the bundles
    zf       the exponent of one site in the form of ym/TwFull.full
    duo      **Π² E(2 Φ¹_n + 2 Φ²_n) v_0² ≤ (Π G_i)⁴ v_n² E(2 Φ¹_0 + 2 Φ²_0 + Σ (w_i + 2 so_i)) E(Σ y_i)⁴**
             for 0 ≤ Π ≤ C¹_n C²_n and any numbers w_i which bound the sum of the exponents of the two polarisations at each site
  Π is the product of the block determinants (ym/TwHerm.two) and w_i the bound of ym/TwFull.full.  The chain is open in time.  HYPOTHESES: those of the
  bundles and a function E with the rules of the exponential function.  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwLine

namespace TwDuo

open YMChain QBinom UVRec GaussLoss
open TwPiv (C)
open TwLog (Hr)
open TwGroup (mul2)
open TwPot (Ph)
open TwEnds (Pg zz so)
open TwCost (Pc)
open TwLead (Kc)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- the background along the chain -/
structure Bk (g h u v y : Nat → R) (κ k M s T : R) : Prop where
  h1 : O.le K.zero K.one
  g0 : ∀ n, O.le K.zero (g n)
  hM : ∀ n, O.le (g n) M
  h0 : ∀ n, O.le K.zero (h n)
  u0 : ∀ n, O.le K.zero (u n)
  v0 : ∀ n, O.le K.zero (v n)
  gh : ∀ n, K.mul (h n) (K.add K.one (g n)) = K.one
  hu : ∀ n, K.mul (u n) (g n) = K.one
  hv : ∀ n, K.mul (v n) (K.add K.one (K.neg (K.mul (h n) (h n)))) = K.one
  slow : ∀ n, O.le (K.mul (u (n + 1)) (u (n + 1))) (K.mul (K.add K.one (g n)) (K.mul (u n) (u n)))
  hs : K.mul (fo K) s = K.one
  s0 : O.le K.zero s
  hk : k = K.add M (K.add K.one (tw K))
  T0 : O.le K.zero T
  hT : K.mul (K.add K.one (tw K)) T = K.one
  k0 : O.le K.zero κ
  hy : ∀ n, y (n + 1) = K.add (K.mul (K.mul (h n) (h n)) (y n)) κ
  y0 : O.le K.zero (y 0)

/-- one polarisation along the chain -/
structure Pl (g h y : Nat → R) (κ : R) (p b x l lam δ : Nat → R) : Prop where
  d0 : ∀ n, O.le K.zero (δ n)
  hd : ∀ n, K.mul (K.add K.one (tw K)) (δ n) = K.add (K.add (l n) (K.neg (lam n))) κ
  hx : ∀ n, x (n + 1) = K.add (K.mul (K.mul (h n) (h n)) (x n)) (K.add (K.add (h (n + 1)) (K.neg (h n))) (K.neg (K.mul (K.add K.one (tw K)) (δ n))))
  r1 : ∀ n, O.le K.one (K.add (K.add K.one (g n)) (x n))
  C0 : ∀ n, O.le K.zero (C K p b n)
  hp0 : O.le (p 0) (K.add (K.add K.one (g 0)) (K.add (x 0) (y 0)))
  hp : ∀ n, O.le (p (n + 1)) (K.add (K.add (K.add K.one (g (n + 1))) (h (n + 1))) (K.neg (l n)))
  hb : ∀ n, O.le (K.add K.one (K.neg (lam n))) (b n)
  hb0 : ∀ n, O.le K.zero (b n)
  lm0 : ∀ n, O.le K.zero (lam n)

/-- **the exponent of one site** -/
theorem zf (g h u δ : Nat → R) (k M T : R) (n : Nat) : zz K h g u δ k M T n =
    K.add (K.add (K.neg (K.mul (K.add K.one (tw K)) (K.mul (u (n + 1)) (δ n)))) (K.mul (Pc K (u n) (u (n + 1)) T (Kc K k M)) (K.mul (K.add (h (n + 1)) (K.neg (h n))) (K.add (h (n + 1)) (K.neg (h n))))))
      (K.mul (K.add (K.mul (K.mul (K.add K.one (tw K)) (K.add K.one (tw K))) (K.mul (u (n + 1)) (u (n + 1))))
        (K.mul (K.add K.one (tw K)) (K.mul (g n) (K.mul (K.mul (u (n + 1)) (u (n + 1))) (K.mul (u (n + 1)) (u (n + 1))))))) (K.mul (δ n) (δ n))) := by
  unfold zz Pc TwEnds.dt
  generalize Kc K k M = c
  generalize tw K = t
  generalize fo K = f
  lib_ring

variable (E : R → R) (Ea : ∀ a b, E (K.add a b) = K.mul (E a) (E b)) (E0 : E K.zero = K.one) (E1 : ∀ a, O.le (K.add K.one a) (E a)) (En : ∀ a, O.le K.zero (E a))
variable {g h u v y : Nat → R} {κ k M s T : R}

include Ea E0 E1 En in
/-- **one polarisation** -/
theorem ln (B : Bk K O g h u v y κ k M s T) {p b x l lam δ : Nat → R} (P : Pl K O g h y κ p b x l lam δ) (n : Nat) :
    O.le (K.mul (K.mul (K.mul (C K p b n) (C K p b n)) (E (K.mul (tw K) (Ph K u (fun i => K.mul (h i) (v i)) x s n)))) (v 0))
      (K.mul (K.mul (K.mul (K.mul (Pg K (fun i => K.add K.one (g i)) n) (Pg K (fun i => K.add K.one (g i)) n)) (v n))
        (E (K.add (K.mul (tw K) (Ph K u (fun i => K.mul (h i) (v i)) x s 0)) (Hr K (fun i => K.add (zz K h g u δ k M T i) (so K h v i)) n))))
        (K.mul (E (Hr K y n)) (E (Hr K y n)))) :=
  TwLine.line K O E Ea E0 E1 En B.h1 p b g h u v x y l lam δ κ k M s T B.g0 B.hM B.h0 B.u0 B.v0 B.gh B.hu B.hv B.slow B.hs B.s0 B.hk B.T0 B.hT P.d0 B.k0 P.hd P.hx B.hy B.y0
    P.r1 P.C0 P.hp0 P.hp P.hb P.hb0 P.lm0 n

/-- the exponents of two chains -/
theorem ex (z1 z2 w q : Nat → R) (hw : ∀ i, O.le (K.add (z1 i) (z2 i)) (w i)) : ∀ n,
    O.le (K.add (Hr K (fun i => K.add (z1 i) (q i)) n) (Hr K (fun i => K.add (z2 i) (q i)) n)) (Hr K (fun i => K.add (w i) (K.add (q i) (q i))) n)
  | 0 => R2aAbs.leq K O _ _ (by
      show K.add K.zero K.zero = K.zero
      lib_ring)
  | n + 1 => by
    refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ (ex z1 z2 w q hw n)) (to_sub K O _ _ (hw n))) ?_
    show K.add (K.add (Hr K (fun i => K.add (w i) (K.add (q i) (q i))) n) (K.add (w n) (K.add (q n) (q n))))
      (K.neg (K.add (K.add (Hr K (fun i => K.add (z1 i) (q i)) n) (K.add (z1 n) (q n))) (K.add (Hr K (fun i => K.add (z2 i) (q i)) n) (K.add (z2 n) (q n))))) = _
    generalize Hr K (fun i => K.add (w i) (K.add (q i) (q i))) n = a
    generalize Hr K (fun i => K.add (z1 i) (q i)) n = b
    generalize Hr K (fun i => K.add (z2 i) (q i)) n = c
    lib_ring

include Ea E0 E1 En in
/-- **both polarisations along the chain** -/
theorem duo (B : Bk K O g h u v y κ k M s T) {p b x l lam δ p' b' x' l' lam' δ' : Nat → R} (P : Pl K O g h y κ p b x l lam δ) (P' : Pl K O g h y κ p' b' x' l' lam' δ')
    (w : Nat → R) (hw : ∀ i, O.le (K.add (zz K h g u δ k M T i) (zz K h g u δ' k M T i)) (w i)) (n : Nat) (D : R) (D0 : O.le K.zero D) (hD : O.le D (K.mul (C K p b n) (C K p' b' n))) :
    O.le (K.mul (K.mul (K.mul D D) (E (K.add (K.mul (tw K) (Ph K u (fun i => K.mul (h i) (v i)) x s n)) (K.mul (tw K) (Ph K u (fun i => K.mul (h i) (v i)) x' s n))))) (K.mul (v 0) (v 0)))
      (K.mul (K.mul (K.mul (K.mul (K.mul (Pg K (fun i => K.add K.one (g i)) n) (Pg K (fun i => K.add K.one (g i)) n)) (K.mul (Pg K (fun i => K.add K.one (g i)) n) (Pg K (fun i => K.add K.one (g i)) n))) (K.mul (v n) (v n)))
        (E (K.add (K.add (K.mul (tw K) (Ph K u (fun i => K.mul (h i) (v i)) x s 0)) (K.mul (tw K) (Ph K u (fun i => K.mul (h i) (v i)) x' s 0)))
          (Hr K (fun i => K.add (w i) (K.add (so K h v i) (so K h v i))) n))))
        (K.mul (K.mul (E (Hr K y n)) (E (Hr K y n))) (K.mul (E (Hr K y n)) (E (Hr K y n))))) := by
  have a := ln K O E Ea E0 E1 En B P n
  have a' := ln K O E Ea E0 E1 En B P' n
  have e := ex K O (zz K h g u δ k M T) (zz K h g u δ' k M T) w (so K h v) hw n
  have m := TwEnds.mon K O E Ea E1 En _ _ (O.add_le_add _ _ _ _ (O.le_refl (K.add (K.mul (tw K) (Ph K u (fun i => K.mul (h i) (v i)) x s 0)) (K.mul (tw K) (Ph K u (fun i => K.mul (h i) (v i)) x' s 0)))) e)
  have V0 := B.v0 0
  have Vn := B.v0 n
  have G2 := TwistGap.sq0 K O (Pg K (fun i => K.add K.one (g i)) n)
  have S2 := TwistGap.sq0 K O (E (Hr K y n))
  have F := En (K.mul (tw K) (Ph K u (fun i => K.mul (h i) (v i)) x s n))
  have F' := En (K.mul (tw K) (Ph K u (fun i => K.mul (h i) (v i)) x' s n))
  have c := mul2 K O _ _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (TwistGap.sq0 K O (C K p b n)) F) V0) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (TwistGap.sq0 K O (C K p' b' n)) F') V0) a a'
  have d := mul2 K O _ _ _ _ D0 D0 hD hD
  have r1 : ∀ p1 p2 q1 q2 : R, E (K.add (K.add p1 p2) (K.add q1 q2)) = K.mul (K.mul (E p1) (E p2)) (K.mul (E q1) (E q2)) := fun p1 p2 q1 q2 => by
    rw [Ea (K.add p1 p2) (K.add q1 q2), Ea p1 p2, Ea q1 q2]
  have r2 : ∀ p1 p2 q1 : R, E (K.add (K.add p1 p2) q1) = K.mul (K.mul (E p1) (E p2)) (E q1) := fun p1 p2 q1 => by
    rw [Ea (K.add p1 p2) q1, Ea p1 p2]
  rw [r1, r2] at m
  rw [Ea (K.mul (tw K) (Ph K u (fun i => K.mul (h i) (v i)) x s 0))] at c
  rw [Ea (K.mul (tw K) (Ph K u (fun i => K.mul (h i) (v i)) x' s 0))] at c
  rw [Ea (K.mul (tw K) (Ph K u (fun i => K.mul (h i) (v i)) x s n)), r2]
  refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ F F') (O.mul_nonneg _ _ V0 V0)) (to_sub K O _ _ d)) (to_sub K O _ _ c))
    (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ G2 Vn) (O.mul_nonneg _ _ G2 Vn)) (O.mul_nonneg _ _ S2 S2)) (to_sub K O _ _ m))) ?_
  generalize E (K.mul (tw K) (Ph K u (fun i => K.mul (h i) (v i)) x s n)) = f1
  generalize E (K.mul (tw K) (Ph K u (fun i => K.mul (h i) (v i)) x' s n)) = f2
  generalize E (K.mul (tw K) (Ph K u (fun i => K.mul (h i) (v i)) x s 0)) = f3
  generalize E (K.mul (tw K) (Ph K u (fun i => K.mul (h i) (v i)) x' s 0)) = f4
  generalize E (Hr K (fun i => K.add (w i) (K.add (so K h v i) (so K h v i))) n) = f5
  generalize E (Hr K y n) = f6
  generalize Pg K (fun i => K.add K.one (g i)) n = f7
  generalize C K p b n = c1
  generalize C K p' b' n = c2
  generalize v n = vn
  generalize v 0 = vo
  generalize E (Hr K (fun i => K.add (zz K h g u δ k M T i) (so K h v i)) n) = f8
  generalize E (Hr K (fun i => K.add (zz K h g u δ' k M T i) (so K h v i)) n) = f9
  lib_ring

end TwDuo
#print axioms TwDuo.zf
#print axioms TwDuo.ln
#print axioms TwDuo.ex
#print axioms TwDuo.duo

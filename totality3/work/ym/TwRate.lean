/-
  ym/TwRate — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 26): the cost of one step for an open chain of mass
  at least σ² whose links are weakened.
  C and U are the determinants of ym/TwPiv, with weakened and with full links; p_n ≥ 2 + σ², σ ≥ 0, 0 ≤ 1 − b_n ≤ 2 σ η.
    gr       both determinants grow at least by the factor 1 + σ at each site
    st       **C_{n+1} U_n − C_n U_{n+1} ≤ η C_n U_{n+1}**
    rate     **U_n ≤ C_n ≤ (1 + η)^n U_n**
  For 1 − b ≤ |e|² / σ² this allows η = |e|² / (2 σ³), the term whose sum over the modes of a box is bounded in ym/TwLog.  The diagonal is kept here; in
  the step of ym/TwTurn it is lowered together with the link, so this is a bound for such terms and not the determinant of the slice.
  Scalar links and an open chain only; the two transverse directions together, the closed chain and the mode (0,0,0) are not treated.
  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwPiv

namespace TwRate

open YMChain QBinom UVRec GaussLoss GaussSum
open TwPiv (C U X U_gr all ge xs x0 U_s C_s)
open TwGroup (mul2 pw pw_nn)
open TwistDet (can)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (p b : Nat → R) (σ η : R)

/-- the factor of growth -/
def g : R := K.add K.one σ

variable (h1 : O.le K.zero K.one) (s0 : O.le K.zero σ) (hp : ∀ n, O.le (K.add (tw K) (K.mul σ σ)) (p n)) (hb : ∀ n, O.le K.zero (K.add K.one (K.neg (b n))))

include s0 in
theorem g1 : O.le K.one (g K σ) := of_cert K O _ _ _ s0 (by
  unfold g
  lib_ring)

include hp in
theorem hp2 (n : Nat) : O.le (tw K) (p n) := O.le_trans _ _ _ (of_cert K O _ _ _ (TwistGap.sq0 K O σ) (by
  generalize tw K = t
  lib_ring)) (hp n)

include h1 s0 in
theorem s3 : O.le K.zero (K.mul σ (K.mul σ σ)) := O.mul_nonneg _ _ s0 (O.mul_nonneg _ _ s0 s0)

include h1 s0 hp hb in
/-- **the growth at each site** -/
theorem gr : ∀ n, O.le (K.mul (g K σ) (C K p b n)) (C K p b (n + 1))
  | 0 => by
    have g1' := g1 K O σ s0
    have g0 := O.le_trans _ _ _ h1 g1'
    refine can K O (g K σ) _ _ g1' ?_
    show O.le (K.mul (g K σ) (K.mul (g K σ) K.one)) (K.mul (g K σ) (p 0))
    refine of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ g0 (to_sub K O _ _ (hp 0))) (nn_add K O _ _ h1 (s3 K O σ h1 s0))) ?_
    generalize p 0 = q
    unfold g tw
    lib_ring
  | n + 1 => by
    have q := gr n
    have a := all K p b O h1 (hp2 K O p σ hp) hb n
    have u := U_gr K p O h1 (hp2 K O p σ hp) n
    have c0 := O.le_trans _ _ _ (O.le_trans _ _ _ h1 u.1) a.1
    have c1 := O.le_trans _ _ _ (O.le_trans _ _ _ (O.le_trans _ _ _ h1 u.1) u.2) a.2.1
    have g1' := g1 K O σ s0
    have g0 := O.le_trans _ _ _ h1 g1'
    refine can K O (g K σ) _ _ g1' ?_
    refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ g0 (to_sub K O _ _ (hp (n + 1)))) c1) (O.mul_nonneg _ _ (s3 K O σ h1 s0) c1))
      (nn_add K O _ _ (to_sub K O _ _ q) (O.mul_nonneg _ _ g0 (O.mul_nonneg _ _ (hb n) c0)))) ?_
    rw [C_s]
    generalize C K p b (n + 1) = c'
    generalize C K p b n = c
    generalize p (n + 1) = q
    generalize b n = z
    unfold g tw
    lib_ring

variable (e0 : O.le K.zero η) (he : ∀ n, O.le (K.add K.one (K.neg (b n))) (K.mul (K.add σ σ) η))

include h1 s0 hp hb e0 he in
/-- **the cost of one site** -/
theorem st : ∀ n, O.le (X K p b n) (K.mul η (K.mul (C K p b n) (U K p (n + 1))))
  | 0 => by
    rw [x0]
    have u := U_gr K p O h1 (hp2 K O p σ hp) 0
    exact O.mul_nonneg _ _ e0 (O.mul_nonneg _ _ h1 (O.le_trans _ _ _ (O.le_trans _ _ _ h1 u.1) u.2))
  | n + 1 => by
    have q := st n
    have a := all K p b O h1 (hp2 K O p σ hp) hb n
    have u := U_gr K p O h1 (hp2 K O p σ hp) n
    have u0 := O.le_trans _ _ _ h1 u.1
    have u1 := O.le_trans _ _ _ u0 u.2
    have c0 := O.le_trans _ _ _ u0 a.1
    have z0 := O.mul_nonneg _ _ c0 u1
    have g0 := O.le_trans _ _ _ h1 (g1 K O σ s0)
    have zz : ∀ n, O.le K.zero (K.add K.one (K.neg ((fun _ : Nat => K.one) n))) := fun _ => R2aAbs.leq K O _ _ (by
      show K.zero = K.add K.one (K.neg K.one)
      lib_ring)
    have gc := gr K O p b σ h1 s0 hp hb n
    have gu : O.le (K.mul (g K σ) (U K p (n + 1))) (U K p (n + 1 + 1)) := gr K O p (fun _ => K.one) σ h1 s0 hp zz (n + 1)
    have m := mul2 K O _ _ _ _ (O.mul_nonneg _ _ g0 c0) (O.mul_nonneg _ _ g0 u1) gc gu
    rw [xs]
    refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ (to_sub K O _ _ q) (O.mul_nonneg _ _ (to_sub K O _ _ (he n)) z0))
      (nn_add K O _ _ (O.mul_nonneg _ _ e0 (to_sub K O _ _ m)) (O.mul_nonneg _ _ e0 (O.mul_nonneg _ _ (TwistGap.sq0 K O σ) z0)))) ?_
    generalize X K p b n = x
    generalize C K p b (n + 1) = c'
    generalize C K p b n = c
    generalize U K p (n + 1 + 1) = v'
    generalize U K p (n + 1) = v
    generalize b n = z
    unfold g
    lib_ring

include h1 s0 hp hb e0 he in
/-- **the determinant with weakened links** -/
theorem rate : ∀ n, O.le (U K p n) (C K p b n) ∧ O.le (C K p b n) (K.mul (pw K (K.add K.one η) n) (U K p n))
  | 0 => ⟨O.le_refl _, R2aAbs.leq K O _ _ (by
      show K.one = K.mul K.one K.one
      lib_ring)⟩
  | n + 1 => by
    refine ⟨ge K p b O h1 (hp2 K O p σ hp) hb (n + 1), ?_⟩
    have q := (rate n).2
    have s := st K O p b σ η h1 s0 hp hb e0 he n
    have u := U_gr K p O h1 (hp2 K O p σ hp) n
    have u1 := O.le_trans _ _ _ (O.le_trans _ _ _ h1 u.1) u.2
    have o0 : O.le K.zero (K.add K.one η) := nn_add K O _ _ h1 e0
    refine can K O (U K p n) _ _ u.1 ?_
    refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ s) (O.mul_nonneg _ _ (O.mul_nonneg _ _ o0 u1) (to_sub K O _ _ q))) ?_
    show K.add (K.mul (U K p n) (K.mul (K.mul (pw K (K.add K.one η) n) (K.add K.one η)) (U K p (n + 1)))) _ = _
    unfold X
    generalize C K p b (n + 1) = c'
    generalize C K p b n = c
    generalize U K p (n + 1) = v'
    generalize U K p n = v
    generalize pw K (K.add K.one η) n = w
    lib_ring

end TwRate
#print axioms TwRate.g1
#print axioms TwRate.hp2
#print axioms TwRate.s3
#print axioms TwRate.gr
#print axioms TwRate.st
#print axioms TwRate.rate

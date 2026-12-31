/-
  ym/TorCurl — T45, CL1-b3 (Band0, region of BandP, step 47m-15br): the form of ym/FixBase at a flat base in the maximal torus splits into the colours.
  The base links are t(p_l) = p_l.1 + p_l.2 k with |p_l| = 1, the coordinates ℓ_l = (u_l, z_l): u_l in the plane of i, j and z_l on the axis k.
    cj_t     the conjugation by t(p) turns the plane by p² and fixes the axis
    fq_t     **if p_1 p_2 = p_4 p_3 around a plaquette, then
                 |L + (P₀ − 1)|² = |b_1 + r_1 b_2 − r_4 b_3 − b_4|² + (z_1 + z_2 − z_3 − z_4)²**,
             r_l = p_l² and b_l = r_l u_l
    sum_t    the same for the sum over a list of plaquettes
    n_b      |b_l| = |u_l|
  So the form of the plane is the covariant curl with the rotations r_l and the form of the axis is the curl without rotation.  They have no term in common.
  The numbering of the links of a box and the gauge are not treated here.  Over every commutative ring.  Lean 4 core only, no axioms.
-/
import ym.FixBase

namespace TorCurl

open YMChain QBinom UVRec TwistGap SheetSum RectStokes PathShift PlaqMove FlatStep CurlMove
open GaussSum (sm)
open FixBase (lq fq z0)

variable {R : Type} (K : DetChain.CRing R)

def pm (a b : R × R) : R × R := (K.add (K.mul a.1 b.1) (K.neg (K.mul a.2 b.2)), K.add (K.mul a.1 b.2) (K.mul a.2 b.1))
def pa (a b : R × R) : R × R := (K.add a.1 b.1, K.add a.2 b.2)
def pn (a : R × R) : R × R := (K.neg a.1, K.neg a.2)
def pc (a : R × R) : R × R := (a.1, K.neg a.2)
def n2 (a : R × R) : R := K.add (K.mul a.1 a.1) (K.mul a.2 a.2)
/-- the element of the torus -/
def tt (p : R × R) : H4 R := ⟨p.1, ⟨K.zero, K.zero, p.2⟩⟩
/-- the coordinate with the plane part u and the axis part z -/
def pl (u : R × R) (z : R) : H4 R := ⟨K.zero, ⟨u.1, u.2, z⟩⟩

theorem pm_as (a b c : R × R) : pm K (pm K a b) c = pm K a (pm K b c) := by
  apply Prod.ext <;> (dsimp only [pm]; lib_ring)
theorem pm_sq (a b : R × R) : pm K (pm K a b) (pm K a b) = pm K (pm K a a) (pm K b b) := by
  apply Prod.ext <;> (dsimp only [pm]; lib_ring)
theorem pm_a (a b c : R × R) : pm K a (pa K b c) = pa K (pm K a b) (pm K a c) := by
  apply Prod.ext <;> (dsimp only [pm, pa]; lib_ring)
theorem pm_n (a b : R × R) : pm K a (pn K b) = pn K (pm K a b) := by
  apply Prod.ext <;> (dsimp only [pm, pn]; lib_ring)
theorem n2_m (a b : R × R) : n2 K (pm K a b) = K.mul (n2 K a) (n2 K b) := by
  dsimp only [pm, n2]
  lib_ring
theorem pm_c (a b : R × R) (h : n2 K b = K.one) : pm K (pm K a b) (pc K b) = a := by
  have e1 : (pm K (pm K a b) (pc K b)).1 = K.mul a.1 (n2 K b) := by
    dsimp only [pm, pc, n2]
    lib_ring
  have e2 : (pm K (pm K a b) (pc K b)).2 = K.mul a.2 (n2 K b) := by
    dsimp only [pm, pc, n2]
    lib_ring
  rw [h] at e1 e2
  exact Prod.ext (e1.trans (by lib_ring)) (e2.trans (by lib_ring))

theorem tt_m (a b : R × R) : qm K (tt K a) (tt K b) = tt K (pm K a b) := by
  apply h4_ext <;> (dsimp only [tt, pm, qm, dot, cr, sc, ad, ng]; lib_ring)
theorem tt_c (a : R × R) : qc K (tt K a) = tt K (pc K a) := by
  apply h4_ext <;> (dsimp only [tt, pc, qc, ng]; try lib_ring)
theorem tt_u (a : R × R) : qn K (tt K a) = n2 K a := by
  dsimp only [tt, qn, nr, dot, n2]
  lib_ring
theorem pl_c (u : R × R) (z : R) : qc K (pl K u z) = pl K (pn K u) (K.neg z) := by
  apply h4_ext <;> (dsimp only [pl, pn, qc, ng]; try lib_ring)
theorem pl_a (u v : R × R) (z w : R) : qa K (pl K u z) (pl K v w) = pl K (pa K u v) (K.add z w) := by
  apply h4_ext <;> (dsimp only [pl, pa, qa, ad]; try lib_ring)
theorem pl_n (u : R × R) (z : R) : qn K (pl K u z) = K.add (n2 K u) (K.mul z z) := by
  dsimp only [pl, qn, nr, dot, n2]
  lib_ring

/-- **the conjugation by an element of the torus** -/
theorem cj_t (p u : R × R) (z : R) (h : n2 K p = K.one) : cj K (tt K p) (pl K u z) = pl K (pm K (pm K p p) u) z := by
  have e : z = K.mul (n2 K p) z := by rw [h, K.one_mul]
  refine Eq.trans ?_ (congrArg (pl K (pm K (pm K p p) u)) e.symm)
  unfold cj
  apply h4_ext <;> (dsimp only [tt, pl, pm, n2, qm, qc, dot, cr, sc, ad, ng]; lib_ring)

/-- |r u| = |u| -/
theorem n_b (p u : R × R) (h : n2 K p = K.one) : n2 K (pm K (pm K p p) u) = n2 K u := by
  rw [n2_m, n2_m, h, K.one_mul, K.one_mul]

section
variable {A : Type} (p : A → R × R) (h : ∀ i, n2 K (p i) = K.one) (u : A → R × R) (z : A → R)

/-- the turned plane part -/
def bb (i : A) : R × R := pm K (pm K (p i) (p i)) (u i)

/-- the covariant curl of the plane parts -/
def cw (q : A × A × A × A) : R × R :=
  pa K (pa K (bb K p u q.1) (pm K (pm K (p q.1) (p q.1)) (bb K p u q.2.1))) (pn K (pa K (pm K (pm K (p q.2.2.2) (p q.2.2.2)) (bb K p u q.2.2.1)) (bb K p u q.2.2.2)))
/-- the curl of the axis parts -/
def ca (q : A × A × A × A) : R := K.add (K.add (z q.1) (z q.2.1)) (K.neg (K.add (z q.2.2.1) (z q.2.2.2)))

include h in
/-- **one plaquette** -/
theorem fq_t (q : A × A × A × A) (e : pm K (p q.1) (p q.2.1) = pm K (p q.2.2.2) (p q.2.2.1)) :
    fq K (fun i => tt K (p i)) (fun i => pl K (u i) (z i)) q = K.add (n2 K (cw K p u q)) (K.mul (ca K z q) (ca K z q)) := by
  obtain ⟨a, b, c, d⟩ := q
  have h12 : n2 K (pm K (p a) (p b)) = K.one := by rw [n2_m, h, h, K.one_mul]
  have e3 : pm K (pm K (p a) (p b)) (pc K (p c)) = p d := by
    rw [show pm K (p a) (p b) = pm K (p d) (p c) from e]
    exact pm_c K _ _ (h c)
  have eP : m1 K (plq K (fun i => tt K (p i)) (a, b, c, d)) = z0 K := by
    have f : plq K (fun i => tt K (p i)) (a, b, c, d) = qm K (qm K (qm K (tt K (p a)) (tt K (p b))) (qc K (tt K (p c)))) (qc K (tt K (p d))) := rfl
    rw [f, tt_m, tt_c, tt_m, e3, inv_r K _ ((tt_u K (p d)).trans (h d))]
    apply h4_ext <;> (dsimp only [m1, qa, qg, qo, z0, ad, ng]; lib_ring)
  have eL : lq K (fun i => tt K (p i)) (fun i => pl K (u i) (z i)) (a, b, c, d) = pl K (cw K p u (a, b, c, d)) (ca K z (a, b, c, d)) := by
    show qa K (qa K (qa K (qa K (z0 K) (cj K (tt K (p a)) (pl K (u a) (z a)))) (cj K (qm K (tt K (p a)) (tt K (p b))) (pl K (u b) (z b)))) (cj K (qm K (tt K (p a)) (tt K (p b))) (qc K (pl K (u c) (z c)))))
      (cj K (qm K (qm K (tt K (p a)) (tt K (p b))) (qc K (tt K (p c)))) (qc K (pl K (u d) (z d)))) = _
    rw [FixBase.z_ad, tt_m, tt_c, tt_m, e3, pl_c, pl_c, cj_t K _ _ _ (h a), cj_t K _ _ _ h12, cj_t K _ _ _ h12, cj_t K _ _ _ (h d), pl_a, pl_a, pl_a]
    have g1 : pm K (pm K (pm K (p a) (p b)) (pm K (p a) (p b))) (u b) = pm K (pm K (p a) (p a)) (bb K p u b) := by
      rw [pm_sq, pm_as]
      rfl
    have g2 : pm K (pm K (pm K (p a) (p b)) (pm K (p a) (p b))) (pn K (u c)) = pn K (pm K (pm K (p d) (p d)) (bb K p u c)) := by
      rw [show pm K (p a) (p b) = pm K (p d) (p c) from e, pm_sq, pm_as, pm_n, pm_n]
      rfl
    have g3 : pm K (pm K (p d) (p d)) (pn K (u d)) = pn K (bb K p u d) := pm_n K _ _
    rw [g1, g2, g3]
    show pl K (pa K (pa K (pa K (bb K p u a) (pm K (pm K (p a) (p a)) (bb K p u b))) (pn K (pm K (pm K (p d) (p d)) (bb K p u c)))) (pn K (bb K p u d))) (K.add (K.add (K.add (z a) (z b)) (K.neg (z c))) (K.neg (z d)))
      = pl K (pa K (pa K (bb K p u a) (pm K (pm K (p a) (p a)) (bb K p u b))) (pn K (pa K (pm K (pm K (p d) (p d)) (bb K p u c)) (bb K p u d)))) (K.add (K.add (z a) (z b)) (K.neg (K.add (z c) (z d))))
    generalize bb K p u a = x1
    generalize pm K (pm K (p a) (p a)) (bb K p u b) = x2
    generalize pm K (pm K (p d) (p d)) (bb K p u c) = x3
    generalize bb K p u d = x4
    apply h4_ext <;> (dsimp only [pl, pa, pn]; try lib_ring)
  unfold FixBase.fq
  rw [eP, eL]
  have ez : qa K (pl K (cw K p u (a, b, c, d)) (ca K z (a, b, c, d))) (z0 K) = pl K (cw K p u (a, b, c, d)) (ca K z (a, b, c, d)) := by
    generalize cw K p u (a, b, c, d) = x1
    generalize ca K z (a, b, c, d) = x2
    apply h4_ext <;> (dsimp only [pl, qa, z0, ad]; lib_ring)
  rw [ez, pl_n]

include h in
/-- **the sum over the plaquettes** -/
theorem sum_t : ∀ P : List (A × A × A × A), (∀ q, q ∈ P → pm K (p q.1) (p q.2.1) = pm K (p q.2.2.2) (p q.2.2.1)) →
    sm K (fq K (fun i => tt K (p i)) (fun i => pl K (u i) (z i))) P = K.add (sm K (fun q => n2 K (cw K p u q)) P) (sm K (fun q => K.mul (ca K z q) (ca K z q)) P)
  | [], _ => by
    show K.zero = K.add K.zero K.zero
    lib_ring
  | q :: P, e => by
    show K.add (fq K (fun i => tt K (p i)) (fun i => pl K (u i) (z i)) q) (sm K (fq K (fun i => tt K (p i)) (fun i => pl K (u i) (z i))) P)
      = K.add (K.add (n2 K (cw K p u q)) (sm K (fun q => n2 K (cw K p u q)) P)) (K.add (K.mul (ca K z q) (ca K z q)) (sm K (fun q => K.mul (ca K z q) (ca K z q)) P))
    rw [fq_t K p h u z q (e q (List.Mem.head _)), sum_t P (fun r hr => e r (List.Mem.tail _ hr))]
    generalize n2 K (cw K p u q) = x1
    generalize sm K (fun q => n2 K (cw K p u q)) P = x2
    generalize ca K z q = x3
    generalize sm K (fun q => K.mul (ca K z q) (ca K z q)) P = x4
    lib_ring
end

end TorCurl
#print axioms TorCurl.pm_as
#print axioms TorCurl.pm_sq
#print axioms TorCurl.pm_a
#print axioms TorCurl.pm_n
#print axioms TorCurl.n2_m
#print axioms TorCurl.pm_c
#print axioms TorCurl.tt_m
#print axioms TorCurl.tt_c
#print axioms TorCurl.tt_u
#print axioms TorCurl.pl_c
#print axioms TorCurl.pl_a
#print axioms TorCurl.pl_n
#print axioms TorCurl.cj_t
#print axioms TorCurl.n_b
#print axioms TorCurl.fq_t
#print axioms TorCurl.sum_t

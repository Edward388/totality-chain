/-
  ym/CubeExp — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 24-3b): the third power expands distances near 1 in SU(2).
  ω, η unit quaternions with nonnegative real parts and vector parts of length at most s; E = ω − η, c = 3 − 6 s².
    split     ω³ − η³ = ω² E + ω E η + E η²
    mono      **c |E|² ≤ ⟨E, ω³ − η³⟩**
    expand    **c² |E|² ≤ |ω³ − η³|²** when c ≥ 0; so for 3 s² ≤ 1 the third power does not decrease distances
  In ym/EndMove the ratio ω of the ends goes to ω³.  That a map which does not decrease distances does not increase the Haar measure of the
  preimage, which would bound the number J' of ym/CellPair on small cells by a constant, is not proved here.
  Over every ordered commutative ring with Rt.  Lean 4 core only, no axioms.
-/
import ym.SliceGp

namespace CubeExp

open YMChain QBinom UVRec TwistGap SheetSum RectStokes PathShift PlaqMove

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def cu3 (q : H4 R) : H4 R := qm K (qm K q q) q
def df4 (a b : H4 R) : H4 R := qa K a (qg K b)

theorem split (x y : H4 R) : df4 K (cu3 K x) (cu3 K y) =
    qa K (qa K (qm K (qm K x x) (df4 K x y)) (qm K (qm K x (df4 K x y)) y)) (qm K (df4 K x y) (qm K y y)) := by
  apply h4_ext <;>
  · cases x with | mk x0 v =>
    cases v
    cases y with | mk y0 u =>
    cases u
    dsimp only [df4, cu3, qm, qa, qg, dot, cr, ad, sc, ng]
    lib_ring

/-- the three terms of the inner product -/
theorem in_l (e a : H4 R) : qd K e (qm K a e) = K.mul a.w (qn K e) := by
  cases e with | mk e0 v =>
  cases v
  cases a with | mk a0 u =>
  cases u
  dsimp only [qd, qm, qn, nr, dot, cr, ad, sc]
  lib_ring

theorem in_r (e a : H4 R) : qd K e (qm K e a) = K.mul a.w (qn K e) := by
  cases e with | mk e0 v =>
  cases v
  cases a with | mk a0 u =>
  cases u
  dsimp only [qd, qm, qn, nr, dot, cr, ad, sc]
  lib_ring

theorem in_m (e a b : H4 R) : qd K e (qm K (qm K a e) b) = K.add (K.mul (K.mul a.w b.w) (qn K e)) (qm K (qm K (qm K (qc K e) (vc K a)) e) (vc K b)).w := by
  cases e with | mk e0 v =>
  cases v
  cases a with | mk a0 u =>
  cases u
  cases b with | mk b0 t =>
  cases t
  dsimp only [qd, qm, qn, vc, qc, nr, dot, cr, ad, sc, ng]
  lib_ring

theorem qd_add (e a b : H4 R) : qd K e (qa K a b) = K.add (qd K e a) (qd K e b) := by
  cases e with | mk e0 v =>
  cases v
  cases a with | mk a0 u =>
  cases u
  cases b with | mk b0 t =>
  cases t
  dsimp only [qd, qa, dot, ad]
  lib_ring

theorem sq_w (a : H4 R) (h : qn K a = K.one) : (qm K a a).w = K.add K.one (K.neg (K.add (nr K a.v) (nr K a.v))) := by
  have e : (qm K a a).w = K.add (qn K a) (K.neg (K.add (nr K a.v) (nr K a.v))) := by
    cases a with | mk a0 u =>
    cases u
    dsimp only [qm, qn, nr, dot]
    lib_ring
  rw [e, h]

def three : R := K.add K.one (K.add K.one K.one)
/-- 3 − 6 s² -/
def c3 (s : R) : R := K.mul (three K) (K.add K.one (K.neg (K.add (K.mul s s) (K.mul s s))))

variable (rt : Rt K O)

include rt in
/-- **monotone** -/
theorem mono (s : R) (x y : H4 R) (ux : qn K x = K.one) (uy : qn K y = K.one) (x0 : O.le K.zero x.w) (y0 : O.le K.zero y.w) (s1 : O.le (K.mul s s) K.one)
    (hx : O.le (nr K x.v) (K.mul s s)) (hy : O.le (nr K y.v) (K.mul s s)) :
    O.le (K.mul (c3 K s) (qn K (df4 K x y))) (qd K (df4 K x y) (df4 K (cu3 K x) (cu3 K y))) := by
  rw [split, qd_add, qd_add, in_l, in_m, in_r, sq_w K x ux, sq_w K y uy]
  generalize df4 K x y = e
  have N := qn0 K O e
  have S := sq0 K O s
  -- the middle term
  have q : qn K (qg K (qm K (qm K (qm K (qc K e) (vc K x)) e) (vc K y))) = K.mul (K.mul (qn K e) (qn K e)) (K.mul (nr K x.v) (nr K y.v)) := by
    rw [QuadLow.qg_qn, qn_mul, qn_mul, qn_mul, qn_qc, qn_vc, qn_vc]
    lib_ring
  have b := w_le K O rt (qg K (qm K (qm K (qm K (qc K e) (vc K x)) e) (vc K y))) (K.mul (qn K e) (K.mul s s)) ⟨O.mul_nonneg _ _ N S, by
    rw [q]
    have m := mul_sq K O _ _ _ _ (nr0 K O x.v) S hx hy
    refine of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ N N) (to_sub K O _ _ m)) ?_
    lib_ring⟩
  -- the real parts
  have ex : K.mul x.w x.w = K.add K.one (K.neg (nr K x.v)) := by
    rw [← ux]
    unfold qn
    generalize nr K x.v = n
    lib_ring
  have ey : K.mul y.w y.w = K.add K.one (K.neg (nr K y.v)) := by
    rw [← uy]
    unfold qn
    generalize nr K y.v = n
    lib_ring
  have w := rt (K.add K.one (K.neg (K.mul s s))) (K.mul x.w y.w) (O.mul_nonneg _ _ x0 y0) (by
    have a : K.mul (K.mul x.w y.w) (K.mul x.w y.w) = K.mul (K.mul x.w x.w) (K.mul y.w y.w) := by lib_ring
    rw [a, ex, ey]
    have t := to_sub K O _ _ s1
    have tx : O.le (K.add K.one (K.neg (K.mul s s))) (K.add K.one (K.neg (nr K x.v))) := of_cert K O _ _ _ (to_sub K O _ _ hx) (by lib_ring)
    have ty : O.le (K.add K.one (K.neg (K.mul s s))) (K.add K.one (K.neg (nr K y.v))) := of_cert K O _ _ _ (to_sub K O _ _ hy) (by lib_ring)
    exact mul_sq K O _ _ _ _ t (O.le_trans _ _ _ t ty) tx ty)
  have r1 := O.mul_nonneg _ _ N (nn_add K O _ _ (to_sub K O _ _ hx) (to_sub K O _ _ hx))
  have r2 := O.mul_nonneg _ _ N (nn_add K O _ _ (to_sub K O _ _ hy) (to_sub K O _ _ hy))
  have r3 := O.mul_nonneg _ _ N (to_sub K O _ _ w)
  refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ r1 r2) (nn_add K O _ _ r3 (to_sub K O _ _ b))) ?_
  have g : (qg K (qm K (qm K (qm K (qc K e) (vc K x)) e) (vc K y))).w = K.neg (qm K (qm K (qm K (qc K e) (vc K x)) e) (vc K y)).w := rfl
  rw [g]
  generalize (qm K (qm K (qm K (qc K e) (vc K x)) e) (vc K y)).w = z
  generalize qn K e = n
  generalize nr K x.v = p
  generalize nr K y.v = p'
  generalize x.w = a
  generalize y.w = a'
  unfold c3 three
  lib_ring

include rt in
/-- **the third power expands** -/
theorem expand (s : R) (x y : H4 R) (ux : qn K x = K.one) (uy : qn K y = K.one) (x0 : O.le K.zero x.w) (y0 : O.le K.zero y.w) (s1 : O.le (K.mul s s) K.one)
    (hx : O.le (nr K x.v) (K.mul s s)) (hy : O.le (nr K y.v) (K.mul s s)) (c0 : O.le K.zero (c3 K s)) :
    O.le (K.mul (K.mul (c3 K s) (c3 K s)) (qn K (df4 K x y))) (qn K (df4 K (cu3 K x) (cu3 K y))) := by
  have m := O.mul_nonneg _ _ c0 (to_sub K O _ _ (mono K O rt s x y ux uy x0 y0 s1 hx hy))
  generalize c3 K s = c at m ⊢
  generalize df4 K x y = e at m ⊢
  generalize df4 K (cu3 K x) (cu3 K y) = d at m ⊢
  have p := qn0 K O (qa K d (qm K (rl K (K.neg c)) e))
  refine of_cert K O _ _ _ (nn_add K O _ _ p (nn_add K O _ _ m m)) ?_
  cases e with | mk e0 v =>
  cases v
  cases d with | mk d0 u =>
  cases u
  dsimp only [qn, qa, qm, rl, qd, nr, dot, cr, ad, sc]
  lib_ring

end CubeExp

#print axioms CubeExp.split
#print axioms CubeExp.mono
#print axioms CubeExp.expand

/-
  ym/TwReal — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 55): from the complex background of the slice to
  real chords.
  φ is half the phase, (c, s) its cosine and sine, d = exp(2 i φ) − 1, a = 2 s the chord, p = c + i s.  The next time has the half phase φ − Δ, (C, D) the
  cosine and sine of Δ, s' = s C − c D, a' = 2 s'.  A real vector f across the chords gives the transverse field i p f.
    bk       d = i p a: the background is the chord up to a phase
    one      in one direction conj(e) (i p' f) = −2 D f conj(p), e the change of the background in ym/TwStep
    low      **|Σ ē u|² ≥ (Σ C a f)²** for u = i p' f with f across a': the lowering is at least that of the chords, up to the factors C
    ovl      **the overlap of i p f and i p' f' is Σ (C + i D) f f'**, so its square is at least (Σ C f f')²
    loss     for unit vectors f, f' and 0 ≤ 1 − C ≤ ζ: **(Σ C f f')² ≥ (f·f')² − 2 ζ**
  So the phases cost at most 2 ζ in the square of a link, of the size of the square of the change of the phases, without a factor U².  That the bound of
  ym/TwTwo holds for links with complex entries is not proved here.  Over every (ordered) commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwWhole

namespace TwReal

open YMChain QBinom UVRec GaussLoss
open TwMode (Cx cm ca cn cc cq cxe dv)
open TwFour (rs)
open TwVert (rl)
open TwStep (ed)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- exp(2 i φ) − 1 -/
def bg (c s : R) : Cx R := ⟨K.add (K.add (K.mul c c) (K.neg (K.mul s s))) (K.neg K.one), K.mul (tw K) (K.mul c s)⟩
/-- the field i p f -/
def fd (c s f : R) : Cx R := ⟨K.neg (K.mul s f), K.mul c f⟩
/-- the sine at the next time -/
def sn (c s C D : R) : R := K.add (K.mul s C) (K.neg (K.mul c D))
/-- the cosine at the next time -/
def cn' (c s C D : R) : R := K.add (K.mul c C) (K.mul s D)

/-- **the background is the chord up to a phase** -/
theorem bk (c s : R) (h : K.add (K.mul c c) (K.mul s s) = K.one) : bg K c s = fd K c s (K.mul (tw K) s) := by
  apply cxe
  · show K.add (K.add (K.mul c c) (K.neg (K.mul s s))) (K.neg K.one) = K.neg (K.mul s (K.mul (tw K) s))
    rw [← h]
    unfold tw
    lib_ring
  · show K.mul (tw K) (K.mul c s) = K.mul c (K.mul (tw K) s)
    generalize tw K = t
    lib_ring

/-- **one direction** -/
theorem one (c s C D f : R) (h : K.add (K.mul c c) (K.mul s s) = K.one) (H : K.add (K.mul C C) (K.mul D D) = K.one) :
    cm K (cc K (ed K C D (bg K c s))) (fd K (cn' K c s C D) (sn K c s C D) f) = ⟨K.neg (K.mul (K.mul (tw K) (K.mul D f)) c), K.mul (K.mul (tw K) (K.mul D f)) s⟩ := by
  have e : cm K (cc K (ed K C D (bg K c s))) (fd K (cn' K c s C D) (sn K c s C D) f) =
      ⟨K.neg (K.mul (K.mul (K.add (K.mul c c) (K.mul s s)) (K.add (K.mul C C) (K.mul D D))) (K.mul (K.mul (tw K) (K.mul D f)) c)),
        K.mul (K.mul (K.add (K.mul c c) (K.mul s s)) (K.add (K.mul C C) (K.mul D D))) (K.mul (K.mul (tw K) (K.mul D f)) s)⟩ := by
    apply cxe
    · dsimp only [cm, cc, ed, bg, fd, cn', sn, ca, rl]
      unfold tw
      lib_ring
    · dsimp only [cm, cc, ed, bg, fd, cn', sn, ca, rl]
      unfold tw
      lib_ring
  rw [e, h, H]
  apply cxe
  · show K.neg (K.mul (K.mul K.one K.one) (K.mul (K.mul (tw K) (K.mul D f)) c)) = K.neg (K.mul (K.mul (tw K) (K.mul D f)) c)
    generalize tw K = t
    lib_ring
  · show K.mul (K.mul K.one K.one) (K.mul (K.mul (tw K) (K.mul D f)) s) = K.mul (K.mul (tw K) (K.mul D f)) s
    generalize tw K = t
    lib_ring

variable (c1 c2 c3 s1 s2 s3 C1 C2 C3 D1 D2 D3 : R)
  (h1 : K.add (K.mul c1 c1) (K.mul s1 s1) = K.one) (h2 : K.add (K.mul c2 c2) (K.mul s2 s2) = K.one) (h3 : K.add (K.mul c3 c3) (K.mul s3 s3) = K.one)
  (H1 : K.add (K.mul C1 C1) (K.mul D1 D1) = K.one) (H2 : K.add (K.mul C2 C2) (K.mul D2 D2) = K.one) (H3 : K.add (K.mul C3 C3) (K.mul D3 D3) = K.one)

/-- Σ C x y -/
def wd (x1 x2 x3 y1 y2 y3 : R) : R := K.add (K.mul C1 (K.mul x1 y1)) (K.add (K.mul C2 (K.mul x2 y2)) (K.mul C3 (K.mul x3 y3)))

include h1 h2 h3 H1 H2 H3 in
/-- **the lowering seen by the chords** -/
theorem low (f1 f2 f3 : R) (hf : K.add (K.mul (K.mul (tw K) (sn K c1 s1 C1 D1)) f1) (K.add (K.mul (K.mul (tw K) (sn K c2 s2 C2 D2)) f2) (K.mul (K.mul (tw K) (sn K c3 s3 C3 D3)) f3)) = K.zero) :
    O.le (K.mul (wd K C1 C2 C3 (K.mul (tw K) s1) (K.mul (tw K) s2) (K.mul (tw K) s3) f1 f2 f3) (wd K C1 C2 C3 (K.mul (tw K) s1) (K.mul (tw K) s2) (K.mul (tw K) s3) f1 f2 f3))
      (cq K (dv K (ed K C1 D1 (bg K c1 s1)) (ed K C2 D2 (bg K c2 s2)) (ed K C3 D3 (bg K c3 s3))
        (fd K (cn' K c1 s1 C1 D1) (sn K c1 s1 C1 D1) f1) (fd K (cn' K c2 s2 C2 D2) (sn K c2 s2 C2 D2) f2) (fd K (cn' K c3 s3 C3 D3) (sn K c3 s3 C3 D3) f3))) := by
  have w : wd K C1 C2 C3 (K.mul (tw K) s1) (K.mul (tw K) s2) (K.mul (tw K) s3) f1 f2 f3 =
      K.add (K.mul (K.mul (tw K) (K.mul D1 f1)) c1) (K.add (K.mul (K.mul (tw K) (K.mul D2 f2)) c2) (K.mul (K.mul (tw K) (K.mul D3 f3)) c3)) := by
    have e : wd K C1 C2 C3 (K.mul (tw K) s1) (K.mul (tw K) s2) (K.mul (tw K) s3) f1 f2 f3 =
        K.add (K.add (K.mul (K.mul (tw K) (sn K c1 s1 C1 D1)) f1) (K.add (K.mul (K.mul (tw K) (sn K c2 s2 C2 D2)) f2) (K.mul (K.mul (tw K) (sn K c3 s3 C3 D3)) f3)))
          (K.add (K.mul (K.mul (tw K) (K.mul D1 f1)) c1) (K.add (K.mul (K.mul (tw K) (K.mul D2 f2)) c2) (K.mul (K.mul (tw K) (K.mul D3 f3)) c3))) := by
      unfold wd sn
      generalize tw K = t
      lib_ring
    rw [e, hf]
    generalize tw K = t
    lib_ring
  unfold dv
  rw [one K c1 s1 C1 D1 f1 h1 H1, one K c2 s2 C2 D2 f2 h2 H2, one K c3 s3 C3 D3 f3 h3 H3, w]
  refine of_cert K O _ _ _ (TwistGap.sq0 K O (K.add (K.mul (K.mul (tw K) (K.mul D1 f1)) s1) (K.add (K.mul (K.mul (tw K) (K.mul D2 f2)) s2) (K.mul (K.mul (tw K) (K.mul D3 f3)) s3)))) ?_
  dsimp only [cq, ca]
  generalize tw K = t
  lib_ring

/-- the overlap in one direction -/
theorem ov1 (c s C D f f' : R) (h : K.add (K.mul c c) (K.mul s s) = K.one) :
    cm K (cc K (fd K (cn' K c s C D) (sn K c s C D) f')) (fd K c s f) = ⟨K.mul C (K.mul f f'), K.mul D (K.mul f f')⟩ := by
  have e : cm K (cc K (fd K (cn' K c s C D) (sn K c s C D) f')) (fd K c s f) =
      ⟨K.mul (K.add (K.mul c c) (K.mul s s)) (K.mul C (K.mul f f')), K.mul (K.add (K.mul c c) (K.mul s s)) (K.mul D (K.mul f f'))⟩ := by
    apply cxe
    · dsimp only [cm, cc, fd, cn', sn]
      lib_ring
    · dsimp only [cm, cc, fd, cn', sn]
      lib_ring
  rw [e, h]
  apply cxe
  · show K.mul K.one (K.mul C (K.mul f f')) = K.mul C (K.mul f f')
    lib_ring
  · show K.mul K.one (K.mul D (K.mul f f')) = K.mul D (K.mul f f')
    lib_ring

include h1 h2 h3 in
/-- **the overlap of two transverse fields** -/
theorem ovl (f1 f2 f3 g1 g2 g3 : R) : dv K (fd K (cn' K c1 s1 C1 D1) (sn K c1 s1 C1 D1) g1) (fd K (cn' K c2 s2 C2 D2) (sn K c2 s2 C2 D2) g2) (fd K (cn' K c3 s3 C3 D3) (sn K c3 s3 C3 D3) g3)
    (fd K c1 s1 f1) (fd K c2 s2 f2) (fd K c3 s3 f3) = ⟨wd K C1 C2 C3 f1 f2 f3 g1 g2 g3, wd K D1 D2 D3 f1 f2 f3 g1 g2 g3⟩ := by
  unfold dv
  rw [ov1 K c1 s1 C1 D1 f1 g1 h1, ov1 K c2 s2 C2 D2 f2 g2 h2, ov1 K c3 s3 C3 D3 f3 g3 h3]
  apply cxe
  · dsimp only [ca, wd]
    lib_ring
  · dsimp only [ca, wd]
    lib_ring

/-- **the cost of the phases** -/
theorem loss (o1 : O.le K.zero K.one) (f1 f2 f3 g1 g2 g3 ζ : R) (nf : TwAng.sq3 K f1 f2 f3 = K.one) (ng : TwAng.sq3 K g1 g2 g3 = K.one)
    (z1 : O.le K.zero (K.add K.one (K.neg C1))) (z2 : O.le K.zero (K.add K.one (K.neg C2))) (z3 : O.le K.zero (K.add K.one (K.neg C3)))
    (l1 : O.le (K.add K.one (K.neg C1)) ζ) (l2 : O.le (K.add K.one (K.neg C2)) ζ) (l3 : O.le (K.add K.one (K.neg C3)) ζ) :
    O.le (K.add (K.mul (wd K K.one K.one K.one f1 f2 f3 g1 g2 g3) (wd K K.one K.one K.one f1 f2 f3 g1 g2 g3)) (K.neg (K.mul (tw K) ζ)))
      (K.mul (wd K C1 C2 C3 f1 f2 f3 g1 g2 g3) (wd K C1 C2 C3 f1 f2 f3 g1 g2 g3)) := by
  have t0 : O.le K.zero (tw K) := nn_add K O _ _ o1 o1
  have f0 : O.le K.zero (fo K) := nn_add K O _ _ t0 t0
  have S1 : ∀ x y : R, O.le K.zero (K.add (K.mul x x) (K.mul y y)) := fun x y => nn_add K O _ _ (TwistGap.sq0 K O x) (TwistGap.sq0 K O y)
  -- the vectors f + g and f − g
  have p2 : O.le K.zero (K.add (tw K) (K.mul (tw K) (wd K K.one K.one K.one f1 f2 f3 g1 g2 g3))) := by
    refine O.le_trans _ _ _ (nn_add K O _ _ (TwistGap.sq0 K O (K.add f1 g1)) (nn_add K O _ _ (TwistGap.sq0 K O (K.add f2 g2)) (TwistGap.sq0 K O (K.add f3 g3)))) (R2aAbs.leq K O _ _ ?_)
    have e : tw K = K.add (TwAng.sq3 K f1 f2 f3) (TwAng.sq3 K g1 g2 g3) := by rw [nf, ng]; rfl
    refine Eq.trans ?_ (congrArg (fun v => K.add v (K.mul (tw K) (wd K K.one K.one K.one f1 f2 f3 g1 g2 g3))) e.symm)
    unfold TwAng.sq3 wd tw
    lib_ring
  have m2 : O.le K.zero (K.add (tw K) (K.neg (K.mul (tw K) (wd K K.one K.one K.one f1 f2 f3 g1 g2 g3)))) := by
    refine O.le_trans _ _ _ (nn_add K O _ _ (TwistGap.sq0 K O (K.add f1 (K.neg g1))) (nn_add K O _ _ (TwistGap.sq0 K O (K.add f2 (K.neg g2))) (TwistGap.sq0 K O (K.add f3 (K.neg g3))))) (R2aAbs.leq K O _ _ ?_)
    have e : tw K = K.add (TwAng.sq3 K f1 f2 f3) (TwAng.sq3 K g1 g2 g3) := by rw [nf, ng]; rfl
    refine Eq.trans ?_ (congrArg (fun v => K.add v (K.neg (K.mul (tw K) (wd K K.one K.one K.one f1 f2 f3 g1 g2 g3)))) e.symm)
    unfold TwAng.sq3 wd tw
    lib_ring
  have A := nn_add K O _ _ (O.mul_nonneg _ _ (S1 f1 g1) (to_sub K O _ _ l1)) (nn_add K O _ _ (O.mul_nonneg _ _ (S1 f2 g2) (to_sub K O _ _ l2)) (O.mul_nonneg _ _ (S1 f3 g3) (to_sub K O _ _ l3)))
  have B1 := nn_add K O _ _ (O.mul_nonneg _ _ z1 (TwistGap.sq0 K O (K.add f1 (K.neg g1)))) (nn_add K O _ _ (O.mul_nonneg _ _ z2 (TwistGap.sq0 K O (K.add f2 (K.neg g2)))) (O.mul_nonneg _ _ z3 (TwistGap.sq0 K O (K.add f3 (K.neg g3)))))
  have B2 := nn_add K O _ _ (O.mul_nonneg _ _ z1 (TwistGap.sq0 K O (K.add f1 g1))) (nn_add K O _ _ (O.mul_nonneg _ _ z2 (TwistGap.sq0 K O (K.add f2 g2))) (O.mul_nonneg _ _ z3 (TwistGap.sq0 K O (K.add f3 g3))))
  have zz : K.mul (tw K) ζ = K.mul ζ (K.add (TwAng.sq3 K f1 f2 f3) (TwAng.sq3 K g1 g2 g3)) := by
    rw [nf, ng]
    unfold tw
    lib_ring
  have r1 : O.le K.zero (K.add (K.mul (tw K) ζ) (K.neg (K.mul (tw K) (K.add (wd K K.one K.one K.one f1 f2 f3 g1 g2 g3) (K.neg (wd K C1 C2 C3 f1 f2 f3 g1 g2 g3)))))) := by
    refine O.le_trans _ _ _ (nn_add K O _ _ A B1) (R2aAbs.leq K O _ _ ?_)
    rw [zz]
    unfold TwAng.sq3 wd tw
    lib_ring
  have r2 : O.le K.zero (K.add (K.mul (tw K) ζ) (K.mul (tw K) (K.add (wd K K.one K.one K.one f1 f2 f3 g1 g2 g3) (K.neg (wd K C1 C2 C3 f1 f2 f3 g1 g2 g3))))) := by
    refine O.le_trans _ _ _ (nn_add K O _ _ A B2) (R2aAbs.leq K O _ _ ?_)
    rw [zz]
    unfold TwAng.sq3 wd tw
    lib_ring
  revert p2 m2 r1 r2
  generalize wd K K.one K.one K.one f1 f2 f3 g1 g2 g3 = v
  generalize wd K C1 C2 C3 f1 f2 f3 g1 g2 g3 = x
  intro p2 m2 r1 r2
  refine TwistDet.can K O (fo K) _ _ (of_cert K O _ _ _ (nn_add K O _ _ o1 t0) (by
    unfold fo tw
    lib_ring)) ?_
  refine of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ f0 (TwistGap.sq0 K O (K.add v (K.neg x)))) (nn_add K O _ _ (O.mul_nonneg _ _ r1 p2) (O.mul_nonneg _ _ r2 m2))) ?_
  unfold fo tw
  lib_ring

end TwReal
#print axioms TwReal.bk
#print axioms TwReal.one
#print axioms TwReal.low
#print axioms TwReal.ov1
#print axioms TwReal.ovl
#print axioms TwReal.loss

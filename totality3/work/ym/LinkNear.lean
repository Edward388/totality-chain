/-
  ym/LinkNear — T45, CL1-b3 (Band0, region of BandP, step 47m-15ei): **the condition near 1 of the one-link sum**.
  The lower bound of ym/LinkSum has a condition on every point c of the one-link grid.  Here it follows from one number τ with 6 τ ≤ 1:
    num      the inequality in numbers: 1 ≤ (1 + 30 τ²) z (1 + a)(1 + b)(1 + c) for z = 1 − a₀ − a − b − c with a, b, c ≤ τ and a₀ ≤ 3 τ²
    cw, uw   the real parts: 1 − re c ≤ 2 τ and 1 − re u ≤ 3 τ
    hz       **the condition, when the squares of the coordinates of the grid and of the link u are ≤ τ and re u ≥ 0**
  BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.CellSum

namespace LinkNear

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open TwistGap (H4 V3 qm qc qn)
open WedgeLoss (hf)
open LinkMass (hh1)
open BmpMean (zf hf0)
open LinkPeak (sq qa on qa_0 q4)
open PeakSum (pt)
open CellSum (cp cg c_un sv_i nn3)

theorem mn {a b : Q} (h : ratO.le ratR.zero a) (k : ratO.le ratR.zero b) : ratO.le ratR.zero (ratR.mul a b) := ratO.mul_nonneg _ _ h k
theorem an {a b : Q} (h : ratO.le ratR.zero a) (k : ratO.le ratR.zero b) : ratO.le ratR.zero (ratR.add a b) := nn_add ratR ratO _ _ h k
theorem sb {a b : Q} (h : ratO.le a b) : ratO.le ratR.zero (ratR.add b (ratR.neg a)) := to_sub ratR ratO _ _ h

def n2 : Q := ratR.add ratR.one ratR.one
def n3 : Q := ratR.add n2 ratR.one
def n6 : Q := ratR.add n3 n3
def n15 : Q := ratR.add n6 (ratR.add n6 n3)
def n30 : Q := ratR.add n15 n15

/-- **the inequality in numbers** -/
theorem num (a b c a0 τ : Q) (ha : ratO.le ratR.zero a) (hb : ratO.le ratR.zero b) (hc : ratO.le ratR.zero c) (h0 : ratO.le ratR.zero a0) (a1 : ratO.le a τ) (b1 : ratO.le b τ) (c1 : ratO.le c τ)
    (h1 : ratO.le a0 (ratR.mul n3 (ratR.mul τ τ))) (h6 : ratO.le (ratR.mul n6 τ) ratR.one) (z : Q) (hz : on z = ratR.add a0 (ratR.add (ratR.add a b) c)) :
    ratO.le ratR.one (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.mul n30 (ratR.mul τ τ))) z) (ratR.mul (ratR.mul (ratR.add ratR.one a) (ratR.add ratR.one b)) (ratR.add ratR.one c))) := by
  have o1 : ratO.le ratR.zero ratR.one := RootLow.o1
  have t0 := ratO.le_trans _ _ _ ha a1
  have p0 := mn t0 t0
  have s0 := an (an ha hb) hc
  have ez : z = ratR.add ratR.one (ratR.neg (ratR.add a0 (ratR.add (ratR.add a b) c))) := by
    rw [← hz]
    unfold on
    lib_ring
  -- s ≤ 3 τ
  have s3 := an (an (sb a1) (sb b1)) (sb c1)
  have s3' : ratO.le ratR.zero (ratR.add (ratR.mul n3 τ) (ratR.neg (ratR.add (ratR.add a b) c))) := ratO.le_trans _ _ _ s3 (R2aAbs.leq ratR ratO _ _ (by
    unfold n3 n2
    lib_ring))
  -- the product is at least 1 + s
  have r0 := an (an (an (mn ha hb) (mn hb hc)) (mn hc ha)) (mn (mn ha hb) hc)
  have er : ratR.mul (ratR.mul (ratR.add ratR.one a) (ratR.add ratR.one b)) (ratR.add ratR.one c) =
      ratR.add (ratR.add ratR.one (ratR.add (ratR.add a b) c)) (ratR.add (ratR.add (ratR.add (ratR.mul a b) (ratR.mul b c)) (ratR.mul c a)) (ratR.mul (ratR.mul a b) c)) := by lib_ring
  rw [er]
  generalize ratR.add (ratR.add (ratR.add (ratR.mul a b) (ratR.mul b c)) (ratR.mul c a)) (ratR.mul (ratR.mul a b) c) = r at r0 ⊢
  generalize ratR.add (ratR.add a b) c = s at s0 s3' ez ⊢
  have h1' := sb h1
  have h6' := sb h6
  -- 1 − 3 τ ≥ 0 and so 1 − s ≥ 0
  have u1 : ratO.le ratR.zero (ratR.add ratR.one (ratR.neg s)) := ratO.le_trans _ _ _ (an (an h6' (mn (an o1 (an o1 o1)) t0)) s3') (R2aAbs.leq ratR ratO _ _ (by
    unfold n6 n3 n2
    lib_ring))
  -- z ≥ 0: 1 − 3 τ² − 3 τ = (1 − 6 τ)(1 + τ)/2 + … written without a half by doubling is avoided: use τ² ≤ τ
  have v1 : ratO.le ratR.zero (ratR.add τ (ratR.neg (ratR.mul n6 (ratR.mul τ τ)))) := ratO.le_trans _ _ _ (mn t0 h6') (R2aAbs.leq ratR ratO _ _ (by lib_ring))
  have z0 : ratO.le ratR.zero z := by
    rw [ez]
    refine ratO.le_trans _ _ _ (an (an (an h6' v1) (an h1' s3')) (an (an t0 t0) (mn (an o1 (an o1 o1)) p0))) (R2aAbs.leq ratR ratO _ _ ?_)
    unfold n6 n3 n2
    lib_ring
  -- z (1 + s) ≥ 1 − 15 τ²
  have w1 : ratO.le ratR.zero (ratR.add (ratR.mul z (ratR.add ratR.one s)) (ratR.neg (ratR.add ratR.one (ratR.neg (ratR.mul n15 (ratR.mul τ τ)))))) := by
    have x1 := mn h1' (an o1 s0)
    have x2 := mn (mn (an o1 (an o1 o1)) p0) u1
    have x3 := mn s3' (an (mn (an o1 (an o1 o1)) t0) s0)
    rw [ez]
    refine ratO.le_trans _ _ _ (an (an x1 x2) x3) (R2aAbs.leq ratR ratO _ _ ?_)
    unfold n15 n6 n3 n2
    lib_ring
  -- (1 + 30 τ²)(1 − 15 τ²) ≥ 1
  have g0 : ratO.le ratR.zero (ratR.add ratR.one (ratR.mul n30 (ratR.mul τ τ))) := an o1 (mn (by
    unfold n30 n15 n6 n3 n2
    exact an (an (an (an (an o1 o1) o1) (an (an o1 o1) o1)) (an (an (an (an o1 o1) o1) (an (an o1 o1) o1)) (an (an o1 o1) o1))) (an (an (an (an o1 o1) o1) (an (an o1 o1) o1)) (an (an (an (an o1 o1) o1) (an (an o1 o1) o1)) (an (an o1 o1) o1)))) p0)
  have p1 : ratO.le ratR.zero (ratR.add ratR.one (ratR.neg (ratR.mul n30 (ratR.mul τ τ)))) := by
    refine ratO.le_trans _ _ _ (an (an h6' t0) (mn (an (an o1 o1) (an (an o1 o1) o1)) v1)) (R2aAbs.leq ratR ratO _ _ ?_)
    unfold n30 n15 n6 n3 n2
    lib_ring
  have p2 := mn (mn (by
    unfold n15 n6 n3 n2
    exact an (an (an (an o1 o1) o1) (an (an o1 o1) o1)) (an (an (an (an o1 o1) o1) (an (an o1 o1) o1)) (an (an o1 o1) o1)) : ratO.le ratR.zero n15) p0) p1
  refine of_cert ratR ratO _ _ _ (an (an (mn (mn g0 z0) r0) (mn g0 w1)) p2) ?_
  generalize ratR.mul τ τ = p
  unfold n30
  generalize n15 = f
  lib_ring

/-! ## the real parts -/

/-- the real part of a point of the grid -/
theorem cw (v : V3 Q) (τ : Q) (hn : ratO.le (TwistGap.nr ratR v) τ) :
    ratO.le ratR.zero (on (CayLink.cy ratR v (invQ (CayLink.sv ratR v))).w) ∧ ratO.le (on (CayLink.cy ratR v (invQ (CayLink.sv ratR v))).w) (ratR.add τ τ) := by
  have hi := sv_i v
  have i0 := LinkSum.inv_nn _ _ hi (BoxLow.sv_pos _).1
  have n0 := TwistGap.nr0 ratR ratO v
  unfold CayLink.sv at hi
  unfold CayLink.cy
  change ratO.le ratR.zero (on (ratR.mul (invQ (CayLink.sv ratR v)) (ratR.add ratR.one (ratR.neg (TwistGap.nr ratR v))))) ∧ ratO.le (on (ratR.mul (invQ (CayLink.sv ratR v)) (ratR.add ratR.one (ratR.neg (TwistGap.nr ratR v))))) _
  unfold CayLink.sv at i0 ⊢
  generalize invQ (ratR.add ratR.one (TwistGap.nr ratR v)) = i at hi i0 ⊢
  generalize TwistGap.nr ratR v = n at hi hn n0 ⊢
  have e : on (ratR.mul i (ratR.add ratR.one (ratR.neg n))) = ratR.add (ratR.mul n i) (ratR.mul n i) := by
    unfold on
    refine Eq.trans (b := ratR.add (ratR.mul (ratR.add ratR.one n) i) (ratR.neg (ratR.mul i (ratR.add ratR.one (ratR.neg n))))) (by rw [hi]) ?_
    lib_ring
  have m0 := mn n0 i0
  have m1 : ratO.le (ratR.mul n i) τ := by
    refine ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ (mn n0 m0) ?_) hn
    refine Eq.trans (b := ratR.add (ratR.mul n (ratR.mul (ratR.add ratR.one n) i)) (ratR.neg (ratR.mul n i))) (by rw [hi, ratR.mul_comm n ratR.one, ratR.one_mul]) ?_
    lib_ring
  rw [e]
  exact ⟨an m0 m0, PeakSum.ad2 m1 m1⟩

/-- the real part of a link with small coordinates -/
theorem uw (u : H4 Q) (hu : qn ratR u = ratR.one) (w0 : ratO.le ratR.zero u.w) (τ : Q) (h1 : ratO.le (ratR.mul u.v.x u.v.x) τ) (h2 : ratO.le (ratR.mul u.v.y u.v.y) τ) (h3 : ratO.le (ratR.mul u.v.z u.v.z) τ) :
    ratO.le ratR.zero (on u.w) ∧ ratO.le (on u.w) (ratR.mul n3 τ) := by
  have r := sb (BmpMean.re_1 u hu)
  refine ⟨r, ?_⟩
  rw [LinkPeak.qn_e] at hu
  have t := an (an (an (sb h1) (sb h2)) (sb h3)) (mn w0 r)
  refine of_cert ratR ratO _ _ _ t ?_
  unfold on n3 n2
  generalize u.w = a at hu ⊢
  generalize ratR.mul u.v.x u.v.x = x at hu ⊢
  generalize ratR.mul u.v.y u.v.y = y at hu ⊢
  generalize ratR.mul u.v.z u.v.z = z at hu ⊢
  refine Eq.trans (b := ratR.add (ratR.mul (ratR.add (ratR.add ratR.one ratR.one) ratR.one) τ) (ratR.neg (ratR.add (ratR.add (ratR.mul a a) (ratR.add (ratR.add x y) z)) (ratR.neg a)))) (by rw [hu]) ?_
  lib_ring

/-- a quarter of the square of a difference -/
theorem qd (a b τ : Q) (ha : ratO.le (ratR.mul a a) τ) (hb : ratO.le (ratR.mul b b) τ) : ratO.le (qa a b) τ := by
  have q0 := mn hf0 hf0
  have t := mn q0 (an (an (an (sb ha) (sb ha)) (an (sb hb) (sb hb))) (SphPos.sq0 (ratR.add a b)))
  refine of_cert ratR ratO _ _ _ t ?_
  refine Eq.trans (b := ratR.add (ratR.mul (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.mul (ratR.mul hf hf) τ)) (ratR.neg (qa a b))) (by rw [q4]) ?_
  unfold qa sq
  generalize hf = h
  lib_ring

/-- the coordinate of a point of the grid -/
theorem cj (X n i τ : Q) (n0 : ratO.le ratR.zero n) (i0 : ratO.le ratR.zero i) (hi : ratR.mul (ratR.add ratR.one n) i = ratR.one) (hX : ratO.le (ratR.mul X X) τ) :
    ratO.le (ratR.mul (ratR.mul (ratR.add i i) (ratR.mul hf X)) (ratR.mul (ratR.add i i) (ratR.mul hf X))) τ := by
  have e : ratR.mul (ratR.add i i) (ratR.mul hf X) = ratR.mul i X := by
    refine Eq.trans (b := ratR.mul (ratR.add hf hf) (ratR.mul i X)) (by
      generalize hf = z
      lib_ring) ?_
    rw [hh1, ratR.one_mul]
  have i1 : ratO.le i ratR.one := of_cert ratR ratO _ _ _ (mn n0 i0) (by
    refine Eq.trans (b := ratR.add (ratR.mul (ratR.add ratR.one n) i) (ratR.neg i)) (by rw [hi]) ?_
    lib_ring)
  rw [e]
  refine ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ (mn (mn (sb i1) (an RootLow.o1 i0)) (SphPos.sq0 X)) (by lib_ring)) hX

/-- **the condition of the lower bound** -/
theorem hz (h e τ : Q) (G : Nat) (hT : ∀ x, x < G → ratO.le (ratR.mul (pt h e x) (pt h e x)) τ) (h6 : ratO.le (ratR.mul n6 τ) ratR.one) (u : H4 Q) (hu : qn ratR u = ratR.one) (w0 : ratO.le ratR.zero u.w)
    (h1 : ratO.le (ratR.mul u.v.x u.v.x) τ) (h2 : ratO.le (ratR.mul u.v.y u.v.y) τ) (h3 : ratO.le (ratR.mul u.v.z u.v.z) τ) (x y z : Nat) (hx : x < G) (hy : y < G) (hz : z < G) :
    ratO.le ratR.one (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.mul n30 (ratR.mul τ τ))) (zf (qm ratR (qc ratR (cg h e x y z)) u).w))
      (ratR.mul (ratR.mul (ratR.add ratR.one (qa (cg h e x y z).v.x u.v.x)) (ratR.add ratR.one (qa (cg h e x y z).v.y u.v.y))) (ratR.add ratR.one (qa (cg h e x y z).v.z u.v.z)))) := by
  have t0 := ratO.le_trans _ _ _ (SphPos.sq0 _) h1
  have hi := sv_i ⟨ratR.mul hf (pt h e x), ratR.mul hf (pt h e y), ratR.mul hf (pt h e z)⟩
  have i0 := LinkSum.inv_nn _ _ hi (BoxLow.sv_pos _).1
  have n0 := TwistGap.nr0 ratR ratO ⟨ratR.mul hf (pt h e x), ratR.mul hf (pt h e y), ratR.mul hf (pt h e z)⟩
  have c1 : ratO.le (ratR.mul (cg h e x y z).v.x (cg h e x y z).v.x) τ := cj _ _ _ τ n0 i0 hi (hT x hx)
  have c2 : ratO.le (ratR.mul (cg h e x y z).v.y (cg h e x y z).v.y) τ := cj _ _ _ τ n0 i0 hi (hT y hy)
  have c3 : ratO.le (ratR.mul (cg h e x y z).v.z (cg h e x y z).v.z) τ := cj _ _ _ τ n0 i0 hi (hT z hz)
  obtain ⟨a1, a2⟩ := cw ⟨ratR.mul hf (pt h e x), ratR.mul hf (pt h e y), ratR.mul hf (pt h e z)⟩ τ (nn3 _ _ _ τ (hT x hx) (hT y hy) (hT z hz))
  obtain ⟨b1, b2⟩ := uw u hu w0 τ h1 h2 h3
  change ratO.le ratR.zero (on (cg h e x y z).w) at a1
  change ratO.le (on (cg h e x y z).w) _ at a2
  refine num _ _ _ (qa (cg h e x y z).w u.w) τ (qa_0 _ _) (qa_0 _ _) (qa_0 _ _) (qa_0 _ _) (qd _ _ τ c1 h1) (qd _ _ τ c2 h2) (qd _ _ τ c3 h3) ?_ h6 _ (LinkPeak.dist _ u (c_un h e x y z) hu)
  generalize (cg h e x y z).w = a at a1 a2 ⊢
  generalize u.w = b at b1 b2 ⊢
  -- (3 τ − D)(3 τ + D) ≥ 0 for D = a − b
  have d1 := an b1 (an (sb a2) t0)
  have d2 := an a1 (sb b2)
  have q0 := mn hf0 hf0
  have t := mn q0 (an (mn d1 d2) (mn (an (an RootLow.o1 RootLow.o1) RootLow.o1) (mn t0 t0)))
  refine of_cert ratR ratO _ _ _ t ?_
  refine Eq.trans (b := ratR.add (ratR.mul (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.mul (ratR.mul hf hf) (ratR.mul n3 (ratR.mul τ τ)))) (ratR.neg (qa a b))) (by rw [q4]) ?_
  unfold qa sq on n3 n2
  generalize hf = h
  lib_ring

end LinkNear
#print axioms LinkNear.mn
#print axioms LinkNear.an
#print axioms LinkNear.sb
#print axioms LinkNear.num
#print axioms LinkNear.cw
#print axioms LinkNear.uw
#print axioms LinkNear.qd
#print axioms LinkNear.cj
#print axioms LinkNear.hz

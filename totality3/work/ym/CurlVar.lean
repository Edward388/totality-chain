/-
  ym/CurlVar — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l12a): the covariant curl is the first variation of the plaquette, and it is orthogonal to the plaquette
  on the infinitesimal gauge transformations.
  P = U₁ U₂ U₃* U₄*; the links move as U ↦ (1 + y) U with y a vector (a quaternion of real part 0), and R(q) v = q v q*.
    rv_mul, swp   R(a b) = R(a) R(b), and q y = (R(q) y) q for a unit quaternion q
    var      **the first order term of P is (B y) P with B y = y₁ + R(U₁) y₂ − R(U₁ U₂ U₃*) y₃ − R(P) y₄**, the rows of ym/CurlOp
    gauge    **for y_l = φ(start) − R(U_l) φ(end) it is B y = φ₀ − R(P) φ₀**; so B d_U is the curvature
    orth     **Im P · (φ₀ − R(P) φ₀) = 0**
    free     so the first variation of Re P is 0 for these y: the gradient of the action has covariant divergence 0, one plaquette at a time
  The sum over the plaquettes of the box is not written here.  BandPlaq.PlaqB, Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.CurlOp
import ym.SliceGp
import ym.TorusComb

namespace CurlVar

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open TwistGap SheetSum CurlOp
open RectStokes (qm_assoc qc_qm qn_qc inv_r qm_one)

/-- the quaternion of a vector -/
def pv (y : V3 Q) : H4 Q := ⟨ratR.zero, y⟩

theorem v3_ext (a b : V3 Q) (h1 : a.x = b.x) (h2 : a.y = b.y) (h3 : a.z = b.z) : a = b := by
  cases a with | mk a1 a2 a3 =>
  cases b with | mk b1 b2 b3 =>
  dsimp only at h1 h2 h3
  rw [h1, h2, h3]

theorem pv_rv (q : H4 Q) (y : V3 Q) : pv (rv q y) = qm ratR (qm ratR q (pv y)) (qc ratR q) := by
  cases q with | mk q0 qv =>
  cases qv with | mk q1 q2 q3 =>
  cases y with | mk a b c =>
  apply h4_ext
  · dsimp only [pv, rv, qm, qc, dot, cr, ad, sc, ng]
    lib_ring
  · rfl
  · rfl
  · rfl

theorem rv_mul (a b : H4 Q) (y : V3 Q) : rv (qm ratR a b) y = rv a (rv b y) := by
  have k : pv (rv (qm ratR a b) y) = pv (rv a (rv b y)) := by
    rw [pv_rv, pv_rv, pv_rv, qc_qm]
    repeat rw [qm_assoc]
  have k2 : (pv (rv (qm ratR a b) y)).v = (pv (rv a (rv b y))).v := congrArg (fun h : H4 Q => h.v) k
  exact k2

theorem lq (q : H4 Q) (h : qn ratR q = ratR.one) : qm ratR (qc ratR q) q = qo ratR := by
  have k := inv_r ratR (qc ratR q) ((qn_qc ratR q).trans h)
  rw [TorusComb.qcc] at k
  exact k

/-- **a unit quaternion moved past a vector** -/
theorem swp (q : H4 Q) (h : qn ratR q = ratR.one) (y : V3 Q) : qm ratR q (pv y) = qm ratR (pv (rv q y)) q := by
  rw [pv_rv, qm_assoc, lq q h, qm_one]

/-! ## linearity -/

theorem rv_ad (q : H4 Q) (u v : V3 Q) : rv q (ad ratR u v) = ad ratR (rv q u) (rv q v) := by
  cases q with | mk q0 qv =>
  cases qv with | mk q1 q2 q3 =>
  cases u with | mk a b c =>
  cases v with | mk a' b' c' =>
  apply v3_ext <;>
  · dsimp only [rv, qm, qc, dot, cr, ad, sc, ng]
    lib_ring

theorem rv_ng (q : H4 Q) (u : V3 Q) : rv q (ng ratR u) = ng ratR (rv q u) := by
  cases q with | mk q0 qv =>
  cases qv with | mk q1 q2 q3 =>
  cases u with | mk a b c =>
  apply v3_ext <;>
  · dsimp only [rv, qm, qc, dot, cr, ad, sc, ng]
    lib_ring

theorem qa_l (a b c : H4 Q) : qm ratR (qa ratR a b) c = qa ratR (qm ratR a c) (qm ratR b c) := by
  cases a with | mk a0 av =>
  cases av with | mk a1 a2 a3 =>
  cases b with | mk b0 bv =>
  cases bv with | mk b1 b2 b3 =>
  cases c with | mk c0 cv =>
  cases cv with | mk c1 c2 c3 =>
  apply h4_ext <;>
  · dsimp only [qm, qa, dot, cr, ad, sc]
    lib_ring

theorem pv_ad (u v : V3 Q) : pv (ad ratR u v) = qa ratR (pv u) (pv v) := by
  apply h4_ext
  · show ratR.zero = ratR.add ratR.zero ratR.zero
    lib_ring
  · rfl
  · rfl
  · rfl

/-! ## the plaquette -/

section
variable (a b c d : H4 Q)

/-- the plaquette, and the word before the last link -/
def W3 : H4 Q := qm ratR (qm ratR a b) (qc ratR c)
def Pq : H4 Q := qm ratR (W3 a b c) (qc ratR d)

/-- **the covariant curl** -/
def Bc (y1 y2 y3 y4 : V3 Q) : V3 Q :=
  ad ratR (ad ratR (ad ratR y1 (rv a y2)) (ng ratR (rv (W3 a b c) y3))) (ng ratR (rv (Pq a b c d) y4))

/-- the first order term: each link in turn is replaced by y U, its inverse by U* (− y) -/
def D1 (y1 y2 y3 y4 : V3 Q) : H4 Q :=
  qa ratR (qa ratR (qa ratR (qm ratR (pv y1) (Pq a b c d)) (qm ratR (qm ratR (qm ratR a (qm ratR (pv y2) b)) (qc ratR c)) (qc ratR d)))
    (qm ratR (qm ratR (qm ratR a b) (qm ratR (qc ratR c) (pv (ng ratR y3)))) (qc ratR d))) (qm ratR (W3 a b c) (qm ratR (qc ratR d) (pv (ng ratR y4))))

theorem un2 (p q : H4 Q) (hp : qn ratR p = ratR.one) (hq : qn ratR q = ratR.one) : qn ratR (qm ratR p q) = ratR.one := by
  rw [qn_mul, hp, hq]
  exact ratR.one_mul _

variable (ha : qn ratR a = ratR.one) (hb : qn ratR b = ratR.one) (hc : qn ratR c = ratR.one) (hd : qn ratR d = ratR.one)

include ha hb hc in
theorem uW : qn ratR (W3 a b c) = ratR.one := un2 _ _ (un2 _ _ ha hb) ((qn_qc ratR c).trans hc)
include ha hb hc hd in
theorem uP : qn ratR (Pq a b c d) = ratR.one := un2 _ _ (uW a b c ha hb hc) ((qn_qc ratR d).trans hd)

include ha hb hc hd in
/-- **the first variation** -/
theorem var (y1 y2 y3 y4 : V3 Q) : D1 a b c d y1 y2 y3 y4 = qm ratR (pv (Bc a b c d y1 y2 y3 y4)) (Pq a b c d) := by
  have t2 : qm ratR (qm ratR (qm ratR a (qm ratR (pv y2) b)) (qc ratR c)) (qc ratR d) = qm ratR (pv (rv a y2)) (Pq a b c d) := by
    rw [← qm_assoc ratR a (pv y2) b, swp a ha]
    unfold Pq W3
    repeat rw [qm_assoc]
  have t3 : qm ratR (qm ratR (qm ratR a b) (qm ratR (qc ratR c) (pv (ng ratR y3)))) (qc ratR d) = qm ratR (pv (ng ratR (rv (W3 a b c) y3))) (Pq a b c d) := by
    rw [← qm_assoc ratR (qm ratR a b) (qc ratR c)]
    show qm ratR (qm ratR (W3 a b c) (pv (ng ratR y3))) (qc ratR d) = _
    rw [swp _ (uW a b c ha hb hc), rv_ng, qm_assoc]
    rfl
  have t4 : qm ratR (W3 a b c) (qm ratR (qc ratR d) (pv (ng ratR y4))) = qm ratR (pv (ng ratR (rv (Pq a b c d) y4))) (Pq a b c d) := by
    rw [← qm_assoc]
    show qm ratR (Pq a b c d) (pv (ng ratR y4)) = _
    rw [swp _ (uP a b c d ha hb hc hd), rv_ng]
  unfold D1 Bc
  rw [t2, t3, t4, pv_ad, pv_ad, pv_ad, qa_l, qa_l, qa_l]

theorem rv_o (v : V3 Q) : rv (qo ratR) v = v := by
  cases v with | mk x y z =>
  apply v3_ext <;>
  · dsimp only [rv, qo, qm, qc, dot, cr, ad, sc, ng]
    lib_ring

/-- the infinitesimal gauge transformation of a link from the site of φ to the site of ψ -/
def gd (u : H4 Q) (φ ψ : V3 Q) : V3 Q := ad ratR φ (ng ratR (rv u ψ))

include hc hd in
/-- **the curl of a gauge transformation is the curvature** -/
theorem gauge (f0 f1 f2 f3 : V3 Q) : Bc a b c d (gd a f0 f1) (gd b f1 f2) (gd c f3 f2) (gd d f0 f3) = ad ratR f0 (ng ratR (rv (Pq a b c d) f0)) := by
  have e1 : rv (W3 a b c) (rv c f2) = rv a (rv b f2) := by
    rw [← rv_mul, ← rv_mul]
    unfold W3
    rw [qm_assoc, lq c hc, qm_one]
  have e2 : rv (Pq a b c d) (rv d f3) = rv (W3 a b c) f3 := by
    rw [← rv_mul]
    unfold Pq
    rw [qm_assoc, lq d hd, qm_one]
  unfold Bc gd
  rw [rv_ad, rv_ad, rv_ad, rv_ng, rv_ng, rv_ng, e1, e2]
  generalize rv a f1 = u1
  generalize rv a (rv b f2) = u2
  generalize rv (W3 a b c) f3 = u3
  generalize rv (Pq a b c d) f0 = u4
  cases f0 with | mk x0 y0 z0 =>
  cases u1 with | mk x1 y1 z1 =>
  cases u2 with | mk x2 y2 z2 =>
  cases u3 with | mk x3 y3 z3 =>
  cases u4 with | mk x4 y4 z4 =>
  apply v3_ext <;>
  · dsimp only [ad, ng]
    lib_ring
end

/-- **the rotation by P keeps the vector part of P** -/
theorem orth (p : H4 Q) (h : qn ratR p = ratR.one) (f : V3 Q) : dot ratR p.v (ad ratR f (ng ratR (rv p f))) = ratR.zero := by
  have k : dot ratR p.v (ad ratR f (ng ratR (rv p f))) = ratR.mul (dot ratR p.v f) (ratR.add ratR.one (ratR.neg (qn ratR p))) := by
    cases p with | mk p0 pw =>
    cases pw with | mk p1 p2 p3 =>
    cases f with | mk x y z =>
    dsimp only [rv, qm, qc, qn, nr, dot, cr, ad, sc, ng]
    lib_ring
  rw [k, h]
  generalize dot ratR p.v f = s
  lib_ring

/-- the real part of the first order term -/
theorem re_v (v : V3 Q) (p : H4 Q) : (qm ratR (pv v) p).w = ratR.neg (dot ratR p.v v) := by
  cases p with | mk p0 pw =>
  cases pw with | mk p1 p2 p3 =>
  cases v with | mk x y z =>
  dsimp only [pv, qm, dot]
  lib_ring

/-- **the action does not change to first order under the gauge transformations** -/
theorem free (a b c d : H4 Q) (ha : qn ratR a = ratR.one) (hb : qn ratR b = ratR.one) (hc : qn ratR c = ratR.one) (hd : qn ratR d = ratR.one) (f0 f1 f2 f3 : V3 Q) :
    (D1 a b c d (gd a f0 f1) (gd b f1 f2) (gd c f3 f2) (gd d f0 f3)).w = ratR.zero := by
  rw [var a b c d ha hb hc hd, gauge a b c d hc hd, re_v, orth _ (uP a b c d ha hb hc hd)]
  lib_ring

end CurlVar
#print axioms CurlVar.v3_ext
#print axioms CurlVar.pv_rv
#print axioms CurlVar.rv_mul
#print axioms CurlVar.lq
#print axioms CurlVar.swp
#print axioms CurlVar.rv_ad
#print axioms CurlVar.rv_ng
#print axioms CurlVar.qa_l
#print axioms CurlVar.pv_ad
#print axioms CurlVar.un2
#print axioms CurlVar.uW
#print axioms CurlVar.uP
#print axioms CurlVar.var
#print axioms CurlVar.rv_o
#print axioms CurlVar.gauge
#print axioms CurlVar.orth
#print axioms CurlVar.re_v
#print axioms CurlVar.free

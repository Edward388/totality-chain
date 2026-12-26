/-
  ns/TriadPt.lean — T37 goal G795cnB2-S3b (the pointwise bound of one triad term, square root free): for the triad
  term tri q a b c = Re[i (q . a)(b . c)] of ns/Triad, taken at c = conj w,
      (tri q a b (conj w))^2 <= |q|^2 |a|^2 |b|^2 |w|^2,
  from the real Lagrange identity in three variables (cs3: (sum x^2)(sum y^2) - (sum x y)^2 is a sum of three squares),
  its complex form (ccs3: (sum |b|^2)(sum |c|^2) - |sum b_i c_i|^2 = sum_{i<j} |b_i c_j - b_j c_i|^2 when the second
  vector is conjugated), and |Re(i Z W)|^2 <= |Z|^2 |W|^2. Hence every summand term R u k p of ns/TriVdot.nonlin_dot
  satisfies term^2 <= |k - p|^2 |u_p|^2 |u_(k-p)|^2 |u_k|^2: the input of the weighted Cauchy-Schwarz ns/WCSq.
    cs3, ccs3     the Lagrange identities
    prod_le       X >= |Z|^2, Y >= |W|^2 give X Y >= (Re(i Z W))^2
    pt_atoms      the bound over coordinates
    tri_sq        the bound for tri
    term_sq       the bound for the summand of nonlin_dot
  Lean 4 core plus ns/TriVdot, ns/ProjBd, ns/StretchSq. Proofs by hand.
-/
import ns.TriVdot
import ns.ProjBd
import ns.StretchSq

namespace TriadPt
open LibRat LibRing GalerkinQ FlatV Triad TriVdot

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **Real Lagrange identity in three variables.** -/
theorem cs3 (x1 x2 x3 y1 y2 y3 : Q) :
    A (M (A (A (M x1 x1) (M x2 x2)) (M x3 x3)) (A (A (M y1 y1) (M y2 y2)) (M y3 y3)))
      (N (M (A (A (M x1 y1) (M x2 y2)) (M x3 y3)) (A (A (M x1 y1) (M x2 y2)) (M x3 y3))))
    = A (A (M (A (M x1 y2) (N (M x2 y1))) (A (M x1 y2) (N (M x2 y1))))
        (M (A (M x1 y3) (N (M x3 y1))) (A (M x1 y3) (N (M x3 y1)))))
        (M (A (M x2 y3) (N (M x3 y2))) (A (M x2 y3) (N (M x3 y2)))) := by
  lib_ring

theorem cs3_nn (x1 x2 x3 y1 y2 y3 : Q) :
    ratPos.nn (A (M (A (A (M x1 x1) (M x2 x2)) (M x3 x3)) (A (A (M y1 y1) (M y2 y2)) (M y3 y3)))
      (N (M (A (A (M x1 y1) (M x2 y2)) (M x3 y3)) (A (A (M x1 y1) (M x2 y2)) (M x3 y3))))) := by
  rw [cs3]
  exact ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)) (ratPos.nn_sq _)

/-- The real part of b_i c_j - b_j c_i. -/
def dre (bir bii bjr bji cir cii cjr cji : Q) : Q :=
  A (A (M bir cjr) (N (M bii cji))) (N (A (M bjr cir) (N (M bji cii))))

/-- The imaginary part of b_i c_j - b_j c_i. -/
def dim (bir bii bjr bji cir cii cjr cji : Q) : Q :=
  A (A (M bir cji) (M bii cjr)) (N (A (M bjr cii) (M bji cir)))

/-- The squared modulus of b_i c_j - b_j c_i. -/
def dsq (bir bii bjr bji cir cii cjr cji : Q) : Q :=
  A (M (dre bir bii bjr bji cir cii cjr cji) (dre bir bii bjr bji cir cii cjr cji))
    (M (dim bir bii bjr bji cir cii cjr cji) (dim bir bii bjr bji cir cii cjr cji))

/-- **Complex Lagrange identity in three variables, second vector conjugated.** -/
theorem ccs3 (b1r b1i b2r b2i b3r b3i c1r c1i c2r c2i c3r c3i : Q) :
    A (M (A (A (A (M b1r b1r) (M b1i b1i)) (A (M b2r b2r) (M b2i b2i))) (A (M b3r b3r) (M b3i b3i)))
        (A (A (A (M c1r c1r) (M c1i c1i)) (A (M c2r c2r) (M c2i c2i))) (A (M c3r c3r) (M c3i c3i))))
      (N (A (M (A (A (A (M b1r c1r) (N (M b1i (N c1i)))) (A (M b2r c2r) (N (M b2i (N c2i)))))
                  (A (M b3r c3r) (N (M b3i (N c3i)))))
               (A (A (A (M b1r c1r) (N (M b1i (N c1i)))) (A (M b2r c2r) (N (M b2i (N c2i)))))
                  (A (M b3r c3r) (N (M b3i (N c3i))))))
            (M (A (A (A (M b1r (N c1i)) (M b1i c1r)) (A (M b2r (N c2i)) (M b2i c2r))) (A (M b3r (N c3i)) (M b3i c3r)))
               (A (A (A (M b1r (N c1i)) (M b1i c1r)) (A (M b2r (N c2i)) (M b2i c2r))) (A (M b3r (N c3i)) (M b3i c3r))))))
    = A (A (dsq b1r b1i b2r b2i c1r c1i c2r c2i) (dsq b1r b1i b3r b3i c1r c1i c3r c3i))
        (dsq b2r b2i b3r b3i c2r c2i c3r c3i) := by
  unfold dsq dre dim
  lib_ring

theorem dsq_nn (bir bii bjr bji cir cii cjr cji : Q) : ratPos.nn (dsq bir bii bjr bji cir cii cjr cji) :=
  ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)

/-- **X >= |Z|^2 and Y >= |W|^2 give X Y >= (Re(i Z W))^2.** -/
theorem prod_le (zr zi wr wi X Y : Q) (hY : ratPos.nn Y)
    (hX : ratPos.nn (A X (N (A (M zr zr) (M zi zi))))) (hW : ratPos.nn (A Y (N (A (M wr wr) (M wi wi))))) :
    ratPos.nn (A (M X Y) (N (M (A (M (N zi) wr) (N (M zr wi))) (A (M (N zi) wr) (N (M zr wi)))))) := by
  have e : A (M X Y) (N (M (A (M (N zi) wr) (N (M zr wi))) (A (M (N zi) wr) (N (M zr wi)))))
      = A (A (M (A X (N (A (M zr zr) (M zi zi)))) Y) (M (A (M zr zr) (M zi zi)) (A Y (N (A (M wr wr) (M wi wi))))))
          (M (A (M zr wr) (N (M zi wi))) (A (M zr wr) (N (M zi wi)))) := by
    lib_ring
  rw [e]
  exact ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hX hY)
    (ratPos.nn_mul _ _ (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)) hW)) (ratPos.nn_sq _)

/-- The vector norm in coordinates. -/
theorem vn_eq (a : V) : vnorm2 a = A (A (A (M a.x.re a.x.re) (M a.x.im a.x.im)) (A (M a.y.re a.y.re) (M a.y.im a.y.im)))
    (A (M a.z.re a.z.re) (M a.z.im a.z.im)) := rfl

/-- **The bound for tri at a conjugated last argument.** -/
theorem tri_sq (q : K3) (a b w : V) :
    ratPos.nn (A (M (M (k2 q) (vnorm2 a)) (M (vnorm2 b) (vnorm2 w)))
      (N (M (tri q a b (vconj w)) (tri q a b (vconj w))))) := by
  have eT : tri q a b (vconj w)
      = A (M (N (A (A (M (qI q.1) a.x.im) (M (qI q.2.1) a.y.im)) (M (qI q.2.2) a.z.im)))
             (A (A (A (M b.x.re w.x.re) (N (M b.x.im (N w.x.im)))) (A (M b.y.re w.y.re) (N (M b.y.im (N w.y.im)))))
                (A (M b.z.re w.z.re) (N (M b.z.im (N w.z.im))))))
          (N (M (A (A (M (qI q.1) a.x.re) (M (qI q.2.1) a.y.re)) (M (qI q.2.2) a.z.re))
             (A (A (A (M b.x.re (N w.x.im)) (M b.x.im w.x.re)) (A (M b.y.re (N w.y.im)) (M b.y.im w.y.re)))
                (A (M b.z.re (N w.z.im)) (M b.z.im w.z.re))))) := rfl
  rw [eT, ProjBd.k2_eq, vn_eq a, vn_eq b, vn_eq w]
  generalize qI q.1 = q1
  generalize qI q.2.1 = q2
  generalize qI q.2.2 = q3
  generalize a.x.re = a1r
  generalize a.x.im = a1i
  generalize a.y.re = a2r
  generalize a.y.im = a2i
  generalize a.z.re = a3r
  generalize a.z.im = a3i
  generalize b.x.re = b1r
  generalize b.x.im = b1i
  generalize b.y.re = b2r
  generalize b.y.im = b2i
  generalize b.z.re = b3r
  generalize b.z.im = b3i
  generalize w.x.re = c1r
  generalize w.x.im = c1i
  generalize w.y.re = c2r
  generalize w.y.im = c2i
  generalize w.z.re = c3r
  generalize w.z.im = c3i
  have hZ : ratPos.nn (A (M (A (A (M q1 q1) (M q2 q2)) (M q3 q3))
        (A (A (A (M a1r a1r) (M a1i a1i)) (A (M a2r a2r) (M a2i a2i))) (A (M a3r a3r) (M a3i a3i))))
      (N (A (M (A (A (M q1 a1r) (M q2 a2r)) (M q3 a3r)) (A (A (M q1 a1r) (M q2 a2r)) (M q3 a3r)))
            (M (A (A (M q1 a1i) (M q2 a2i)) (M q3 a3i)) (A (A (M q1 a1i) (M q2 a2i)) (M q3 a3i)))))) :=
    PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ (cs3_nn q1 q2 q3 a1r a2r a3r) (cs3_nn q1 q2 q3 a1i a2i a3i))
  have hW := ccs3 b1r b1i b2r b2i b3r b3i c1r c1i c2r c2i c3r c3i
  have hWn : ratPos.nn (A (M (A (A (A (M b1r b1r) (M b1i b1i)) (A (M b2r b2r) (M b2i b2i))) (A (M b3r b3r) (M b3i b3i)))
        (A (A (A (M c1r c1r) (M c1i c1i)) (A (M c2r c2r) (M c2i c2i))) (A (M c3r c3r) (M c3i c3i))))
      (N (A (M (A (A (A (M b1r c1r) (N (M b1i (N c1i)))) (A (M b2r c2r) (N (M b2i (N c2i)))))
                  (A (M b3r c3r) (N (M b3i (N c3i)))))
               (A (A (A (M b1r c1r) (N (M b1i (N c1i)))) (A (M b2r c2r) (N (M b2i (N c2i)))))
                  (A (M b3r c3r) (N (M b3i (N c3i))))))
            (M (A (A (A (M b1r (N c1i)) (M b1i c1r)) (A (M b2r (N c2i)) (M b2i c2r))) (A (M b3r (N c3i)) (M b3i c3r)))
               (A (A (A (M b1r (N c1i)) (M b1i c1r)) (A (M b2r (N c2i)) (M b2i c2r))) (A (M b3r (N c3i)) (M b3i c3r))))))) := by
    rw [hW]
    exact ratPos.nn_add _ _ (ratPos.nn_add _ _ (dsq_nn _ _ _ _ _ _ _ _) (dsq_nn _ _ _ _ _ _ _ _)) (dsq_nn _ _ _ _ _ _ _ _)
  have hY : ratPos.nn (M (A (A (A (M b1r b1r) (M b1i b1i)) (A (M b2r b2r) (M b2i b2i))) (A (M b3r b3r) (M b3i b3i)))
        (A (A (A (M c1r c1r) (M c1i c1i)) (A (M c2r c2r) (M c2i c2i))) (A (M c3r c3r) (M c3i c3i)))) :=
    ratPos.nn_mul _ _ (CNEnergyQ.vn_nn ⟨⟨b1r, b1i⟩, ⟨b2r, b2i⟩, ⟨b3r, b3i⟩⟩) (CNEnergyQ.vn_nn ⟨⟨c1r, c1i⟩, ⟨c2r, c2i⟩, ⟨c3r, c3i⟩⟩)
  exact prod_le _ _ _ _ _ _ hY hZ hWn

/-- **The summand of nonlin_dot: term^2 <= |k - p|^2 |u_p|^2 |u_(k-p)|^2 |u_k|^2.** -/
theorem term_sq (R : Nat) (u : K3 → V) (k p : K3) :
    ratPos.nn (A (M (M (k2 (ksub k p)) (vnorm2 (u p))) (M (vnorm2 (u (ksub k p))) (vnorm2 (u k))))
      (N (M (term R u k p) (term R u k p)))) := by
  unfold term
  cases inBox R (ksub k p) with
  | true => exact tri_sq (ksub k p) (u p) (u (ksub k p)) (u k)
  | false =>
    show ratPos.nn (A (M (M (k2 (ksub k p)) (vnorm2 (u p))) (M (vnorm2 (u (ksub k p))) (vnorm2 (u k))))
      (N (M ratR.zero ratR.zero)))
    have h0 := ratPos.nn_mul _ _ (ratPos.nn_mul _ _ (CNEnergyBox.k2_nn (ksub k p)) (CNEnergyQ.vn_nn (u p)))
      (ratPos.nn_mul _ _ (CNEnergyQ.vn_nn (u (ksub k p))) (CNEnergyQ.vn_nn (u k)))
    revert h0
    generalize k2 (ksub k p) = a
    generalize vnorm2 (u p) = b
    generalize vnorm2 (u (ksub k p)) = c
    generalize vnorm2 (u k) = d
    intro h0
    exact PpLip.nn_eq (by lib_ring) h0

end TriadPt

#print axioms TriadPt.cs3
#print axioms TriadPt.cs3_nn
#print axioms TriadPt.dre
#print axioms TriadPt.dim
#print axioms TriadPt.dsq
#print axioms TriadPt.ccs3
#print axioms TriadPt.dsq_nn
#print axioms TriadPt.prod_le
#print axioms TriadPt.vn_eq
#print axioms TriadPt.tri_sq
#print axioms TriadPt.term_sq

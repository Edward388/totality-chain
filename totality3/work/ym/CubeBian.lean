/-
  ym/CubeBian — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l14z1): the Bianchi identity of a cube of the lattice.
  A, B, C are the links 1, 2, 3 at a corner x; A2 the link 1 at x + 2, B13 the link 2 at x + 1 + 3, and so on.
    cube     **the product of the six plaquettes of the cube, the three far ones carried to x by A, B, C, is 1**
    lin      if q_1 ... q_n = 1 for unit quaternions with |q_i − 1| ≤ t_i, then |Σ Im q_i| ≤ Σ_(i < j) t_i t_j
    bian     **so (R(A) w23' − w23) − (R(B) w13' − w13) + (R(C) w12' − w12) is at most Σ_(i < j) t_i t_j in length**, w = Im of the plaquette, w' at the far side
  So the covariant exterior derivative of the curvature is of the second order in the curvature, for every configuration.  This is the term by which the covariant Laplacian of w differs from B g;
  the lattice sums are not treated here.  DefClos.FamB, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.DiaMag
import ym.CurlVar
import ym.TwoBg

namespace CubeBian

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec TwistGap SheetSum CurlVar
open CurlOp (rv)
open DiaMag (sqle)
open RectStokes (qs qm_assoc qc_qm qn_qc inv_r qm_one)

/-! ## the length of quaternions -/

/-- the sum and 1 − terms -/
def pl (a b : H4 Q) : H4 Q := ⟨ratR.add a.w b.w, ad ratR a.v b.v⟩
/-- q − 1 -/
def m1 (a : H4 Q) : H4 Q := ⟨ratR.add a.w (ratR.neg ratR.one), a.v⟩

theorem qn_nn (a : H4 Q) : ratO.le ratR.zero (qn ratR a) := by
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (SphPos.sq0 a.w) (SphPos.sq0 a.v.x)) (SphPos.sq0 a.v.y)) (SphPos.sq0 a.v.z)) ?_
  dsimp only [qn, nr, dot]
  lib_ring

/-- the triangle inequality -/
theorem tri4 (u v : H4 Q) (s t : Q) (s0 : ratO.le ratR.zero s) (t0 : ratO.le ratR.zero t) (hu : ratO.le (qn ratR u) (ratR.mul s s)) (hv : ratO.le (qn ratR v) (ratR.mul t t)) :
    ratO.le (qn ratR (pl u v)) (ratR.mul (ratR.add s t) (ratR.add s t)) := by
  have e1 : qn ratR (qm ratR (qc ratR u) v) = ratR.mul (qn ratR u) (qn ratR v) := by rw [SheetSum.qn_mul, qn_qc]
  have e2 : qn ratR (pl u v) = ratR.add (ratR.add (qn ratR u) (qn ratR v)) (ratR.add (qm ratR (qc ratR u) v).w (qm ratR (qc ratR u) v).w) := by
    cases u with | mk u0 uv =>
    cases uv with | mk u1 u2 u3 =>
    cases v with | mk v0 vv =>
    cases vv with | mk v1 v2 v3 =>
    dsimp only [pl, qn, qm, qc, nr, dot, cr, ad, sc, ng]
    lib_ring
  have a : ratO.le (ratR.mul (qm ratR (qc ratR u) v).w (qm ratR (qc ratR u) v).w) (ratR.mul (ratR.mul s t) (ratR.mul s t)) := by
    have b1 := ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ hu) (qn_nn v)
    have b2 := ratO.mul_nonneg _ _ (SphPos.sq0 s) (UVRec.to_sub ratR ratO _ _ hv)
    have b3 : ratO.le (ratR.mul (qm ratR (qc ratR u) v).w (qm ratR (qc ratR u) v).w) (qn ratR (qm ratR (qc ratR u) v)) := by
      generalize qm ratR (qc ratR u) v = q
      refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (SphPos.sq0 q.v.x) (SphPos.sq0 q.v.y)) (SphPos.sq0 q.v.z)) ?_
      dsimp only [qn, nr, dot]
      lib_ring
    rw [e1] at b3
    refine ratO.le_trans _ _ _ b3 (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ b1 b2) ?_)
    generalize qn ratR u = x
    generalize qn ratR v = y
    lib_ring
  have c := UVRec.to_sub ratR ratO _ _ (sqle _ _ (ratO.mul_nonneg _ _ s0 t0) a)
  rw [e2]
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (UVRec.to_sub ratR ratO _ _ hu) (UVRec.to_sub ratR ratO _ _ hv)) (nn_add ratR ratO _ _ c c)) ?_
  generalize qn ratR u = x
  generalize qn ratR v = y
  generalize (qm ratR (qc ratR u) v).w = z
  lib_ring

/-! ## products -/

/-- the product, the sum of q − 1, Σ t and Σ_(i < j) t_i t_j -/
def pr : List (H4 Q × Q) → H4 Q
  | [] => qo ratR
  | e :: l => qm ratR e.1 (pr l)
def su : List (H4 Q × Q) → H4 Q
  | [] => ⟨ratR.zero, ⟨ratR.zero, ratR.zero, ratR.zero⟩⟩
  | e :: l => pl (m1 e.1) (su l)
def st : List (H4 Q × Q) → Q
  | [] => ratR.zero
  | e :: l => ratR.add e.2 (st l)
def s2 : List (H4 Q × Q) → Q
  | [] => ratR.zero
  | e :: l => ratR.add (s2 l) (ratR.mul e.2 (st l))
/-- the hypotheses -/
def Hy : List (H4 Q × Q) → Prop
  | [] => True
  | e :: l => (qn ratR e.1 = ratR.one ∧ ratO.le ratR.zero e.2 ∧ ratO.le (qn ratR (m1 e.1)) (ratR.mul e.2 e.2)) ∧ Hy l

theorem st_nn : ∀ l, Hy l → ratO.le ratR.zero (st l)
  | [], _ => ratO.le_refl _
  | _ :: l, h => nn_add ratR ratO _ _ h.1.2.1 (st_nn l h.2)
theorem s2_nn : ∀ l, Hy l → ratO.le ratR.zero (s2 l)
  | [], _ => ratO.le_refl _
  | _ :: l, h => nn_add ratR ratO _ _ (s2_nn l h.2) (ratO.mul_nonneg _ _ h.1.2.1 (st_nn l h.2))

/-- the product is near 1 -/
theorem pr_1 : ∀ l, Hy l → ratO.le (qn ratR (m1 (pr l))) (ratR.mul (st l) (st l))
  | [], _ => R2aAbs.leq ratR ratO _ _ (by
      show qn ratR (m1 (qo ratR)) = ratR.mul ratR.zero ratR.zero
      dsimp only [qn, m1, qo, nr, dot]
      lib_ring)
  | e :: l, h => by
    have ih := pr_1 l h.2
    have a : ratO.le (qn ratR (qm ratR e.1 (m1 (pr l)))) (ratR.mul (st l) (st l)) := by
      rw [SheetSum.qn_mul, h.1.1, ratR.one_mul]
      exact ih
    have c := tri4 _ _ _ _ h.1.2.1 (st_nn l h.2) h.1.2.2 a
    have k : m1 (pr (e :: l)) = pl (m1 e.1) (qm ratR e.1 (m1 (pr l))) := by
      show m1 (qm ratR e.1 (pr l)) = _
      generalize pr l = q
      generalize e.1 = p
      cases p with | mk p0 pw =>
      cases pw with | mk p1 p2 p3 =>
      cases q with | mk q0 qv =>
      cases qv with | mk q1 q2 q3 =>
      apply h4_ext <;>
      · dsimp only [m1, pl, qm, dot, cr, ad, sc]
        lib_ring
    rw [k]
    exact c

/-- the second order term -/
def re (l : List (H4 Q × Q)) : H4 Q := pl (m1 (pr l)) (qs ratR (ratR.neg ratR.one) (su l))

/-- **the first order of a product** -/
theorem pr_2 : ∀ l, Hy l → ratO.le (qn ratR (re l)) (ratR.mul (s2 l) (s2 l))
  | [], _ => R2aAbs.leq ratR ratO _ _ (by
      show qn ratR (pl (m1 (qo ratR)) (qs ratR (ratR.neg ratR.one) ⟨ratR.zero, ⟨ratR.zero, ratR.zero, ratR.zero⟩⟩)) = ratR.mul ratR.zero ratR.zero
      dsimp only [qn, m1, pl, qs, qo, nr, dot, ad, sc]
      lib_ring)
  | e :: l, h => by
    have ih := pr_2 l h.2
    have p1 := pr_1 l h.2
    have a : ratO.le (qn ratR (qm ratR (m1 e.1) (m1 (pr l)))) (ratR.mul (ratR.mul e.2 (st l)) (ratR.mul e.2 (st l))) := by
      rw [SheetSum.qn_mul]
      refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ h.1.2.2) (qn_nn (m1 (pr l)))) (ratO.mul_nonneg _ _ (SphPos.sq0 e.2) (UVRec.to_sub ratR ratO _ _ p1))) ?_
      generalize qn ratR (m1 e.1) = x
      generalize qn ratR (m1 (pr l)) = y
      lib_ring
    have c := tri4 _ _ _ _ (s2_nn l h.2) (ratO.mul_nonneg _ _ h.1.2.1 (st_nn l h.2)) ih a
    have k : re (e :: l) = pl (re l) (qm ratR (m1 e.1) (m1 (pr l))) := by
      show pl (m1 (qm ratR e.1 (pr l))) (qs ratR (ratR.neg ratR.one) (pl (m1 e.1) (su l))) = pl (pl (m1 (pr l)) (qs ratR (ratR.neg ratR.one) (su l))) _
      generalize pr l = q
      generalize su l = r
      generalize e.1 = p
      cases p with | mk p0 pw =>
      cases pw with | mk p1 p2 p3 =>
      cases q with | mk q0 qv =>
      cases qv with | mk q1 q2 q3 =>
      cases r with | mk r0 rw' =>
      cases rw' with | mk r1 r2 r3 =>
      apply h4_ext <;>
      · dsimp only [m1, pl, qs, qm, dot, cr, ad, sc]
        lib_ring
    rw [k]
    exact c

/-- **a product equal to 1** -/
theorem lin (l : List (H4 Q × Q)) (h : Hy l) (e : pr l = qo ratR) : ratO.le (nr ratR (su l).v) (ratR.mul (s2 l) (s2 l)) := by
  refine ratO.le_trans _ _ _ ?_ (pr_2 l h)
  unfold re
  rw [e]
  generalize su l = r
  cases r with | mk r0 rw' =>
  cases rw' with | mk r1 r2 r3 =>
  refine of_cert ratR ratO _ _ _ (SphPos.sq0 r0) ?_
  dsimp only [qn, m1, pl, qs, qo, nr, dot, ad, sc]
  lib_ring

/-! ## the cube -/

/-- the plaquette of the links a b (c)* (d)* -/
def pq (a b c d : H4 Q) : H4 Q := qm ratR (qm ratR a b) (qm ratR (qc ratR c) (qc ratR d))
/-- carried by a link -/
def ca (a q : H4 Q) : H4 Q := qm ratR (qm ratR a q) (qc ratR a)

theorem can (a b : H4 Q) (h : qn ratR a = ratR.one) : qm ratR (qc ratR a) (qm ratR a b) = b := by
  rw [← qm_assoc, lq a h, RectStokes.one_qm]
theorem can' (a b : H4 Q) (h : qn ratR a = ratR.one) : qm ratR a (qm ratR (qc ratR a) b) = b := by
  rw [← qm_assoc, inv_r ratR a h, RectStokes.one_qm]

section
variable (A A2 A3 A23 B B1 B3 B13 C C1 C2 C12 : H4 Q)
  (hA : qn ratR A = ratR.one) (hA2 : qn ratR A2 = ratR.one) (hA3 : qn ratR A3 = ratR.one) (hA23 : qn ratR A23 = ratR.one)
  (hB : qn ratR B = ratR.one) (hB1 : qn ratR B1 = ratR.one) (hB3 : qn ratR B3 = ratR.one) (hB13 : qn ratR B13 = ratR.one)
  (hC : qn ratR C = ratR.one) (hC1 : qn ratR C1 = ratR.one) (hC2 : qn ratR C2 = ratR.one) (hC12 : qn ratR C12 = ratR.one)

include hA hA2 hA3 hA23 hB hB1 hB3 hB13 hC hC1 hC2 hC12 in
/-- **the product of the six plaquettes** -/
theorem cube : qm ratR (pq A B1 A2 B) (qm ratR (ca B (pq A2 C12 A23 C2)) (qm ratR (pq B C2 B3 C) (qm ratR (qc ratR (ca C (pq A3 B13 A23 B3))) (qm ratR (qc ratR (pq A C1 A3 C)) (qc ratR (ca A (pq B1 C12 B13 C1))))))) = qo ratR := by
  unfold ca pq
  repeat rw [qc_qm]
  repeat rw [TwoBg.qcc]
  repeat rw [qm_assoc]
  repeat first
    | rw [can A _ hA] | rw [can A2 _ hA2] | rw [can A3 _ hA3] | rw [can A23 _ hA23]
    | rw [can B _ hB] | rw [can B1 _ hB1] | rw [can B3 _ hB3] | rw [can B13 _ hB13]
    | rw [can C _ hC] | rw [can C1 _ hC1] | rw [can C2 _ hC2] | rw [can C12 _ hC12]
    | rw [can' A _ hA] | rw [can' A2 _ hA2] | rw [can' A3 _ hA3] | rw [can' A23 _ hA23]
    | rw [can' B _ hB] | rw [can' B1 _ hB1] | rw [can' B3 _ hB3] | rw [can' B13 _ hB13]
    | rw [can' C _ hC] | rw [can' C1 _ hC1] | rw [can' C2 _ hC2] | rw [can' C12 _ hC12]
  exact inv_r ratR A hA

theorem un_pq (a b c d : H4 Q) (ha : qn ratR a = ratR.one) (hb : qn ratR b = ratR.one) (hc : qn ratR c = ratR.one) (hd : qn ratR d = ratR.one) : qn ratR (pq a b c d) = ratR.one := by
  unfold pq
  rw [SheetSum.qn_mul, SheetSum.qn_mul, SheetSum.qn_mul, qn_qc, qn_qc, ha, hb, hc, hd]
  lib_ring
theorem un_ca (a q : H4 Q) (ha : qn ratR a = ratR.one) (hq : qn ratR q = ratR.one) : qn ratR (ca a q) = ratR.one := by
  unfold ca
  rw [SheetSum.qn_mul, SheetSum.qn_mul, qn_qc, ha, hq]
  lib_ring

/-- the distance from 1 is 2 − 2 Re -/
theorem d1 (q : H4 Q) (h : qn ratR q = ratR.one) : qn ratR (m1 q) = ratR.add (ratR.add ratR.one ratR.one) (ratR.neg (ratR.add q.w q.w)) := by
  have e : qn ratR (m1 q) = ratR.add (ratR.add (qn ratR q) ratR.one) (ratR.neg (ratR.add q.w q.w)) := by
    dsimp only [qn, m1, nr, dot]
    lib_ring
  rw [e, h]
theorem ca_w (a q : H4 Q) (ha : qn ratR a = ratR.one) : (ca a q).w = q.w := by
  have e : (ca a q).w = ratR.mul (qn ratR a) q.w := by
    cases a with | mk p0 pw =>
    cases pw with | mk p1 p2 p3 =>
    cases q with | mk q0 qv =>
    cases qv with | mk q1 q2 q3 =>
    dsimp only [ca, qn, qm, qc, nr, dot, cr, ad, sc, ng]
    lib_ring
  rw [e, ha]
  exact ratR.one_mul _
theorem ca_v (a q : H4 Q) : (ca a q).v = rv a q.v := by
  cases a with | mk p0 pw =>
  cases pw with | mk p1 p2 p3 =>
  cases q with | mk q0 qv =>
  cases qv with | mk q1 q2 q3 =>
  apply v3_ext <;>
  · dsimp only [ca, rv, qm, qc, dot, cr, ad, sc, ng]
    lib_ring

variable (t1 t2 t3 t4 t5 t6 : Q) (n1 : ratO.le ratR.zero t1) (n2 : ratO.le ratR.zero t2) (n3 : ratO.le ratR.zero t3) (n4 : ratO.le ratR.zero t4) (n5 : ratO.le ratR.zero t5) (n6 : ratO.le ratR.zero t6)
  (b1 : ratO.le (qn ratR (m1 (pq A B1 A2 B))) (ratR.mul t1 t1)) (b2 : ratO.le (qn ratR (m1 (pq A2 C12 A23 C2))) (ratR.mul t2 t2)) (b3 : ratO.le (qn ratR (m1 (pq B C2 B3 C))) (ratR.mul t3 t3))
  (b4 : ratO.le (qn ratR (m1 (pq A3 B13 A23 B3))) (ratR.mul t4 t4)) (b5 : ratO.le (qn ratR (m1 (pq A C1 A3 C))) (ratR.mul t5 t5)) (b6 : ratO.le (qn ratR (m1 (pq B1 C12 B13 C1))) (ratR.mul t6 t6))

/-- the covariant derivative of the curvature along a link -/
def dc (a w' w : H4 Q) : V3 Q := ad ratR (rv a w'.v) (ng ratR w.v)

include hA hA2 hA3 hA23 hB hB1 hB3 hB13 hC hC1 hC2 hC12 n1 n2 n3 n4 n5 n6 b1 b2 b3 b4 b5 b6 in
/-- **the Bianchi identity** -/
theorem bian :
    ratO.le (nr ratR (ad ratR (ad ratR (dc A (pq B1 C12 B13 C1) (pq B C2 B3 C)) (ng ratR (dc B (pq A2 C12 A23 C2) (pq A C1 A3 C)))) (dc C (pq A3 B13 A23 B3) (pq A B1 A2 B))))
      (ratR.mul (s2 [(qo ratR, t1), (qo ratR, t2), (qo ratR, t3), (qo ratR, t4), (qo ratR, t5), (qo ratR, t6)]) (s2 [(qo ratR, t1), (qo ratR, t2), (qo ratR, t3), (qo ratR, t4), (qo ratR, t5), (qo ratR, t6)])) := by
  have cw : ∀ q : H4 Q, qn ratR (m1 (qc ratR q)) = qn ratR (m1 q) := fun q => by
    dsimp only [qn, m1, qc, nr, dot, ng]
    lib_ring
  have cd : ∀ a q : H4 Q, qn ratR a = ratR.one → qn ratR q = ratR.one → qn ratR (m1 (ca a q)) = qn ratR (m1 q) := fun a q ha hq => by
    rw [d1 _ (un_ca a q ha hq), d1 q hq, ca_w a q ha]
  have u1 := un_pq A B1 A2 B hA hB1 hA2 hB
  have u2 := un_pq A2 C12 A23 C2 hA2 hC12 hA23 hC2
  have u3 := un_pq B C2 B3 C hB hC2 hB3 hC
  have u4 := un_pq A3 B13 A23 B3 hA3 hB13 hA23 hB3
  have u5 := un_pq A C1 A3 C hA hC1 hA3 hC
  have u6 := un_pq B1 C12 B13 C1 hB1 hC12 hB13 hC1
  have cu := cube A A2 A3 A23 B B1 B3 B13 C C1 C2 C12 hA hA2 hA3 hA23 hB hB1 hB3 hB13 hC hC1 hC2 hC12
  generalize pq A B1 A2 B = q1 at *
  generalize pq A2 C12 A23 C2 = q2 at *
  generalize pq B C2 B3 C = q3 at *
  generalize pq A3 B13 A23 B3 = q4 at *
  generalize pq A C1 A3 C = q5 at *
  generalize pq B1 C12 B13 C1 = q6 at *
  have k := lin [(q1, t1), (ca B q2, t2), (q3, t3), (qc ratR (ca C q4), t4), (qc ratR q5, t5), (qc ratR (ca A q6), t6)]
    ⟨⟨u1, n1, b1⟩, ⟨un_ca B q2 hB u2, n2, by
      show ratO.le (qn ratR (m1 (ca B q2))) _
      rw [cd B q2 hB u2]
      exact b2⟩, ⟨u3, n3, b3⟩, ⟨(qn_qc ratR _).trans (un_ca C q4 hC u4), n4, by
      show ratO.le (qn ratR (m1 (qc ratR (ca C q4)))) _
      rw [cw, cd C q4 hC u4]
      exact b4⟩, ⟨(qn_qc ratR _).trans u5, n5, by
      show ratO.le (qn ratR (m1 (qc ratR q5))) _
      rw [cw]
      exact b5⟩, ⟨(qn_qc ratR _).trans (un_ca A q6 hA u6), n6, by
      show ratO.le (qn ratR (m1 (qc ratR (ca A q6)))) _
      rw [cw, cd A q6 hA u6]
      exact b6⟩, trivial⟩ (by
      show qm ratR q1 (qm ratR (ca B q2) (qm ratR q3 (qm ratR (qc ratR (ca C q4)) (qm ratR (qc ratR q5) (qm ratR (qc ratR (ca A q6)) (qo ratR)))))) = qo ratR
      rw [qm_one]
      exact cu)
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) k
  show _ = nr ratR (ad ratR q1.v (ad ratR (ca B q2).v (ad ratR q3.v (ad ratR (ng ratR (ca C q4).v) (ad ratR (ng ratR q5.v) (ad ratR (ng ratR (ca A q6).v) ⟨ratR.zero, ratR.zero, ratR.zero⟩))))))
  rw [ca_v, ca_v, ca_v]
  unfold dc
  generalize rv A q6.v = x1
  generalize rv B q2.v = x2
  generalize rv C q4.v = x3
  generalize q1.v = y1
  generalize q3.v = y2
  generalize q5.v = y3
  cases x1; cases x2; cases x3; cases y1; cases y2; cases y3
  dsimp only [nr, dot, ad, ng]
  lib_ring
end

end CubeBian
#print axioms CubeBian.qn_nn
#print axioms CubeBian.tri4
#print axioms CubeBian.st_nn
#print axioms CubeBian.s2_nn
#print axioms CubeBian.pr_1
#print axioms CubeBian.pr_2
#print axioms CubeBian.lin
#print axioms CubeBian.can
#print axioms CubeBian.can'
#print axioms CubeBian.cube
#print axioms CubeBian.un_pq
#print axioms CubeBian.un_ca
#print axioms CubeBian.d1
#print axioms CubeBian.ca_w
#print axioms CubeBian.ca_v
#print axioms CubeBian.bian

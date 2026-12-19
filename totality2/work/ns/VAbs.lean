/-
  ns/VAbs.lean — T37 goal G795cnB-S4c1 (the exact l^1 size of a mode vector): vabs v is the sum of the absolute values
  of the six rational components of v (no square roots). It bounds every component (VBd v (vabs v)), is at most 6 L
  under VBd v L, is subadditive, and c |v| <= |c v| <= c |v| for c >= 0. These turn the implicit step relation
  (1 + h nu |k|^2) a'_k = a_k + h N_k into the step inequality of ns/WienerStep with x = vabs a, n = vabs N.
    abs_bd, abs_le_of_bd, bd_add', abs_tri, abs_sc_le, abs_sc_ge, abs_nn'    one rational
    le6, add6                                                   six terms
    vabs, vabs_nn, vbd_vabs, vabs_le, vabs_add, vabs_sc_le, vabs_sc_ge
  Lean 4 core plus ns/CxBd, hodge/LoClamp. Proofs by hand.
-/
import ns.CxBd
import hodge.LoClamp

namespace VAbs
open Open.RQ LibRat LibRing GalerkinQ BdLip CxBd

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **x is bounded by |x|.** -/
theorem abs_bd (x : Q) : Bd x (absQ x) := ⟨(LoClamp.abs_ge x).1, (LoClamp.abs_ge x).2⟩

/-- **Bd x L gives |x| <= L.** -/
theorem abs_le_of_bd (x L : Q) (h : Bd x L) : ratPos.nn (A L (N (absQ x))) := by
  cases LoClamp.abs_cases x with
  | inl e => rw [e.1]; exact h.1
  | inr e => rw [e.1]; exact nn_eq _ (A L x) (by lib_ring) h.2

theorem bd_add' (a b : Q) : Bd (A a b) (A (absQ a) (absQ b)) :=
  ⟨nn_eq _ (A (A (absQ a) (N a)) (A (absQ b) (N b))) (by
      generalize absQ a = x
      generalize absQ b = y
      lib_ring) (ratPos.nn_add _ _ (LoClamp.abs_ge a).1 (LoClamp.abs_ge b).1),
   nn_eq _ (A (A (absQ a) a) (A (absQ b) b)) (by
      generalize absQ a = x
      generalize absQ b = y
      lib_ring) (ratPos.nn_add _ _ (LoClamp.abs_ge a).2 (LoClamp.abs_ge b).2)⟩

/-- **|a + b| <= |a| + |b|.** -/
theorem abs_tri (a b : Q) : ratPos.nn (A (A (absQ a) (absQ b)) (N (absQ (A a b)))) :=
  abs_le_of_bd (A a b) _ (bd_add' a b)

/-- **|c x| <= c |x| for c >= 0.** -/
theorem abs_sc_le (c x : Q) (hc : ratPos.nn c) : ratPos.nn (A (M c (absQ x)) (N (absQ (M c x)))) :=
  abs_le_of_bd (M c x) _
    ⟨nn_eq _ (M c (A (absQ x) (N x))) (by lib_ring) (ratPos.nn_mul _ _ hc (LoClamp.abs_ge x).1),
     nn_eq _ (M c (A (absQ x) x)) (by lib_ring) (ratPos.nn_mul _ _ hc (LoClamp.abs_ge x).2)⟩

/-- **c |x| <= |c x| for c >= 0.** -/
theorem abs_sc_ge (c x : Q) (_hc : ratPos.nn c) : ratPos.nn (A (absQ (M c x)) (N (M c (absQ x)))) := by
  cases LoClamp.abs_cases x with
  | inl e =>
    rw [e.1]
    exact (LoClamp.abs_ge (M c x)).1
  | inr e =>
    rw [e.1]
    exact nn_eq _ (A (absQ (M c x)) (M c x)) (by lib_ring) (LoClamp.abs_ge (M c x)).2

theorem abs_nn' (x : Q) : ratPos.nn (absQ x) := QAbs.abs_nn x

/-- **Each of six nonnegative terms is at most their sum.** -/
theorem le6 (a b c d e f : Q) (ha : ratPos.nn a) (hb : ratPos.nn b) (hc : ratPos.nn c) (hd : ratPos.nn d)
    (he : ratPos.nn e) (hf : ratPos.nn f) :
    ratPos.nn (A (A (A (A (A (A a b) c) d) e) f) (N a)) ∧ ratPos.nn (A (A (A (A (A (A a b) c) d) e) f) (N b)) ∧
    ratPos.nn (A (A (A (A (A (A a b) c) d) e) f) (N c)) ∧ ratPos.nn (A (A (A (A (A (A a b) c) d) e) f) (N d)) ∧
    ratPos.nn (A (A (A (A (A (A a b) c) d) e) f) (N e)) ∧ ratPos.nn (A (A (A (A (A (A a b) c) d) e) f) (N f)) :=
  ⟨nn_eq _ (A (A (A (A b c) d) e) f) (by lib_ring)
      (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ hb hc) hd) he) hf),
   nn_eq _ (A (A (A (A a c) d) e) f) (by lib_ring)
      (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ ha hc) hd) he) hf),
   nn_eq _ (A (A (A (A a b) d) e) f) (by lib_ring)
      (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ ha hb) hd) he) hf),
   nn_eq _ (A (A (A (A a b) c) e) f) (by lib_ring)
      (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ ha hb) hc) he) hf),
   nn_eq _ (A (A (A (A a b) c) d) f) (by lib_ring)
      (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ ha hb) hc) hd) hf),
   nn_eq _ (A (A (A (A a b) c) d) e) (by lib_ring)
      (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ ha hb) hc) hd) he)⟩

/-- The l^1 size of the six components. -/
def vabs (v : V) : Q :=
  A (A (A (A (A (absQ v.x.re) (absQ v.x.im)) (absQ v.y.re)) (absQ v.y.im)) (absQ v.z.re)) (absQ v.z.im)

theorem vabs_nn (v : V) : ratPos.nn (vabs v) :=
  ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _
    (abs_nn' _) (abs_nn' _)) (abs_nn' _)) (abs_nn' _)) (abs_nn' _)) (abs_nn' _)

/-- **Every component is bounded by vabs.** -/
theorem vbd_vabs (v : V) : VBd v (vabs v) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := le6 _ _ _ _ _ _ (abs_nn' v.x.re) (abs_nn' v.x.im) (abs_nn' v.y.re)
    (abs_nn' v.y.im) (abs_nn' v.z.re) (abs_nn' v.z.im)
  exact ⟨⟨bd_mono _ _ _ (abs_bd _) h1, bd_mono _ _ _ (abs_bd _) h2⟩, ⟨bd_mono _ _ _ (abs_bd _) h3,
    bd_mono _ _ _ (abs_bd _) h4⟩, ⟨bd_mono _ _ _ (abs_bd _) h5, bd_mono _ _ _ (abs_bd _) h6⟩⟩

/-- **VBd v L gives vabs v <= 6 L.** -/
theorem vabs_le (v : V) (L : Q) (h : VBd v L) :
    ratPos.nn (A (A (A (A (A (A L L) L) L) L) L) (N (vabs v))) :=
  nn_eq _ (A (A (A (A (A (A L (N (absQ v.x.re))) (A L (N (absQ v.x.im)))) (A L (N (absQ v.y.re))))
      (A L (N (absQ v.y.im)))) (A L (N (absQ v.z.re)))) (A L (N (absQ v.z.im)))) (by
      unfold vabs
      generalize absQ v.x.re = a
      generalize absQ v.x.im = b
      generalize absQ v.y.re = c
      generalize absQ v.y.im = d
      generalize absQ v.z.re = e
      generalize absQ v.z.im = f
      lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _
      (abs_le_of_bd _ _ h.1.1) (abs_le_of_bd _ _ h.1.2)) (abs_le_of_bd _ _ h.2.1.1)) (abs_le_of_bd _ _ h.2.1.2))
      (abs_le_of_bd _ _ h.2.2.1)) (abs_le_of_bd _ _ h.2.2.2))

/-- Six nonnegative differences add up. -/
theorem add6 (a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : Q) (h1 : ratPos.nn (A a1 (N b1))) (h2 : ratPos.nn (A a2 (N b2)))
    (h3 : ratPos.nn (A a3 (N b3))) (h4 : ratPos.nn (A a4 (N b4))) (h5 : ratPos.nn (A a5 (N b5)))
    (h6 : ratPos.nn (A a6 (N b6))) :
    ratPos.nn (A (A (A (A (A (A a1 a2) a3) a4) a5) a6) (N (A (A (A (A (A b1 b2) b3) b4) b5) b6))) :=
  nn_eq _ (A (A (A (A (A (A a1 (N b1)) (A a2 (N b2))) (A a3 (N b3))) (A a4 (N b4))) (A a5 (N b5))) (A a6 (N b6)))
    (by lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ h1 h2) h3) h4) h5) h6)

/-- **|a + b| <= |a| + |b|.** -/
theorem vabs_add (a b : V) : ratPos.nn (A (A (vabs a) (vabs b)) (N (vabs (vadd a b)))) :=
  nn_eq _ (A (A (A (A (A (A (A (absQ a.x.re) (absQ b.x.re)) (A (absQ a.x.im) (absQ b.x.im)))
      (A (absQ a.y.re) (absQ b.y.re))) (A (absQ a.y.im) (absQ b.y.im))) (A (absQ a.z.re) (absQ b.z.re)))
      (A (absQ a.z.im) (absQ b.z.im))) (N (vabs (vadd a b)))) (by
      unfold vabs
      generalize absQ a.x.re = a1
      generalize absQ a.x.im = a2
      generalize absQ a.y.re = a3
      generalize absQ a.y.im = a4
      generalize absQ a.z.re = a5
      generalize absQ a.z.im = a6
      generalize absQ b.x.re = b1
      generalize absQ b.x.im = b2
      generalize absQ b.y.re = b3
      generalize absQ b.y.im = b4
      generalize absQ b.z.re = b5
      generalize absQ b.z.im = b6
      generalize absQ (vadd a b).x.re = c1
      generalize absQ (vadd a b).x.im = c2
      generalize absQ (vadd a b).y.re = c3
      generalize absQ (vadd a b).y.im = c4
      generalize absQ (vadd a b).z.re = c5
      generalize absQ (vadd a b).z.im = c6
      lib_ring)
    (add6 _ _ _ _ _ _ _ _ _ _ _ _ (abs_tri _ _) (abs_tri _ _) (abs_tri _ _) (abs_tri _ _) (abs_tri _ _) (abs_tri _ _))

/-- **|c v| <= c |v| for c >= 0.** -/
theorem vabs_sc_le (c : Q) (v : V) (hc : ratPos.nn c) : ratPos.nn (A (M c (vabs v)) (N (vabs (vsc c v)))) :=
  nn_eq _ (A (A (A (A (A (A (M c (absQ v.x.re)) (M c (absQ v.x.im))) (M c (absQ v.y.re))) (M c (absQ v.y.im)))
      (M c (absQ v.z.re))) (M c (absQ v.z.im))) (N (vabs (vsc c v)))) (by
      unfold vabs
      generalize absQ v.x.re = a1
      generalize absQ v.x.im = a2
      generalize absQ v.y.re = a3
      generalize absQ v.y.im = a4
      generalize absQ v.z.re = a5
      generalize absQ v.z.im = a6
      generalize absQ (vsc c v).x.re = c1
      generalize absQ (vsc c v).x.im = c2
      generalize absQ (vsc c v).y.re = c3
      generalize absQ (vsc c v).y.im = c4
      generalize absQ (vsc c v).z.re = c5
      generalize absQ (vsc c v).z.im = c6
      lib_ring)
    (add6 _ _ _ _ _ _ _ _ _ _ _ _ (abs_sc_le c _ hc) (abs_sc_le c _ hc) (abs_sc_le c _ hc) (abs_sc_le c _ hc)
      (abs_sc_le c _ hc) (abs_sc_le c _ hc))

/-- **c |v| <= |c v| for c >= 0.** -/
theorem vabs_sc_ge (c : Q) (v : V) (hc : ratPos.nn c) : ratPos.nn (A (vabs (vsc c v)) (N (M c (vabs v)))) :=
  nn_eq _ (A (vabs (vsc c v)) (N (A (A (A (A (A (M c (absQ v.x.re)) (M c (absQ v.x.im))) (M c (absQ v.y.re)))
      (M c (absQ v.y.im))) (M c (absQ v.z.re))) (M c (absQ v.z.im))))) (by
      unfold vabs
      generalize absQ v.x.re = a1
      generalize absQ v.x.im = a2
      generalize absQ v.y.re = a3
      generalize absQ v.y.im = a4
      generalize absQ v.z.re = a5
      generalize absQ v.z.im = a6
      generalize absQ (vsc c v).x.re = c1
      generalize absQ (vsc c v).x.im = c2
      generalize absQ (vsc c v).y.re = c3
      generalize absQ (vsc c v).y.im = c4
      generalize absQ (vsc c v).z.re = c5
      generalize absQ (vsc c v).z.im = c6
      lib_ring)
    (add6 _ _ _ _ _ _ _ _ _ _ _ _ (abs_sc_ge c _ hc) (abs_sc_ge c _ hc) (abs_sc_ge c _ hc) (abs_sc_ge c _ hc)
      (abs_sc_ge c _ hc) (abs_sc_ge c _ hc))

end VAbs

#print axioms VAbs.abs_bd
#print axioms VAbs.abs_le_of_bd
#print axioms VAbs.bd_add'
#print axioms VAbs.abs_tri
#print axioms VAbs.abs_sc_le
#print axioms VAbs.abs_sc_ge
#print axioms VAbs.abs_nn'
#print axioms VAbs.le6
#print axioms VAbs.vabs
#print axioms VAbs.vabs_nn
#print axioms VAbs.vbd_vabs
#print axioms VAbs.vabs_le
#print axioms VAbs.add6
#print axioms VAbs.vabs_add
#print axioms VAbs.vabs_sc_le
#print axioms VAbs.vabs_sc_ge

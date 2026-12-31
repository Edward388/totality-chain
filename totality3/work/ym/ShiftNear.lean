/-
  ym/ShiftNear — T45, CL1-b3 (Band0, region of BandP, step 47m-11w): a shift by group elements is the shift of the coordinates up to an error of second order.
  The coordinate of a unit quaternion g near 1 is its imaginary part im g; the shift by the vector 2 v is the right product with the unit quaternion u(v) of
  ym/CayLink, whose components are rational.
    im_err   |g − 1 − im g| ≤ b² for |g − 1| ≤ b
    cy_err   |u(v) − 1 − 2 v| ≤ 2 r and |u(v) − 1| ≤ 2 a for |v|² ≤ r, |v|² ≤ a²
    pr       **|g r − 1 − (ℓ + ρ)| ≤ c + c₁ + b b₁**
    sh       **the action of a step at the shifted configuration is near the quadratic form at ℓ + ρ**, with the error of one plaquette taken at
             b + b₁, c + c₁ + b b₁, d + d₁
  With b, b₁ of size β^(−1/2) the error stays of the size of ym/FixBase.  These are the remainders of ym/StepNear.stp.
  Over every ordered commutative ring with Rt.  Lean 4 core only, no axioms.
-/
import ym.StepForm
import ym.CayLink

namespace ShiftNear

open YMChain QBinom UVRec TwistGap SheetSum RectStokes PathShift PlaqMove FlatStep CurlMove
open FixBase (fq er z0)
open RadMom (ab)
open StepForm (Ix tq px py Ts Mc)
open CayLink (sv cy cy_un cy_df i_le nr_nn)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (rt : Rt K O) (h1 : O.le K.zero K.one)

/-- the coordinate of a group element -/
def im (q : H4 R) : H4 R := ⟨K.zero, q.v⟩

include rt h1 in
theorem im_err (b : R) (g : H4 R) (h : Sm K O b g) : Nb K O (qa K (m1 K g) (qg K (im K g))) (K.mul b b) := by
  have b2 := O.mul_nonneg _ _ h.nb.1 h.nb.1
  have w := to_sub K O _ _ (w_le K O rt g K.one (nb_one K O h1 g h.un))
  have e := h.nb.2
  rw [qn_m1 K g h.un] at e
  refine ⟨b2, ?_⟩
  have q : qn K (qa K (m1 K g) (qg K (im K g))) = K.mul (K.add K.one (K.neg g.w)) (K.add K.one (K.neg g.w)) := by
    cases g with | mk w v =>
    cases v with | mk x y z =>
    dsimp only [qn, nr, dot, qa, m1, qg, im, qo, ad, ng]
    lib_ring
  have l : O.le (K.add K.one (K.neg g.w)) (K.mul b b) := O.le_trans _ _ _ (of_cert K O _ _ _ w (by lib_ring)) e
  rw [q]
  exact mul_sq K O _ _ _ _ w b2 l l

theorem im_nb (d : R) (g : H4 R) (h : Nb K O (m1 K g) d) : Nb K O (im K g) d := by
  refine ⟨h.1, O.le_trans _ _ _ (of_cert K O _ _ _ (sq0 K O (K.add g.w (K.neg K.one))) ?_) h.2⟩
  cases g with | mk w v =>
  cases v with | mk x y z =>
  dsimp only [qn, nr, dot, qa, m1, qg, im, qo, ad, ng]
  lib_ring

/-- the coordinate 2 v -/
def tv (v : V3 R) : H4 R := ⟨K.zero, ⟨K.add v.x v.x, K.add v.y v.y, K.add v.z v.z⟩⟩

theorem two_nn (r : R) (h : O.le K.zero r) : O.le K.zero (K.add r r) := nn_add K O _ _ h h

theorem cy_err (v : V3 R) (i r : R) (h : K.mul (sv K v) i = K.one) (i0 : O.le K.zero i) (hr : O.le (nr K v) r) : Nb K O (qa K (m1 K (cy K v i)) (qg K (tv K v))) (K.add r r) := by
  have n0 := nr_nn K O v
  have r0 := O.le_trans _ _ _ n0 hr
  refine ⟨two_nn K O _ r0, ?_⟩
  have e : qn K (qa K (m1 K (cy K v i)) (qg K (tv K v))) = K.mul i (K.mul (K.add (nr K v) (nr K v)) (K.add (nr K v) (nr K v))) := by
    have o : i = K.mul i (K.mul (sv K v) i) := by
      rw [h]
      lib_ring
    have a : K.one = K.mul (sv K v) i := h.symm
    have w1 : (qa K (m1 K (cy K v i)) (qg K (tv K v))).w = K.neg (K.mul (K.add i i) (nr K v)) := by
      have c := cy_df K v i h
      refine Eq.trans (b := K.neg (K.add K.one (K.neg (cy K v i).w))) ?_ (by rw [c])
      dsimp only [qa, m1, qg, tv, qo]
      lib_ring
    have s : ∀ t, K.add (K.add (K.mul (K.add i i) t) (K.neg K.zero)) (K.neg (K.add t t)) = K.neg (K.mul (K.mul (K.add i i) (nr K v)) t) := fun t => by
      refine Eq.trans (b := K.add (K.mul (K.add i i) t) (K.neg (K.mul (K.add t t) K.one))) (by lib_ring) ?_
      rw [a]
      unfold sv
      generalize nr K v = n
      lib_ring
    have q : ∀ x : H4 R, qn K x = K.add (K.mul x.w x.w) (K.add (K.add (K.mul x.v.x x.v.x) (K.mul x.v.y x.v.y)) (K.mul x.v.z x.v.z)) := fun x => rfl
    rw [q, w1]
    show K.add _ (K.add (K.add (K.mul (K.add (K.add (K.mul (K.add i i) v.x) (K.neg K.zero)) (K.neg (K.add v.x v.x))) (K.add (K.add (K.mul (K.add i i) v.x) (K.neg K.zero)) (K.neg (K.add v.x v.x))))
        (K.mul (K.add (K.add (K.mul (K.add i i) v.y) (K.neg K.zero)) (K.neg (K.add v.y v.y))) (K.add (K.add (K.mul (K.add i i) v.y) (K.neg K.zero)) (K.neg (K.add v.y v.y)))))
        (K.mul (K.add (K.add (K.mul (K.add i i) v.z) (K.neg K.zero)) (K.neg (K.add v.z v.z))) (K.add (K.add (K.mul (K.add i i) v.z) (K.neg K.zero)) (K.neg (K.add v.z v.z))))) = _
    rw [s, s, s]
    refine Eq.trans (b := K.mul (K.mul i (K.mul (sv K v) i)) (K.mul (K.add (nr K v) (nr K v)) (K.add (nr K v) (nr K v)))) ?_ (by rw [← o])
    unfold sv
    rw [CayLink.nr_e]
    generalize v.x = x
    generalize v.y = y
    generalize v.z = z
    lib_ring
  have m := mul_sq K O _ _ _ _ (two_nn K O _ n0) (two_nn K O _ r0) (O.add_le_add _ _ _ _ hr hr) (O.add_le_add _ _ _ _ hr hr)
  rw [e]
  refine O.le_trans _ _ _ ?_ m
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ (to_sub K O _ _ (i_le K O v i i0 h)) (O.mul_nonneg _ _ (two_nn K O _ n0) (two_nn K O _ n0))) ?_
  lib_ring

theorem cy_sm (v : V3 R) (i a : R) (h : K.mul (sv K v) i = K.one) (i0 : O.le K.zero i) (a0 : O.le K.zero a) (ha : O.le (nr K v) (K.mul a a)) : Sm K O (K.add a a) (cy K v i) := by
  have u := cy_un K v i h
  refine ⟨u, two_nn K O _ a0, ?_⟩
  rw [qn_m1 K _ u, cy_df K v i h]
  refine of_cert K O _ _ _ (nn_add K O _ _ (two_nn K O _ (two_nn K O _ (to_sub K O _ _ ha))) (two_nn K O _ (two_nn K O _ (O.mul_nonneg _ _ (to_sub K O _ _ (i_le K O v i i0 h)) (nr_nn K O v))))) ?_
  generalize nr K v = n
  lib_ring

theorem idm (g r l ρ : H4 R) : qa K (m1 K (qm K g r)) (qg K (qa K l ρ)) = qa K (qa K (qa K (m1 K g) (qg K l)) (qa K (m1 K r) (qg K ρ))) (qm K (m1 K g) (m1 K r)) := by
  cases g with | mk g0 v =>
  cases v with | mk g1 g2 g3 =>
  cases r with | mk r0 v =>
  cases v with | mk r1 r2 r3 =>
  cases l with | mk l0 v =>
  cases v with | mk l1 l2 l3 =>
  cases ρ with | mk p0 v =>
  cases v with | mk p1 p2 p3 =>
  apply h4_ext <;> (dsimp only [qm, m1, qa, qg, qo, ad, ng, sc, cr, dot]; lib_ring)
theorem idq (g r : H4 R) : m1 K (qm K g r) = qa K (qm K g (m1 K r)) (m1 K g) := by
  cases g with | mk g0 v =>
  cases v with | mk g1 g2 g3 =>
  cases r with | mk r0 v =>
  cases v with | mk r1 r2 r3 =>
  apply h4_ext <;> (dsimp only [qm, m1, qa, qg, qo, ad, ng, sc, cr, dot]; lib_ring)

include rt in
/-- **the coordinate of a product** -/
theorem pr (b b' c c' : R) (g r l ρ : H4 R) (hg : Nb K O (m1 K g) b) (hr : Nb K O (m1 K r) b') (hl : Nb K O (qa K (m1 K g) (qg K l)) c) (hp : Nb K O (qa K (m1 K r) (qg K ρ)) c') :
    Nb K O (qa K (m1 K (qm K g r)) (qg K (qa K l ρ))) (K.add (K.add c c') (K.mul b b')) := by
  rw [idm]
  exact nb_add K O rt _ _ _ _ (nb_add K O rt _ _ _ _ hl hp) (nb_mul K O _ _ _ _ hg hr)

include rt h1 in
theorem sm_pr (b b' : R) (g r : H4 R) (hg : Sm K O b g) (hr : Sm K O b' r) : Sm K O (K.add b b') (qm K g r) := by
  refine ⟨un_mul K _ _ hg.un hr.un, ?_⟩
  rw [idq]
  have x := nb_add K O rt _ _ _ _ (nb_mul K O _ _ _ _ (nb_one K O h1 g hg.un) hr.nb) hg.nb
  rw [K.one_mul, K.add_comm] at x
  exact x

section
variable (b b' c c' d d' p : R) (b0 : O.le K.zero b) (b0' : O.le K.zero b') (B g l r ρ : Ix → H4 R) (uB : ∀ i, qn K (B i) = K.one)
  (hg : ∀ i, Sm K O b (g i)) (hl : ∀ i, Nb K O (qa K (m1 K (g i)) (qg K (l i))) c) (hd : ∀ i, Nb K O (l i) d)
  (hr : ∀ i, Sm K O b' (r i)) (hp : ∀ i, Nb K O (qa K (m1 K (r i)) (qg K (ρ i))) c') (he : ∀ i, Nb K O (ρ i) d')
  (a e : R) (an : O.le K.zero a) (en : O.le K.zero e) (s t : Nat → Nat) (L : List Nat) (P : List (Nat × Nat × Nat × Nat))
  (fT : ∀ i, i ∈ L → Nb K O (m1 K (plq K B (tq s t i))) p) (fX : ∀ q, q ∈ P → Nb K O (m1 K (plq K B (px q))) p) (fY : ∀ q, q ∈ P → Nb K O (m1 K (plq K B (py q))) p)
  (z : Ix → H4 R) (hz : ∀ i, mv K B g i = z i)

include rt h1 b0 b0' uB hg hl hd hr hp he an en fT fX fY hz in
/-- **the action at the shifted configuration** -/
theorem sh : ab K O (K.add (K.add (K.add (Mc K a e L P) (K.neg (Ts K a e s t L P (pl K (fun i => qm K (z i) (r i)))))) (K.add (Mc K a e L P) (K.neg (Ts K a e s t L P (pl K (fun i => qm K (z i) (r i)))))))
      (K.neg (Ts K a e s t L P (fq K B (FormBase.la K l ρ)))))
    (K.mul (Mc K a e L P) (er K (K.add b b') (K.add (K.add c c') (K.mul b b')) (K.add d d') p)) :=
  StepForm.near K O rt h1 (K.add b b') (K.add (K.add c c') (K.mul b b')) (K.add d d') p (nn_add K O _ _ b0 b0') B (fun i => qm K (g i) (r i)) (FormBase.la K l ρ) uB
    (fun i => sm_pr K O rt h1 b b' _ _ (hg i) (hr i)) (fun i => pr K O rt b b' c c' _ _ _ _ (hg i).nb (hr i).nb (hl i) (hp i)) (fun i => nb_add K O rt _ _ _ _ (hd i) (he i))
    a e an en s t L P fT fX fY (fun i => qm K (z i) (r i)) (fun i => by
      show qm K (B i) (qm K (g i) (r i)) = qm K (z i) (r i)
      rw [← hz i]
      exact (qm_assoc K _ _ _).symm)
end

end ShiftNear
#print axioms ShiftNear.im_err
#print axioms ShiftNear.im_nb
#print axioms ShiftNear.two_nn
#print axioms ShiftNear.cy_err
#print axioms ShiftNear.cy_sm
#print axioms ShiftNear.idm
#print axioms ShiftNear.idq
#print axioms ShiftNear.pr
#print axioms ShiftNear.sm_pr
#print axioms ShiftNear.sh

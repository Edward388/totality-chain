/-
  ym/StepRev — T45, CL1-b3 (Band0, region of BandP, step 47m-11t): the hypotheses of ym/LastAve, the best time links and the step turned round.
    lo1 lo2  J₁ and J₂ are minimisers: no time links make the step from u to 0, or the step from 0 to u, smaller
    turn     **if every step from u to 0 is as large as some step from 0 to u and conversely, then aa = dd**
    rep      **linear best time links exist**, for a definite form on vectors with finitely many coordinates, without choice and over the field itself
    curl     **over a base in which the two slices are equal and the time links are 1, the time curl changes its sign if the slices are exchanged and the time
             links change their sign**, for coordinates without a real part
    rev      **so the whole form of the step does not change**, with the spatial part and with weights of the tree links divided between the two slices
  The base may be any configuration X of one slice.  Lean 4 core only, no axioms.
-/
import ym.LastAve
import ym.StepZero

namespace StepRev

open YMChain UVRec
open FormSwap (tw)
open ClassPath (Lb)
open GenSwap (Bl q)
open LastAve (aa dd neg_of)

section
variable {R : Type} {K : DetChain.CRing R} (O : ORing K) {X : Type} {ad : X → X → X} {ng : X → X} {sc : R → X → X} {ze : X}
  {A C D : X → X → R} (bD : Lb K ad ng sc ze D) (D0 : ∀ u, O.le K.zero (D u u))
  (Hs : X → Prop) (J1 J2 : X → X) (s1 : ∀ u, Hs (J1 u)) (s2 : ∀ u, Hs (J2 u)) (o1 : ∀ u η, Hs η → K.add (D (J1 u) η) (C u η) = K.zero) (o2 : ∀ u η, Hs η → D (ad u (J2 u)) η = K.zero)

include bD in
theorem dif (x y : X) : D (ad x (ng y)) (ad x (ng y)) = K.add (K.add (D x x) (K.neg (tw K (D y x)))) (D y y) := by
  rw [bD.bi.ar (ad x (ng y)) x (ng y), bD.bi.al x (ng y) x, bD.bi.al x (ng y) (ng y), bD.bi.nr x y, bD.bi.nr (ng y) y, bD.bi.nl y x, bD.bi.nl y y, bD.bi.sy x y]
  unfold tw
  lib_ring

include bD s1 o1 in
/-- the step with the best time links -/
theorem at1 (u : X) : q K A C D u (J1 u) = aa K A D J1 u := by
  have e := neg_of bD _ _ (o1 u (J1 u) (s1 u))
  unfold q aa
  rw [e]
  generalize C u (J1 u) = c
  unfold tw
  lib_ring

include bD D0 s1 o1 in
/-- **no other time links are better** -/
theorem lo1 (u η : X) (h : Hs η) : O.le (aa K A D J1 u) (q K A C D u η) := by
  refine of_cert K O _ _ _ (D0 (ad η (ng (J1 u)))) ?_
  have e := neg_of bD _ _ (o1 u η h)
  rw [dif bD, e]
  unfold q aa
  generalize C u η = c
  unfold tw
  lib_ring

include bD D0 s2 o2 in
theorem lo2 (u η : X) (h : Hs η) : O.le (dd ad D J2 u) (D (ad u η) (ad u η)) := by
  refine of_cert K O _ _ _ (D0 (ad η (ng (J2 u)))) ?_
  have a := o2 u η h
  have b := o2 u (J2 u) (s2 u)
  rw [bD.bi.al u (J2 u) η] at a
  rw [bD.bi.al u (J2 u) (J2 u)] at b
  have a' := neg_of bD _ _ a
  have b' := neg_of bD _ _ b
  unfold dd
  rw [dif bD, bD.bi.ar (ad u η) u η, bD.bi.al u η u, bD.bi.al u η η, bD.bi.sy η u, bD.bi.ar (ad u (J2 u)) u (J2 u), bD.bi.al u (J2 u) u, bD.bi.al u (J2 u) (J2 u), bD.bi.sy (J2 u) u, a', b']
  unfold tw
  lib_ring

include bD D0 s1 s2 o1 o2 in
/-- **the step turned round** -/
theorem turn (f1 : ∀ u η, Hs η → ∃ η', Hs η' ∧ D (ad u η) (ad u η) = q K A C D u η') (f2 : ∀ u η, Hs η → ∃ η', Hs η' ∧ q K A C D u η = D (ad u η') (ad u η')) (u : X) :
    aa K A D J1 u = dd ad D J2 u := by
  obtain ⟨a, ha, ea⟩ := f1 u (J2 u) (s2 u)
  obtain ⟨b, hb, eb⟩ := f2 u (J1 u) (s1 u)
  refine O.le_antisymm _ _ ?_ ?_
  · refine O.le_trans _ _ _ (lo1 O bD D0 Hs J1 s1 o1 u a ha) (R2aAbs.leq K O _ _ ?_)
    exact ea.symm
  · refine O.le_trans _ _ _ (lo2 O bD D0 Hs J2 s2 o2 u b hb) (R2aAbs.leq K O _ _ ?_)
    rw [← eb]
    exact at1 bD Hs J1 s1 o1 u
end

section
open VecSol
variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (h10 : K.one ≠ K.zero) (inv : ∀ a : R, a ≠ K.zero → ∃ c, K.mul a c = K.one) (d e : Nat)
  (N : Vc R e → Vc R e → R) (N0 : ∀ x, O.le K.zero (N x x)) (Nd : ∀ x, N x x = K.zero → x = ze K e)

include h10 inv N0 Nd in
/-- **the best time links are a linear function of the point** -/
theorem rep (b : Lb K (ad K e) (ng K e) (sc K e) (ze K e) N) (G : Vc R d → Vc R e → R) (g1 : ∀ v, Ln K d (fun u => G u v)) (g2 : ∀ u, Ln K e (G u)) :
    ∃ J : Vc R d → Vc R e, ∀ u v, N (J u) v = G u v := by
  obtain ⟨Y, hY⟩ := fin (ze K e) (fun i y => ∀ v, N y v = G (E K d i) v) (fun i => one K O h10 inv e N N0 Nd N b (fun _ => O.le_refl _) _ (g2 _)) d
  have al : ∀ x y z, N (ad K e x y) z = K.add (N x z) (N y z) := b.bi.al
  have sl : ∀ c x z, N (sc K e c x) z = K.mul c (N x z) := fun c x z => by rw [b.bi.sy, b.sr, b.bi.sy z x]
  have zl : ∀ z, N (ze K e) z = K.zero := fun z => by rw [b.bi.sy, b.zr]
  refine ⟨fun u => PosSolve.cb (ad K e) (sc K e) (ze K e) (co K d u) Y d, fun u v => ?_⟩
  show N (PosSolve.cb (ad K e) (sc K e) (ze K e) (co K d u) Y d) v = G u v
  rw [PosSolve.cb_l K (ad K e) (sc K e) (ze K e) N al sl zl (co K d u) Y v d]
  refine Eq.trans ?_ (lin K d _ (g1 v) u).symm
  exact sum_lt K d _ _ (fun j hj => congrArg (K.mul (co K d u j)) (hY j hj v))
end

section
open QBinom TwistGap SheetSum RectStokes PathShift PlaqMove FlatStep CurlMove
open GaussSum (sm)
open FixBase (lq z0)
open StepForm (Ix cfg tq px py)

variable {R : Type} (K : DetChain.CRing R) (X : Nat → H4 R) (s t : Nat → Nat)

/-- the base: two equal slices, and time links 1 -/
def bs : Ix → H4 R := cfg (fun _ => qo K) X X

theorem pu (q : H4 R) (h : q.w = K.zero) : qc K q = qg K q := by
  cases q with | mk w v =>
  cases v with | mk x y z =>
  have h' : w = K.zero := h
  rw [h']
  apply h4_ext <;> (dsimp only [qc, qg, ng]; try lib_ring)

theorem cj_o (q : H4 R) : cj K (qo K) q = q := by
  cases q with | mk w v =>
  cases v with | mk x y z =>
  apply h4_ext <;> (dsimp only [cj, qm, qo, qc, ng, dot, cr, ad, sc]; lib_ring)

/-- **the time curl** -/
theorem curl (h x y : Nat → H4 R) (l : Nat) (px' : (x l).w = K.zero) (py' : (y l).w = K.zero) (ph : ∀ v, (h v).w = K.zero) :
    lq K (bs K X) (cfg (fun v => qg K (h v)) y x) (tq s t l) = qg K (lq K (bs K X) (cfg h x y) (tq s t l)) := by
  show qa K (qa K (qa K (qa K (z0 K) (cj K (X l) (y l))) (cj K (qm K (X l) (qo K)) (qg K (h (t l))))) (cj K (qm K (X l) (qo K)) (qc K (x l))))
      (cj K (qm K (qm K (X l) (qo K)) (qc K (X l))) (qc K (qg K (h (s l))))) =
    qg K (qa K (qa K (qa K (qa K (z0 K) (cj K (X l) (x l))) (cj K (qm K (X l) (qo K)) (h (t l)))) (cj K (qm K (X l) (qo K)) (qc K (y l))))
      (cj K (qm K (qm K (X l) (qo K)) (qc K (X l))) (qc K (h (s l)))))
  have e : qc K (qg K (h (s l))) = qg K (qc K (h (s l))) := by
    apply h4_ext <;> (dsimp only [qc, qg, ng]; try lib_ring)
  rw [e, pu K _ px', pu K _ py', FixBase.cj_ng, FixBase.cj_ng, FixBase.cj_ng, FixBase.cj_ng, qm_one]
  generalize cj K (X l) (x l) = a1
  generalize cj K (X l) (y l) = a2
  generalize cj K (X l) (h (t l)) = a3
  generalize cj K (qm K (X l) (qc K (X l))) (qc K (h (s l))) = a4
  apply h4_ext <;> (dsimp only [z0, qa, qg, ad, ng]; lib_ring)

theorem qn_g (q : H4 R) : qn K (qg K q) = qn K q := by
  dsimp only [qn, nr, dot, qg, ng]
  lib_ring

/-- the form of one step, with the weight n on the tree links of both slices -/
def Fo (a b n : R) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (Tr : List Nat) (h x y : Nat → H4 R) : R :=
  K.add (K.add (K.mul a (sm K (fun l => qn K (lq K (bs K X) (cfg h x y) (tq s t l))) L))
    (K.mul b (K.add (sm K (fun p => qn K (lq K (bs K X) (cfg h x y) (px p))) P) (sm K (fun p => qn K (lq K (bs K X) (cfg h x y) (py p))) P))))
    (K.mul n (K.add (sm K (fun i => qn K (x i)) Tr) (sm K (fun i => qn K (y i)) Tr)))

/-- **the form of the step turned round** -/
theorem rev (a b n : R) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (Tr : List Nat) (h x y : Nat → H4 R) (hx : ∀ l, (x l).w = K.zero) (hy : ∀ l, (y l).w = K.zero) (hh : ∀ v, (h v).w = K.zero) :
    Fo K X s t a b n L P Tr (fun v => qg K (h v)) y x = Fo K X s t a b n L P Tr h x y := by
  have e1 : sm K (fun l => qn K (lq K (bs K X) (cfg (fun v => qg K (h v)) y x) (tq s t l))) L = sm K (fun l => qn K (lq K (bs K X) (cfg h x y) (tq s t l))) L :=
    CellLoss.sm_cg K _ _ (fun l => by rw [curl K X s t h x y l (hx l) (hy l) hh, qn_g]) L
  have e2 : sm K (fun p => qn K (lq K (bs K X) (cfg (fun v => qg K (h v)) y x) (px p))) P = sm K (fun p => qn K (lq K (bs K X) (cfg h x y) (py p))) P := CellLoss.sm_cg K _ _ (fun _ => rfl) P
  have e3 : sm K (fun p => qn K (lq K (bs K X) (cfg (fun v => qg K (h v)) y x) (py p))) P = sm K (fun p => qn K (lq K (bs K X) (cfg h x y) (px p))) P := CellLoss.sm_cg K _ _ (fun _ => rfl) P
  unfold Fo
  rw [e1, e2, e3]
  lib_ring
end

end StepRev
#print axioms StepRev.dif
#print axioms StepRev.at1
#print axioms StepRev.lo1
#print axioms StepRev.lo2
#print axioms StepRev.turn
#print axioms StepRev.rep
#print axioms StepRev.pu
#print axioms StepRev.cj_o
#print axioms StepRev.curl
#print axioms StepRev.qn_g
#print axioms StepRev.rev

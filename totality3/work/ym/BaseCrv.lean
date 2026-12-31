/-
  ym/BaseCrv — T45, CL1-b3 (Band0, region of BandP, step 47m-15cy): **the defect of a plaquette round a configuration which is not flat**.
  The base t is flat, the configuration has the links t_l y_l with |y_l − 1| ≤ s, and a point of the grid moves them to t_l c_l y_l, |c_l − 1| ≤ b.  In ym/FixBase the whole
  distance to t is a coordinate, and the error is of third order in b and s.  Here the configuration t y itself is the base of the expansion:
    df_m     the distance of two products of unit quaternions
    cj_d     |g l g* − g' l g'*| ≤ 2 |g − g'| |l|
    lq_d     the curl of the motion with the links t y is that with the links t up to 16 s d, d the size of the motion
    pl_n     the plaquette of t y is within 4 s of 1
    core     **|P − 1 − (curl of the motion at the flat base + (P₀ − 1))| ≤ 16 b² + 16 b s + 4 c + 16 s d**, P₀ the plaquette of the configuration
    lo       **a |curl + (P₀ − 1)|² ≤ (a + a²) D + (1 + a) (that error)²**, D the defect of P
  So s stands next to b or d and may be much larger than they are: this is for configurations with all holonomies near the center.  Over every ordered commutative ring with Rt.
  Lean 4 core only, no axioms.
-/
import ym.BoxNear
import ym.BaseNear

namespace BaseCrv

open YMChain QBinom UVRec TwistGap SheetSum RectStokes PathShift PlaqMove FlatStep CurlMove
open SU2Char (cN)
open PlaqQuad (dfp qn0 cross bk qn_sw)
open PlaqBack (e1 fo)
open FixBase (lq f4 qml qmr qgl qgr cj_nb)
open BaseNear (nb_qg)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- the difference -/
def dd (a b : H4 R) : H4 R := qa K a (qg K b)

/-- the difference of two products -/
theorem dd_m (a b a' b' : H4 R) : dd K (qm K a b) (qm K a' b') = qa K (qm K (dd K a a') b) (qm K a' (dd K b b')) := by
  unfold dd
  rw [qml, qmr, qgl, qgr]
  generalize qm K a b = x
  generalize qm K a' b = y
  generalize qm K a' b' = z
  cases x with | mk x0 v =>
  cases v
  cases y with | mk y0 u =>
  cases u
  cases z with | mk z0 w =>
  cases w
  apply h4_ext <;> (dsimp only [qa, qg, ad, ng]; lib_ring)

variable (rt : Rt K O) (h1 : O.le K.zero K.one)

include rt h1 in
/-- **the distance of two products** -/
theorem df_m (a b a' b' : H4 R) (α β : R) (ub : qn K b = K.one) (ua : qn K a' = K.one) (h : Nb K O (dd K a a') α) (h' : Nb K O (dd K b b') β) : Nb K O (dd K (qm K a b) (qm K a' b')) (K.add α β) := by
  rw [dd_m]
  have p := nb_mul K O _ _ _ _ h (nb_one K O h1 b ub)
  have q := nb_mul K O _ _ _ _ (nb_one K O h1 a' ua) h'
  have e1 : K.mul α K.one = α := by lib_ring
  rw [e1] at p
  rw [K.one_mul] at q
  exact nb_add K O rt _ _ _ _ p q

/-- a point has distance 0 from itself -/
theorem dd_0 (a : H4 R) : Nb K O (dd K a a) K.zero := by
  refine ⟨O.le_refl _, ?_⟩
  have e : qn K (dd K a a) = K.mul K.zero K.zero := by
    cases a with | mk a0 v =>
    cases v
    dsimp only [dd, qa, qg, qn, nr, dot, ad, ng]
    lib_ring
  rw [e]
  exact O.le_refl _

theorem dd_c (a b : H4 R) : dd K (qc K a) (qc K b) = qc K (dd K a b) := by
  cases a with | mk a0 v =>
  cases v
  cases b with | mk b0 u =>
  cases u
  apply h4_ext <;> (dsimp only [dd, qa, qg, qc, ad, ng]; try lib_ring)

include rt h1 in
/-- a factor near 1 on the right -/
theorem df_1 (a y a' : H4 R) (α s : R) (uy : qn K y = K.one) (ua : qn K a' = K.one) (h : Nb K O (dd K a a') α) (hy : Nb K O (m1 K y) s) : Nb K O (dd K (qm K a y) a') (K.add α s) := by
  have q := df_m K O rt h1 a y a' (qo K) α s uy ua h hy
  rw [qm_one] at q
  exact q

/-- the difference of two conjugations -/
theorem cj_dd (g g' l : H4 R) : dd K (cj K g l) (cj K g' l) = qa K (qm K (qm K (dd K g g') l) (qc K g)) (qm K (qm K g' l) (qc K (dd K g g'))) := by
  unfold cj
  rw [dd_m, dd_c]
  have e : dd K (qm K g l) (qm K g' l) = qm K (dd K g g') l := by
    unfold dd
    rw [qml, qgl]
  rw [e]

include rt h1 in
/-- **the change of a conjugation** -/
theorem cj_d (g g' l : H4 R) (δ d : R) (ug : qn K g = K.one) (ug' : qn K g' = K.one) (h : Nb K O (dd K g g') δ) (hl : Nb K O l d) : Nb K O (dd K (cj K g l) (cj K g' l)) (K.mul (K.add δ δ) d) := by
  rw [cj_dd]
  have p := nb_mul K O _ _ _ _ (nb_mul K O _ _ _ _ h hl) (nb_one K O h1 (qc K g) (by rw [qn_qc]; exact ug))
  have q := nb_mul K O _ _ _ _ (nb_mul K O _ _ _ _ (nb_one K O h1 g' ug') hl) (nb_qc K O _ _ h)
  have r := nb_add K O rt _ _ _ _ p q
  have e : K.add (K.mul (K.mul δ d) K.one) (K.mul (K.mul K.one d) δ) = K.mul (K.add δ δ) d := by lib_ring
  rw [e] at r
  exact r

theorem cj_cj (a b l : H4 R) : cj K a (cj K b l) = cj K (qm K a b) l := by
  unfold cj
  rw [qc_qm, qm_assoc, qm_assoc, qm_assoc, qm_assoc, qm_assoc]

/-- the difference of two sums -/
theorem dd_a (a b c d : H4 R) : dd K (qa K a b) (qa K c d) = qa K (dd K a c) (dd K b d) := FixBase.df_ad K a b c d

section
variable {A : Type} (t y c l : A → H4 R) (ut : ∀ a, qn K (t a) = K.one) (uy : ∀ a, qn K (y a) = K.one) (s : R) (hs : ∀ a, Nb K O (m1 K (y a)) s)

/-- the configuration -/
def xy (a : A) : H4 R := qm K (t a) (y a)
/-- the motion as a displacement to the right -/
def rg (a : A) : H4 R := cj K (qc K (y a)) (c a)
/-- the coordinates seen from the configuration -/
def rl (a : A) : H4 R := cj K (qc K (y a)) (l a)

include uy in
/-- **the moved links** -/
theorem mv_e (a : A) : mv K (xy K t y) (rg K y c) a = mv K t (fun a => qm K (c a) (y a)) a := by
  show qm K (qm K (t a) (y a)) (qm K (qm K (qc K (y a)) (c a)) (qc K (qc K (y a)))) = qm K (t a) (qm K (c a) (y a))
  rw [TorusComb.qcc, qm_assoc K (qc K (y a)), ← qm_assoc K (qm K (t a) (y a)), qm_assoc K (t a), inv_r K _ (uy a), qm_one]

include ut uy in
theorem u_xy (a : A) : qn K (xy K t y a) = K.one := un_mul K _ _ (ut a) (uy a)

include uy in
theorem u_qc (a : A) : qn K (qc K (y a)) = K.one := by rw [qn_qc]; exact uy a

include uy in
/-- a conjugation which begins at the end of a link -/
theorem cj_y (g u : H4 R) (a : A) : cj K (qm K g (y a)) (cj K (qc K (y a)) u) = cj K g u := by
  rw [cj_cj, qm_assoc, inv_r K _ (uy a), qm_one]

theorem rl_c (a : A) : qc K (rl K y l a) = cj K (qc K (y a)) (qc K (l a)) := cj_qc K _ _

include hs in
theorem hs_c (a : A) : Nb K O (m1 K (qc K (y a))) s := by
  rw [m1_qc]
  exact nb_qc K O _ _ (hs a)

/-- the error of the curl -/
def e8 (s d : R) : R := K.add (K.add (K.add K.zero (K.mul (K.add s s) d)) (K.mul (K.add (K.add (K.add s s) s) (K.add (K.add s s) s)) d)) (K.mul (K.add (K.add (K.add (K.add s s) s) s) (K.add (K.add (K.add s s) s) s)) d)

include rt h1 ut uy hs in
/-- **the curl of the motion at the configuration and at the flat base** -/
theorem lq_d (d : R) (hl : ∀ a, Nb K O (l a) d) (q : A × A × A × A) : Nb K O (dd K (lq K (xy K t y) (rl K y l) q) (lq K t l q)) (e8 K s d) := by
  obtain ⟨a, b, c, e⟩ := q
  have x1 := u_xy K t y ut uy a
  have x2 := un_mul K _ _ x1 (u_xy K t y ut uy b)
  have t2 := un_mul K _ _ (ut a) (ut b)
  have t3 := un_mul K _ _ t2 (show qn K (qc K (t c)) = K.one by rw [qn_qc]; exact ut c)
  -- the first links
  have d1 : Nb K O (dd K (xy K t y a) (t a)) s := by
    have q := df_1 K O rt h1 (t a) (y a) (t a) K.zero s (uy a) (ut a) (dd_0 K O _) (hs a)
    have z : K.add K.zero s = s := by lib_ring
    rw [z] at q
    exact q
  have d2 : Nb K O (dd K (qm K (xy K t y a) (t b)) (qm K (t a) (t b))) s := by
    have q := df_m K O rt h1 (xy K t y a) (t b) (t a) (t b) s K.zero (ut b) (ut a) d1 (dd_0 K O _)
    have z : K.add s K.zero = s := by lib_ring
    rw [z] at q
    exact q
  have e2 : qm K (xy K t y a) (xy K t y b) = qm K (qm K (xy K t y a) (t b)) (y b) := (qm_assoc _ _ _ _).symm
  have d3 : Nb K O (dd K (qm K (xy K t y a) (xy K t y b)) (qm K (t a) (t b))) (K.add s s) := by
    rw [e2]
    exact df_1 K O rt h1 _ _ _ s s (uy b) t2 d2 (hs b)
  have d4 : Nb K O (dd K (qm K (qm K (xy K t y a) (xy K t y b)) (qc K (y c))) (qm K (t a) (t b))) (K.add (K.add s s) s) :=
    df_1 K O rt h1 _ _ _ _ s (u_qc K y uy c) t2 d3 (hs_c K O y s hs c)
  have e3 : qm K (qm K (xy K t y a) (xy K t y b)) (qc K (xy K t y c)) = qm K (qm K (qm K (xy K t y a) (xy K t y b)) (qc K (y c))) (qc K (t c)) := by
    unfold xy
    rw [qc_qm]
    exact (qm_assoc K _ _ _).symm
  have d5 : Nb K O (dd K (qm K (qm K (xy K t y a) (xy K t y b)) (qc K (xy K t y c))) (qm K (qm K (t a) (t b)) (qc K (t c)))) (K.add (K.add s s) s) := by
    rw [e3]
    have q := df_m K O rt h1 _ (qc K (t c)) (qm K (t a) (t b)) (qc K (t c)) _ K.zero (u_qc K t ut c) t2 d4 (dd_0 K O _)
    have z : K.add (K.add (K.add s s) s) K.zero = K.add (K.add s s) s := by lib_ring
    rw [z] at q
    exact q
  have d6 := df_1 K O rt h1 _ (qc K (y e)) _ _ s (u_qc K y uy e) t3 d5 (hs_c K O y s hs e)
  have x3 := un_mul K _ _ x2 (show qn K (qc K (xy K t y c)) = K.one by rw [qn_qc]; exact u_xy K t y ut uy c)
  -- the four terms
  have k1 : cj K (xy K t y a) (rl K y l a) = cj K (t a) (l a) := cj_y K y uy (t a) (l a) a
  have k2 : cj K (qm K (xy K t y a) (xy K t y b)) (rl K y l b) = cj K (qm K (xy K t y a) (t b)) (l b) := by
    rw [e2]
    exact cj_y K y uy _ (l b) b
  have k3 : cj K (qm K (xy K t y a) (xy K t y b)) (qc K (rl K y l c)) = cj K (qm K (qm K (xy K t y a) (xy K t y b)) (qc K (y c))) (qc K (l c)) := by
    rw [rl_c, cj_cj]
  have k4 : cj K (qm K (qm K (xy K t y a) (xy K t y b)) (qc K (xy K t y c))) (qc K (rl K y l e)) =
      cj K (qm K (qm K (qm K (xy K t y a) (xy K t y b)) (qc K (xy K t y c))) (qc K (y e))) (qc K (l e)) := by
    rw [rl_c, cj_cj]
  show Nb K O (dd K (qa K (qa K (qa K (qa K (FixBase.z0 K) (cj K (xy K t y a) (rl K y l a))) (cj K (qm K (xy K t y a) (xy K t y b)) (rl K y l b))) (cj K (qm K (xy K t y a) (xy K t y b)) (qc K (rl K y l c))))
      (cj K (qm K (qm K (xy K t y a) (xy K t y b)) (qc K (xy K t y c))) (qc K (rl K y l e))))
    (qa K (qa K (qa K (qa K (FixBase.z0 K) (cj K (t a) (l a))) (cj K (qm K (t a) (t b)) (l b))) (cj K (qm K (t a) (t b)) (qc K (l c)))) (cj K (qm K (qm K (t a) (t b)) (qc K (t c))) (qc K (l e))))) _
  rw [k1, k2, k3, k4, dd_a, dd_a, dd_a]
  exact nb_add K O rt _ _ _ _ (nb_add K O rt _ _ _ _ (nb_add K O rt _ _ _ _ (dd_0 K O _) (cj_d K O rt h1 _ _ _ _ d (un_mul K _ _ x1 (ut b)) t2 d2 (hl b)))
    (cj_d K O rt h1 _ _ _ _ d (un_mul K _ _ x2 (u_qc K y uy c)) t2 d4 (nb_qc K O _ _ (hl c)))) (cj_d K O rt h1 _ _ _ _ d (un_mul K _ _ x3 (u_qc K y uy e)) t3 d6 (nb_qc K O _ _ (hl e)))

/-- four times s -/
def s4 (s : R) : R := K.add (K.add (K.add s s) s) s

include rt h1 ut uy hs in
/-- **the plaquette of the configuration** -/
theorem pl_n (q : A × A × A × A) (f : plq K t q = qo K) : Nb K O (m1 K (plq K (xy K t y) q)) (s4 K s) := by
  obtain ⟨a, b, c, e⟩ := q
  have t2 := un_mul K _ _ (ut a) (ut b)
  have t3 := un_mul K _ _ t2 (show qn K (qc K (t c)) = K.one by rw [qn_qc]; exact ut c)
  have ds : ∀ i, Nb K O (dd K (xy K t y i) (t i)) s := fun i => by
    have q := df_1 K O rt h1 (t i) (y i) (t i) K.zero s (uy i) (ut i) (dd_0 K O _) (hs i)
    have z : K.add K.zero s = s := by lib_ring
    rw [z] at q
    exact q
  have dc : ∀ i, Nb K O (dd K (qc K (xy K t y i)) (qc K (t i))) s := fun i => by
    rw [dd_c]
    exact nb_qc K O _ _ (ds i)
  have uc : ∀ i, qn K (qc K (xy K t y i)) = K.one := fun i => by
    rw [qn_qc]
    exact u_xy K t y ut uy i
  have r := df_m K O rt h1 _ _ _ _ _ _ (uc e) t3 (df_m K O rt h1 _ _ _ _ _ _ (uc c) t2 (df_m K O rt h1 _ _ _ _ _ _ (u_xy K t y ut uy b) (ut a) (ds a) (ds b)) (dc c)) (dc e)
  have g : m1 K (plq K (xy K t y) (a, b, c, e)) = dd K (plq K (xy K t y) (a, b, c, e)) (plq K t (a, b, c, e)) := by
    rw [f]
    rfl
  rw [g]
  exact r

variable (b : R) (b0 : O.le K.zero b) (hc : ∀ a, Sm K O b (c a)) (cc d : R) (hcl : ∀ a, Nb K O (qa K (m1 K (c a)) (qg K (l a))) cc) (hl : ∀ a, Nb K O (l a) d)

/-- the first order: the curl at the flat base and the curvature -/
def fr (q : A × A × A × A) : H4 R := qa K (lq K t l q) (m1 K (plq K (xy K t y) q))
/-- the error -/
def ec (b s cc d : R) : R := K.add (e1 K b (s4 K s)) (K.add (f4 K cc) (e8 K s d))

/-- three differences in a row -/
theorem ch (m u w z p : H4 R) : dd K m (qa K z p) = qa K (dd K m (qa K u p)) (qa K (dd K u w) (dd K w z)) := by
  cases m with | mk m0 v =>
  cases v
  cases u with | mk u0 v =>
  cases v
  cases w with | mk w0 v =>
  cases v
  cases z with | mk z0 v =>
  cases v
  cases p with | mk p0 v =>
  cases v
  apply h4_ext <;> (dsimp only [dd, qa, qg, ad, ng]; lib_ring)

include rt h1 ut uy hs b0 hc hcl hl in
/-- **the moved plaquette and its first order** -/
theorem core (q : A × A × A × A) (f : plq K t q = qo K) : dfp K t (fun a => qm K (c a) (y a)) q = qn K (m1 K (plq K (mv K t (fun a => qm K (c a) (y a))) q)) ∧
    Nb K O (dd K (m1 K (plq K (mv K t (fun a => qm K (c a) (y a))) q)) (fr K t y l q)) (ec K b s cc d) := by
  have ux := u_xy K t y ut uy
  have hg : ∀ a, Sm K O b (rg K y c a) := fun a => sm_cj K O b _ _ (u_qc K y uy a) (hc a)
  have hp := pl_n K O rt h1 t y ut uy s hs q f
  have m : ∀ p : A × A × A × A, plq K (mv K (xy K t y) (rg K y c)) p = plq K (mv K t (fun a => qm K (c a) (y a))) p := fun p => by
    unfold plq
    rw [mv_e K t y c uy, mv_e K t y c uy, mv_e K t y c uy, mv_e K t y c uy]
  obtain ⟨_, n⟩ := PlaqBack.core K O rt h1 b (s4 K s) b0 (xy K t y) (rg K y c) ux hg q hp
  rw [m] at n
  have um : ∀ a, qn K (mv K t (fun a => qm K (c a) (y a)) a) = K.one := fun a => un_mul K _ _ (ut a) (un_mul K _ _ (hc a).un (uy a))
  refine ⟨(qn_m1 K _ (PlaqBack.plq_un K _ um q)).symm, ?_⟩
  have n0 : O.le K.zero (e1 K b (s4 K s)) := nn_add K O _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 16) (O.mul_nonneg _ _ b0 b0)) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 4) b0) hp.1)
  have li := FixBase.lin K O rt (xy K t y) (rg K y c) (rl K y l) ux cc (fun a => by
    show Nb K O (qa K (m1 K (cj K (qc K (y a)) (c a))) (qg K (cj K (qc K (y a)) (l a)))) cc
    rw [FixBase.cj_df K _ _ _ (u_qc K y uy a)]
    exact cj_nb K O _ _ _ (u_qc K y uy a) (hcl a)) q
  have ld := lq_d K O rt h1 t y l ut uy s hs d hl q
  unfold fr
  rw [ch K _ (cu K (hh K (xy K t y) (rg K y c) q)) (lq K (xy K t y) (rl K y l) q)]
  exact nb_add K O rt _ _ _ _ ⟨n0, n⟩ (nb_add K O rt _ _ _ _ li ld)

variable (a : R) (a0 : O.le K.zero a)

include rt h1 ut uy hs b0 hc hcl hl a0 in
/-- **the first order from above by the defect** -/
theorem lo (q : A × A × A × A) (f : plq K t q = qo K) : O.le (K.mul a (qn K (fr K t y l q))) (K.add (K.mul (K.add a (K.mul a a)) (dfp K t (fun a => qm K (c a) (y a)) q)) (K.mul (K.add K.one a) (K.mul (ec K b s cc d) (ec K b s cc d)))) := by
  obtain ⟨e, n⟩ := core K O rt h1 t y c l ut uy s hs b b0 hc cc d hcl hl q f
  have c' := cross K O a (m1 K (plq K (mv K t (fun a => qm K (c a) (y a))) q)) (qa K (fr K t y l q) (qg K (m1 K (plq K (mv K t (fun a => qm K (c a) (y a))) q))))
  rw [bk, ← e, qn_sw] at c'
  have d' := O.mul_nonneg _ _ (nn_add K O _ _ h1 a0) (to_sub K O _ _ n.2)
  refine O.le_trans _ _ _ c' (of_cert K O _ _ _ d' ?_)
  unfold dd
  generalize qn K (qa K (m1 K (plq K (mv K t (fun a => qm K (c a) (y a))) q)) (qg K (fr K t y l q))) = z
  generalize ec K b s cc d = er
  generalize dfp K t (fun a => qm K (c a) (y a)) q = w
  lib_ring

include rt h1 ut uy hs b0 hc hcl hl a0 in
/-- the same for the sum over a list of plaquettes -/
theorem slo (P : List (A × A × A × A)) (f : ∀ q, q ∈ P → plq K t q = qo K) :
    O.le (K.mul a (GaussSum.sm K (fun q => qn K (fr K t y l q)) P)) (K.add (K.mul (K.add a (K.mul a a)) (GaussSum.sm K (dfp K t (fun a => qm K (c a) (y a))) P)) (K.mul (cN K P.length) (K.mul (K.add K.one a) (K.mul (ec K b s cc d) (ec K b s cc d))))) :=
  PlaqQuad.sums K O _ _ _ _ _ P (fun q hq => lo K O rt h1 t y c l ut uy s hs b b0 hc cc d hcl hl a a0 q (f q hq))
end

end BaseCrv
#print axioms BaseCrv.dd_m
#print axioms BaseCrv.df_m
#print axioms BaseCrv.dd_0
#print axioms BaseCrv.dd_c
#print axioms BaseCrv.df_1
#print axioms BaseCrv.cj_dd
#print axioms BaseCrv.cj_d
#print axioms BaseCrv.cj_cj
#print axioms BaseCrv.dd_a
#print axioms BaseCrv.mv_e
#print axioms BaseCrv.u_xy
#print axioms BaseCrv.u_qc
#print axioms BaseCrv.cj_y
#print axioms BaseCrv.rl_c
#print axioms BaseCrv.hs_c
#print axioms BaseCrv.lq_d
#print axioms BaseCrv.pl_n
#print axioms BaseCrv.ch
#print axioms BaseCrv.core
#print axioms BaseCrv.lo
#print axioms BaseCrv.slo

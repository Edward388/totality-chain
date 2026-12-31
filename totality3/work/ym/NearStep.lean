/-
  ym/NearStep — T45, CL1-b3 (Band0, region of BandP, step 47m-12o): in a step of small energy no link moves far.
  The root is fixed (h_m = 1) and the tree links are near 1 in both slices, not exactly 1 as in ym/GaugeNear.
    hh       the time links at the ends of a tree link differ by at most r + 2 σ
    near     **if every time plaquette has size ≤ r and the tree links have distance ≤ σ from 1 then |h_v - 1| ≤ m (r + 2 σ) and |x_l - y_l| ≤ r + 2 m (r + 2 σ)**
    base     the same distance for the links over a base X
    en_t en_b en_n   each time plaquette, space plaquette and tree link has at most the energy of the step
  So the paths of a kernel cut at a small energy stay near their first point for a number of steps (the sets P_t of ym/CutOw.reach).
  Lean 4 core only, no axioms.
-/
import ym.CutOw
import ym.EnBase
import ym.GaugeNear

namespace NearStep

section
open YMChain QBinom UVRec TwistGap SheetSum RectStokes PlaqMove PathShift
open SU2Char (cN)
open GaugeNear (di di_tr di_0)
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem di_l (p a b : H4 R) (hp : qn K p = K.one) : qn K (di K (qm K p a) (qm K p b)) = qn K (di K a b) := by
  have e : di K (qm K p a) (qm K p b) = qm K p (di K a b) := by
    apply h4_ext <;>
    · cases a with | mk a0 v =>
      cases v
      cases b with | mk b0 u =>
      cases u
      cases p with | mk p0 w =>
      cases w
      dsimp only [di, qa, qg, qm, dot, cr, sc, ad, ng]
      lib_ring
  rw [e, SheetSum.qn_mul, hp, K.one_mul]
theorem di_r (p a b : H4 R) (hp : qn K p = K.one) : qn K (di K (qm K a p) (qm K b p)) = qn K (di K a b) := by
  have e : di K (qm K a p) (qm K b p) = qm K (di K a b) p := by
    apply h4_ext <;>
    · cases a with | mk a0 v =>
      cases v
      cases b with | mk b0 u =>
      cases u
      cases p with | mk p0 w =>
      cases w
      dsimp only [di, qa, qg, qm, dot, cr, sc, ad, ng]
      lib_ring
  rw [e, SheetSum.qn_mul, hp, K.mul_comm, K.one_mul]
theorem di_s (a b : H4 R) : qn K (di K a b) = qn K (di K b a) := by
  cases a with | mk a0 v =>
  cases v
  cases b with | mk b0 u =>
  cases u
  dsimp only [di, qa, qg, qn, nr, dot, ad, ng]
  lib_ring
theorem di_c (a : H4 R) : qn K (di K (qc K a) (qo K)) = qn K (di K a (qo K)) := by
  cases a with | mk a0 v =>
  cases v
  dsimp only [di, qa, qg, qn, qc, qo, nr, dot, ad, ng]
  lib_ring

theorem nb_e {a b : H4 R} {c : R} (e : qn K a = qn K b) (h : Nb K O b c) : Nb K O a c := ⟨h.1, by rw [e]; exact h.2⟩

variable (rt : Rt K O)
include rt in
theorem tri (a b c : H4 R) (r1 r2 : R) (h : Nb K O (di K a b) r1) (k : Nb K O (di K b c) r2) : Nb K O (di K a c) (K.add r1 r2) := by
  have g := nb_add K O rt _ _ _ _ h k
  rw [di_tr] at g
  exact g

include rt in
/-- **the ends of a tree link** -/
theorem hh (x y p q : H4 R) (hp : qn K p = K.one) (hq : qn K q = K.one) (r σ : R) (h : Nb K O (di K x (qm K (qm K p y) (qc K q))) r) (hx : Nb K O (di K x (qo K)) σ) (hy : Nb K O (di K y (qo K)) σ) :
    Nb K O (di K p q) (K.add r (K.add σ σ)) := by
  have hc : qn K (qc K q) = K.one := (qn_qc K q).trans hq
  have a1 : Nb K O (di K (qm K (qm K p (qo K)) (qc K q)) (qm K (qm K p y) (qc K q))) σ := nb_e K O (by rw [di_r K _ _ _ hc, di_l K _ _ _ hp, di_s]) hy
  have a2 : Nb K O (di K (qm K (qm K p y) (qc K q)) x) r := nb_e K O (di_s K _ _) h
  have a3 := tri K O rt _ _ _ _ _ (tri K O rt _ _ _ _ _ a1 a2) hx
  have e1 : K.add (K.add σ r) σ = K.add r (K.add σ σ) := by lib_ring
  rw [e1] at a3
  refine nb_e K O ?_ a3
  rw [← di_r K (qc K q) p q hc, qm_one]
  have e2 : qm K q (qc K q) = qo K := by
    have g := inv_l K (qc K q) hc
    have e3 : qc K (qc K q) = q := by
      cases q with | mk w v =>
      cases v
      apply h4_ext <;> (dsimp only [qc, ng]; try lib_ring)
    rw [e3] at g
    exact g
  rw [e2]

section
variable (h1 : O.le K.zero K.one) (m : Nat) (s t : Nat → Nat) (hs : ∀ i, i < m → s i = i) (ht : ∀ i, i < m → i < t i ∧ t i ≤ m) (L : List Nat) (hL : ∀ i, i < m → i ∈ L) (hT : ∀ l, l ∈ L → s l ≤ m ∧ t l ≤ m)
  (h x y : Nat → H4 R) (uh : ∀ v, qn K (h v) = K.one) (uy : ∀ l, qn K (y l) = K.one) (hm : h m = qo K) (r σ : R)
  (hr : ∀ l, l ∈ L → Nb K O (di K (x l) (qm K (qm K (h (s l)) (y l)) (qc K (h (t l))))) r) (hx : ∀ i, i < m → Nb K O (di K (x i) (qo K)) σ) (hy : ∀ i, i < m → Nb K O (di K (y i) (qo K)) σ)

include rt h1 hs ht hL uh hm hr hx hy in
/-- **the time links** -/
theorem nh (v : Nat) (hv : v ≤ m) (r0 : O.le K.zero r) (σ0 : O.le K.zero σ) : Nb K O (di K (h v) (qo K)) (K.mul (cN K m) (K.add r (K.add σ σ))) := by
  have c := GaugeNear.chain K O rt h1 m t ht h (K.add r (K.add σ σ)) (nn_add K O _ _ r0 (nn_add K O _ _ σ0 σ0)) (fun i hi => by
    have g := hr i (hL i hi)
    rw [hs i hi] at g
    exact hh K O rt _ _ _ _ (uh _) (uh _) r σ g (hx i hi) (hy i hi)) m v hv (Nat.le_add_left m v)
  rw [hm] at c
  exact c

include rt h1 hs ht hL hT uh uy hm hr hx hy in
/-- **the links of the slices** -/
theorem near (r0 : O.le K.zero r) (σ0 : O.le K.zero σ) (l : Nat) (hl : l ∈ L) :
    Nb K O (di K (x l) (y l)) (K.add r (K.add (K.mul (cN K m) (K.add r (K.add σ σ))) (K.mul (cN K m) (K.add r (K.add σ σ))))) := by
  have n1 := nh K O rt h1 m s t hs ht L hL h x y uh hm r σ hr hx hy (s l) (hT l hl).1 r0 σ0
  have n2 := nh K O rt h1 m s t hs ht L hL h x y uh hm r σ hr hx hy (t l) (hT l hl).2 r0 σ0
  have hc : qn K (qc K (h (t l))) = K.one := (qn_qc K _).trans (uh _)
  have a1 : Nb K O (di K (qm K (qm K (h (s l)) (y l)) (qc K (h (t l)))) (qm K (qm K (qo K) (y l)) (qc K (h (t l))))) (K.mul (cN K m) (K.add r (K.add σ σ))) :=
    nb_e K O (by rw [di_r K _ _ _ hc, di_r K _ _ _ (uy l)]) n1
  have a2 : Nb K O (di K (qm K (qm K (qo K) (y l)) (qc K (h (t l)))) (y l)) (K.mul (cN K m) (K.add r (K.add σ σ))) := by
    refine nb_e K O ?_ n2
    rw [one_qm K]
    have e := di_l K (y l) (qc K (h (t l))) (qo K) (uy l)
    rw [qm_one] at e
    rw [e, di_c]
  exact tri K O rt _ _ _ _ _ (hr l hl) (tri K O rt _ _ _ _ _ a1 a2)
end

/-- the distance over a base -/
theorem base (X a b : H4 R) (c : R) (hX : qn K X = K.one) (h : Nb K O (di K a b) c) : Nb K O (di K (qm K (qc K X) a) (qm K (qc K X) b)) c :=
  nb_e K O (di_l K _ _ _ ((qn_qc K X).trans hX)) h
end

section
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open TwistGap (V3 H4 qn qm qc)
open GaussSum CellLoss
open SliceGp (Cf vl vl_un)
open StepForm (Ix cfg tq px py Ts Mc)
open FlatStep (pl)
open ShiftNear (im)
open EnBase (Cp E0)
open GaugeNear (di)
open SU2Char (cN)

variable (nl m : Nat) (a b n : Q) (s t : Nat → Nat) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (Tr : List Nat)
  (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (n0 : ratO.le ratR.zero n) (x y : Cp nl m)

/-- the links of a step -/
def cf : Ix → H4 Q := cfg (vl ratR m y.1) (vl ratR nl x.2) (vl ratR nl y.2)
/-- twice the defect of a plaquette -/
def df (p : Ix × Ix × Ix × Ix) : Q := ratR.add (ratR.add ratR.one (ratR.neg (pl ratR (cf nl m x y) p))) (ratR.add ratR.one (ratR.neg (pl ratR (cf nl m x y) p)))

theorem df_nn (p : Ix × Ix × Ix × Ix) : ratO.le ratR.zero (df nl m x y p) := by
  have u : ∀ i, qn ratR (cf nl m x y i) = ratR.one := fun i => match i with
    | Sum.inl v => vl_un ratR m y.1 v
    | Sum.inr (Sum.inl l) => vl_un ratR nl x.2 l
    | Sum.inr (Sum.inr l) => vl_un ratR nl y.2 l
  have uq : ∀ z : H4 Q, qn ratR z = ratR.one → qn ratR (qc ratR z) = ratR.one := fun z h => (RectStokes.qn_qc ratR z).trans h
  have um := RectStokes.un_mul ratR
  have w := (TrunStep.wb _ (um _ _ (um _ _ (um _ _ (u p.1) (u p.2.1)) (uq _ (u p.2.2.1))) (uq _ (u p.2.2.2)))).2
  exact nn_add ratR ratO _ _ w w

/-- the energy as a sum of defects -/
theorem en_s : E0 nl m a b n s t L P Tr x y =
    ratR.add (ratR.add (ratR.mul a (sm ratR (fun l => df nl m x y (tq s t l)) L)) (ratR.mul b (ratR.add (sm ratR (fun p => df nl m x y (px p)) P) (sm ratR (fun p => df nl m x y (py p)) P))))
      (ratR.mul n (ratR.add (sm ratR (fun i => qn ratR (im ratR (vl ratR nl x.2 i))) Tr) (sm ratR (fun i => qn ratR (im ratR (vl ratR nl y.2 i))) Tr))) := by
  have e : ∀ {A : Type} (g : A → Ix × Ix × Ix × Ix) (M : List A), sm ratR (fun p => df nl m x y (g p)) M =
      ratR.add (ratR.add (cN ratR M.length) (ratR.neg (sm ratR (pl ratR (cf nl m x y)) (M.map g)))) (ratR.add (cN ratR M.length) (ratR.neg (sm ratR (pl ratR (cf nl m x y)) (M.map g)))) := fun g M => by
    rw [StepForm.sm_map]
    exact StepForm.two ratR (fun p => pl ratR (cf nl m x y) (g p)) M
  rw [e, e, e]
  unfold EnBase.E0 StepForm.Ts StepForm.Mc cf
  generalize sm ratR (pl ratR (cfg (vl ratR m y.1) (vl ratR nl x.2) (vl ratR nl y.2))) (L.map (tq s t)) = x1
  generalize sm ratR (pl ratR (cfg (vl ratR m y.1) (vl ratR nl x.2) (vl ratR nl y.2))) (P.map px) = x2
  generalize sm ratR (pl ratR (cfg (vl ratR m y.1) (vl ratR nl x.2) (vl ratR nl y.2))) (P.map py) = x3
  generalize sm ratR (fun i => qn ratR (im ratR (vl ratR nl x.2 i))) Tr = x4
  generalize sm ratR (fun i => qn ratR (im ratR (vl ratR nl y.2 i))) Tr = x5
  generalize cN ratR L.length = x6
  generalize cN ratR P.length = x7
  lib_ring

theorem s_nn {A : Type} (f : A → Q) (h : ∀ z, ratO.le ratR.zero (f z)) (M : List A) : ratO.le ratR.zero (sm ratR f M) := sm_nn ratR ratO f M (fun z _ => h z)

include a0 b0 n0 in
/-- **a time plaquette** -/
theorem en_t (l : Nat) (hl : l ∈ L) : ratO.le (ratR.mul a (df nl m x y (tq s t l))) (E0 nl m a b n s t L P Tr x y) := by
  rw [en_s]
  have k := BaseNear.mem_le (fun l => df nl m x y (tq s t l)) (fun l => df_nn nl m x y _) L l hl
  have q1 := s_nn (fun p => df nl m x y (px p)) (fun p => df_nn nl m x y _) P
  have q2 := s_nn (fun p => df nl m x y (py p)) (fun p => df_nn nl m x y _) P
  have q3 := s_nn (fun i => qn ratR (im ratR (vl ratR nl x.2 i))) (fun i => PlaqQuad.qn0 ratR ratO _) Tr
  have q4 := s_nn (fun i => qn ratR (im ratR (vl ratR nl y.2 i))) (fun i => PlaqQuad.qn0 ratR ratO _) Tr
  exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ a0 (to_sub ratR ratO _ _ k)) (ratO.mul_nonneg _ _ b0 (nn_add ratR ratO _ _ q1 q2))) (ratO.mul_nonneg _ _ n0 (nn_add ratR ratO _ _ q3 q4))) (by
    generalize sm ratR (fun l => df nl m x y (tq s t l)) L = x1
    generalize sm ratR (fun p => df nl m x y (px p)) P = x2
    generalize sm ratR (fun p => df nl m x y (py p)) P = x3
    generalize sm ratR (fun i => qn ratR (im ratR (vl ratR nl x.2 i))) Tr = x4
    generalize sm ratR (fun i => qn ratR (im ratR (vl ratR nl y.2 i))) Tr = x5
    generalize df nl m x y (tq s t l) = x6
    lib_ring)

include a0 b0 n0 in
/-- **the space plaquettes of both slices** -/
theorem en_b (p : Nat × Nat × Nat × Nat) (hp : p ∈ P) : ratO.le (ratR.mul b (ratR.add (df nl m x y (px p)) (df nl m x y (py p)))) (E0 nl m a b n s t L P Tr x y) := by
  rw [en_s]
  have k1 := BaseNear.mem_le (fun p => df nl m x y (px p)) (fun l => df_nn nl m x y _) P p hp
  have k2 := BaseNear.mem_le (fun p => df nl m x y (py p)) (fun l => df_nn nl m x y _) P p hp
  have q1 := s_nn (fun l => df nl m x y (tq s t l)) (fun p => df_nn nl m x y _) L
  have q3 := s_nn (fun i => qn ratR (im ratR (vl ratR nl x.2 i))) (fun i => PlaqQuad.qn0 ratR ratO _) Tr
  have q4 := s_nn (fun i => qn ratR (im ratR (vl ratR nl y.2 i))) (fun i => PlaqQuad.qn0 ratR ratO _) Tr
  exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ a0 q1) (ratO.mul_nonneg _ _ b0 (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ k1) (to_sub ratR ratO _ _ k2)))) (ratO.mul_nonneg _ _ n0 (nn_add ratR ratO _ _ q3 q4))) (by
    generalize sm ratR (fun l => df nl m x y (tq s t l)) L = x1
    generalize sm ratR (fun p => df nl m x y (px p)) P = x2
    generalize sm ratR (fun p => df nl m x y (py p)) P = x3
    generalize sm ratR (fun i => qn ratR (im ratR (vl ratR nl x.2 i))) Tr = x4
    generalize sm ratR (fun i => qn ratR (im ratR (vl ratR nl y.2 i))) Tr = x5
    generalize df nl m x y (px p) = x6
    generalize df nl m x y (py p) = x7
    lib_ring)

include a0 b0 n0 in
/-- **the tree links of both slices** -/
theorem en_n (i : Nat) (hi : i ∈ Tr) : ratO.le (ratR.mul n (ratR.add (qn ratR (im ratR (vl ratR nl x.2 i))) (qn ratR (im ratR (vl ratR nl y.2 i))))) (E0 nl m a b n s t L P Tr x y) := by
  rw [en_s]
  have k1 := BaseNear.mem_le (fun i => qn ratR (im ratR (vl ratR nl x.2 i))) (fun i => PlaqQuad.qn0 ratR ratO _) Tr i hi
  have k2 := BaseNear.mem_le (fun i => qn ratR (im ratR (vl ratR nl y.2 i))) (fun i => PlaqQuad.qn0 ratR ratO _) Tr i hi
  have q0 := s_nn (fun l => df nl m x y (tq s t l)) (fun p => df_nn nl m x y _) L
  have q1 := s_nn (fun p => df nl m x y (px p)) (fun p => df_nn nl m x y _) P
  have q2 := s_nn (fun p => df nl m x y (py p)) (fun p => df_nn nl m x y _) P
  exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ a0 q0) (ratO.mul_nonneg _ _ b0 (nn_add ratR ratO _ _ q1 q2))) (ratO.mul_nonneg _ _ n0 (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ k1) (to_sub ratR ratO _ _ k2)))) (by
    generalize sm ratR (fun l => df nl m x y (tq s t l)) L = x1
    generalize sm ratR (fun p => df nl m x y (px p)) P = x2
    generalize sm ratR (fun p => df nl m x y (py p)) P = x3
    generalize sm ratR (fun i => qn ratR (im ratR (vl ratR nl x.2 i))) Tr = x4
    generalize sm ratR (fun i => qn ratR (im ratR (vl ratR nl y.2 i))) Tr = x5
    generalize qn ratR (im ratR (vl ratR nl x.2 i)) = x6
    generalize qn ratR (im ratR (vl ratR nl y.2 i)) = x7
    lib_ring)

/-- the defect of a time plaquette is a distance -/
theorem df_t (l : Nat) : df nl m x y (tq s t l) = qn ratR (di ratR (vl ratR nl x.2 l) (qm ratR (qm ratR (vl ratR m y.1 (s l)) (vl ratR nl y.2 l)) (qc ratR (vl ratR m y.1 (t l))))) := by
  have uq : ∀ z : H4 Q, qn ratR z = ratR.one → qn ratR (qc ratR z) = ratR.one := fun z h => (RectStokes.qn_qc ratR z).trans h
  have um := RectStokes.un_mul ratR
  refine Eq.trans ?_ (TimeQuad.qn_sb ratR _ _ (vl_un ratR nl x.2 l) (um _ _ (um _ _ (vl_un ratR m y.1 (s l)) (vl_un ratR nl y.2 l)) (uq _ (vl_un ratR m y.1 (t l))))).symm
  unfold df cf
  rw [StepForm.pl_t]
  rfl
end

end NearStep
#print axioms NearStep.di_l
#print axioms NearStep.di_r
#print axioms NearStep.di_s
#print axioms NearStep.di_c
#print axioms NearStep.nb_e
#print axioms NearStep.tri
#print axioms NearStep.hh
#print axioms NearStep.nh
#print axioms NearStep.near
#print axioms NearStep.base
#print axioms NearStep.df_nn
#print axioms NearStep.en_s
#print axioms NearStep.s_nn
#print axioms NearStep.en_t
#print axioms NearStep.en_b
#print axioms NearStep.en_n
#print axioms NearStep.df_t

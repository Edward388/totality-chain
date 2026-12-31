/-
  ym/BoxTurn — T45, CL1-b3 (Band0, region of BandP, step 47m-15co): **the action of the box at a point of one fixed grid is the action of ym/BoxLow at a turned base**.
  A point x moves every link of a configuration Y to the left by the Cayley point with half of the three numbers of the link; this motion does not know any base.
    comm     the torus passes through a Cayley point: the motion mv of ym/GridBox at a base in the torus is this fixed motion
    au_cy    the automorphism of ym/AxisTurn turns the numbers by the half turn of ym/HalfTurn
    Ad       the action of a configuration, a function of the traces of the plaquettes; Ad_au: it does not change under the automorphism
    turned   **Ad (the grid point x of Y) = Ac (y) (Ro x)**, y the configuration Y turned and seen from the base in the torus
  So ym/BoxUp applies to the cells of one grid with bases in different directions.  The choice of the cells is not carried out here; BandP, Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.BoxRot
import ym.BoxUp
import ym.TorBase

namespace BoxTurn

open YMChain QBinom UVRec TwistGap SheetSum PathShift
open TorCurl (tt n2 pm pc)
open CayLink (cy sv)

section
variable {R : Type} (K : DetChain.CRing R)

/-- a relation n = 1 used once -/
theorem rel (u v k n : R) (h : n = K.one) (e : u = K.add v (K.mul k (K.add K.one (K.neg n)))) : u = v := by
  rw [e, h]
  lib_ring

theorem nr_1 (r m : R × R) (c z : R) (h : n2 K r = K.one) :
    nr K ⟨K.mul c (pm K (pm K r r) m).1, K.mul c (pm K (pm K r r) m).2, z⟩ = nr K ⟨K.mul c m.1, K.mul c m.2, z⟩ := by
  refine Eq.trans (b := K.add (K.mul (K.mul c c) (K.mul (K.mul (n2 K r) (n2 K r)) (n2 K m))) (K.mul z z)) ?_ ?_
  · dsimp only [nr, dot, n2, pm]
    lib_ring
  · rw [h]
    dsimp only [nr, dot, n2]
    lib_ring

/-- **the torus passes through a Cayley point** -/
theorem comm (r m : R × R) (c z i : R) (h : n2 K r = K.one) :
    qm K (cy K ⟨K.mul c (pm K (pm K r r) m).1, K.mul c (pm K (pm K r r) m).2, z⟩ i) (tt K r) = qm K (tt K r) (cy K ⟨K.mul c m.1, K.mul c m.2, z⟩ i) := by
  unfold cy
  rw [nr_1 K r m c z h]
  generalize nr K ⟨K.mul c m.1, K.mul c m.2, z⟩ = N
  obtain ⟨p, s⟩ := r
  obtain ⟨m1, m2⟩ := m
  apply h4_ext
  · dsimp only [qm, tt, pm, dot, cr, TwistGap.sc, ad, ng]
    lib_ring
  · refine rel K _ _ (K.neg (K.mul (K.mul (K.add i i) c) (K.add (K.mul p m1) (K.neg (K.mul s m2))))) _ h ?_
    dsimp only [qm, tt, pm, n2, dot, cr, TwistGap.sc, ad, ng]
    lib_ring
  · refine rel K _ _ (K.neg (K.mul (K.mul (K.add i i) c) (K.add (K.mul p m2) (K.mul s m1)))) _ h ?_
    dsimp only [qm, tt, pm, n2, dot, cr, TwistGap.sc, ad, ng]
    lib_ring
  · dsimp only [qm, tt, pm, dot, cr, TwistGap.sc, ad, ng]
    lib_ring

end

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open HalfTurn (dt)
open AxisTurn (au)

/-- the half turn of a vector -/
def hv3 (a b t : Q) (w : V3 Q) : V3 Q :=
  ⟨ratR.add (ratR.mul a (dt a b t w.x w.y w.z)) (ratR.neg w.x), ratR.add (ratR.mul b (dt a b t w.x w.y w.z)) (ratR.neg w.y), ratR.add (dt a b t w.x w.y w.z) (ratR.neg w.z)⟩

section
variable (a b c i0 : Q) (hi : ratR.mul i0 (qn ratR (⟨ratR.zero, ⟨ratR.mul a c, ratR.mul b c, c⟩⟩ : H4 Q)) = ratR.one)
include hi

/-- the automorphism is the half turn -/
theorem au_h (s : Q) (w : V3 Q) : au ratR ⟨ratR.zero, ⟨ratR.mul a c, ratR.mul b c, c⟩⟩ i0 ⟨s, w⟩ = ⟨s, hv3 a b (ratR.mul i0 (ratR.mul c c)) w⟩ := by
  cases w with | mk x y z =>
  apply h4_ext
  · refine rel ratR _ _ (ratR.neg s) _ hi ?_
    dsimp only [au, FormBase.qs, hv3, dt, qm, qc, qn, nr, dot, cr, TwistGap.sc, ad, ng]
    lib_ring
  · refine rel ratR _ _ x _ hi ?_
    dsimp only [au, FormBase.qs, hv3, dt, qm, qc, qn, nr, dot, cr, TwistGap.sc, ad, ng]
    lib_ring
  · refine rel ratR _ _ y _ hi ?_
    dsimp only [au, FormBase.qs, hv3, dt, qm, qc, qn, nr, dot, cr, TwistGap.sc, ad, ng]
    lib_ring
  · refine rel ratR _ _ z _ hi ?_
    dsimp only [au, FormBase.qs, hv3, dt, qm, qc, qn, nr, dot, cr, TwistGap.sc, ad, ng]
    lib_ring

theorem h_nr (w : V3 Q) : nr ratR (hv3 a b (ratR.mul i0 (ratR.mul c c)) w) = nr ratR w := by
  have e := TorBase.au_v ⟨ratR.zero, ⟨ratR.mul a c, ratR.mul b c, c⟩⟩ i0 hi ⟨ratR.zero, w⟩
  rw [au_h a b c i0 hi] at e
  exact e

/-- **a Cayley point is turned** -/
theorem au_cy (w : V3 Q) (i : Q) : au ratR ⟨ratR.zero, ⟨ratR.mul a c, ratR.mul b c, c⟩⟩ i0 (cy ratR w i) = cy ratR (hv3 a b (ratR.mul i0 (ratR.mul c c)) w) i := by
  unfold cy
  rw [au_h a b c i0 hi, h_nr a b c i0 hi]
  generalize ratR.mul i0 (ratR.mul c c) = t
  generalize nr ratR w = N
  cases w with | mk x y z =>
  apply h4_ext <;> (dsimp only [hv3, dt]; try lib_ring)

theorem t_1 : ratR.mul (ratR.mul i0 (ratR.mul c c)) (ratR.add ratR.one (ratR.add (ratR.mul a a) (ratR.mul b b))) = ratR.one := by
  refine Eq.trans ?_ hi
  dsimp only [qn, nr, dot]
  lib_ring

end

/-! ## the action of a configuration -/

open GaussSum (sm)
open BoxPlq (PL D6 lb q1 sm_PL)
open HalfOb OrthSys OpHodge SiteForm GaugeLow BoxShift SiteOrd TreeAll FreeLnk AxOne GridBox
open BoxAt (nB tB')
open CurlMove (plq)

/-- 2 (1 − re P) -/
def df1 {A : Type} (L : A → H4 Q) (q : A × A × A × A) : Q := ratR.add (ratR.add ratR.one (ratR.neg (plq ratR L q).w)) (ratR.add ratR.one (ratR.neg (plq ratR L q).w))

/-- **the action of a configuration** -/
def Ad (i j : Nat) (L : Nat × Bx i j → H4 Q) : Q := sm ratR (df1 L) (PL (nB i j) (lb i j) D6)

theorem sm_cm {A : Type} (f g : A → Q) : ∀ l : List A, (∀ a, a ∈ l → f a = g a) → sm ratR f l = sm ratR g l
  | [], _ => rfl
  | a :: l, h => by
    show ratR.add (f a) (sm ratR f l) = ratR.add (g a) (sm ratR g l)
    rw [h a (List.Mem.head _), sm_cm f g l (fun b hb => h b (List.Mem.tail _ hb))]

theorem d6 (d : Nat × Nat) (h : d ∈ D6) : d.1 < 4 ∧ d.2 < 4 := by
  unfold D6 at h
  cases h with
  | head => exact ⟨by decide, by decide⟩
  | tail _ h =>
    cases h with
    | head => exact ⟨by decide, by decide⟩
    | tail _ h =>
      cases h with
      | head => exact ⟨by decide, by decide⟩
      | tail _ h =>
        cases h with
        | head => exact ⟨by decide, by decide⟩
        | tail _ h =>
          cases h with
          | head => exact ⟨by decide, by decide⟩
          | tail _ h =>
            cases h with
            | head => exact ⟨by decide, by decide⟩
            | tail _ h =>
              cases h

/-- the action sees the links in the four directions -/
theorem ad_cg (i j : Nat) (L L' : Nat × Bx i j → H4 Q) (h : ∀ d z, d < 4 → L (d, z) = L' (d, z)) : Ad i j L = Ad i j L' := by
  unfold Ad
  rw [sm_PL, sm_PL]
  refine sm_cm _ _ D6 (fun d hd => sm_cm _ _ _ (fun z _ => ?_))
  obtain ⟨h1, h2⟩ := d6 d hd
  unfold df1 plq q1
  dsimp only
  rw [h _ _ h1, h _ _ h2, h _ _ h1, h _ _ h2]

/-- **the action does not change under the automorphism** -/
theorem Ad_au (i j : Nat) (U : H4 Q) (k : Q) (hk : ratR.mul k (qn ratR U) = ratR.one) (L : Nat × Bx i j → H4 Q) : Ad i j (fun a => au ratR U k (L a)) = Ad i j L := by
  refine sm_cm _ _ _ (fun q _ => ?_)
  have e : plq ratR (fun a => au ratR U k (L a)) q = au ratR U k (plq ratR L q) := by
    unfold plq
    rw [AxisTurn.au_qc, AxisTurn.au_qc, AxisTurn.au_mul ratR U k hk, AxisTurn.au_mul ratR U k hk, AxisTurn.au_mul ratR U k hk]
  have w : (au ratR U k (plq ratR L q)).w = (plq ratR L q).w := by
    generalize plq ratR L q = p
    refine rel ratR _ _ (ratR.neg p.w) _ hk ?_
    cases U with | mk a0 v =>
    cases v
    cases p with | mk b0 u =>
    cases u
    dsimp only [au, FormBase.qs, qm, qc, qn, nr, dot, TwistGap.cr, TwistGap.sc, ad, ng]
    lib_ring
  unfold df1
  rw [e, w]

section
variable {i j : Nat} {T : Trs i j} (S : Sg T)

/-- half of the three numbers of a link -/
def hw (x : Nat → Q) (l : Nat × Bx i j) : V3 Q := ⟨ratR.mul hf (pf T x l).1, ratR.mul hf (pf T x l).2, ratR.mul hf (gB S (ca T x) l.1 l.2)⟩

/-- **the point x of the grid through the configuration Y** -/
def gp (x : Nat → Q) (Y : Nat × Bx i j → H4 Q) (l : Nat × Bx i j) : H4 Q := qm ratR (cy ratR (hw S x l) (invQ (sv ratR (hw S x l)))) (Y l)

variable (v0 v1 v2 v3 : Q × Q) (h0 : n2 ratR v0 = ratR.one) (h1 : n2 ratR v1 = ratR.one) (h2 : n2 ratR v2 = ratR.one) (h3 : n2 ratR v3 = ratR.one)

include h0 h1 h2 h3 in
/-- the fixed motion is the motion of ym/GridBox at a base in the torus -/
theorem at_t (x : Nat → Q) (l : Nat × Bx i j) :
    qm ratR (cy ratR (hw S x l) (invQ (sv ratR (hw S x l)))) (tt ratR (tB' i v0 j v1 v2 v3 l.1 l.2)) =
      qm ratR (tt ratR (tB' i v0 j v1 v2 v3 l.1 l.2)) (cy ratR (GridBox.mv S v0 v1 v2 v3 x l) (BoxLow.wt S v0 v1 v2 v3 x l)) := by
  have u := BoxAt.one i v0 j v1 v2 v3 h0 h1 h2 h3 l.1 l.2
  unfold BoxLow.wt GridBox.mv hw
  generalize tB' i v0 j v1 v2 v3 l.1 l.2 = r at u ⊢
  generalize pf T x l = q
  generalize gB S (ca T x) l.1 l.2 = g
  have e := FreeLnk.inv2 r q u
  unfold hv
  generalize pm ratR (pc ratR (pm ratR r r)) q = m at e ⊢
  subst e
  dsimp only
  have n := nr_1 ratR r m hf (ratR.mul hf g) u
  have n' : sv ratR ⟨ratR.mul hf (pm ratR (pm ratR r r) m).1, ratR.mul hf (pm ratR (pm ratR r r) m).2, ratR.mul hf g⟩ = sv ratR ⟨ratR.mul hf m.1, ratR.mul hf m.2, ratR.mul hf g⟩ := congrArg (ratR.add ratR.one) n
  rw [n']
  exact comm ratR r m hf (ratR.mul hf g) _ u

variable (a b c i0 : Q) (hi : ratR.mul i0 (qn ratR (⟨ratR.zero, ⟨ratR.mul a c, ratR.mul b c, c⟩⟩ : H4 Q)) = ratR.one)

/-- the numbers of a link are turned -/
theorem hw_ro (t : Q) (x : Nat → Q) (l : Nat × Bx i j) (hd : l.1 < 4) : hw S (BoxRot.Ro S a b t x) l = hv3 a b t (hw S x l) := by
  obtain ⟨m1, m2, m3⟩ := BoxRot.mot S a b t x l.1 hd l.2
  have e : (l.1, l.2) = l := rfl
  rw [e] at m1 m2 m3
  unfold hw
  rw [m1, m2, m3]
  generalize (pf T x l).1 = x1
  generalize (pf T x l).2 = x2
  generalize gB S (ca T x) l.1 l.2 = x3
  have v : ∀ p q : V3 Q, p.x = q.x → p.y = q.y → p.z = q.z → p = q := fun p q e1 e2 e3 => by
    cases p
    cases q
    dsimp only at e1 e2 e3
    rw [e1, e2, e3]
  apply v <;> (dsimp only [hv3, dt]; lib_ring)

/-- the configuration turned and seen from the base -/
def yt (U : H4 Q) (Y : Nat × Bx i j → H4 Q) (l : Nat × Bx i j) : H4 Q := qm ratR (qc ratR (tt ratR (tB' i v0 j v1 v2 v3 l.1 l.2))) (au ratR U i0 (Y l))

include h0 h1 h2 h3 hi in
/-- **the action at the point x of the grid through Y** -/
theorem turned (Y : Nat × Bx i j → H4 Q) (x : Nat → Q) :
    Ad i j (gp S x Y) = BoxLow.Ac S v0 v1 v2 v3 (yt v0 v1 v2 v3 i0 ⟨ratR.zero, ⟨ratR.mul a c, ratR.mul b c, c⟩⟩ Y) (BoxRot.Ro S a b (ratR.mul i0 (ratR.mul c c)) x) := by
  rw [← Ad_au i j _ i0 hi]
  refine ad_cg i j _ (FlatStep.mv ratR (fun l => tt ratR (tB' i v0 j v1 v2 v3 l.1 l.2)) (BoxNear.gg ratR (GridBox.mv S v0 v1 v2 v3 (BoxRot.Ro S a b (ratR.mul i0 (ratR.mul c c)) x)) (BoxLow.wt S v0 v1 v2 v3 (BoxRot.Ro S a b (ratR.mul i0 (ratR.mul c c)) x))
    (yt v0 v1 v2 v3 i0 ⟨ratR.zero, ⟨ratR.mul a c, ratR.mul b c, c⟩⟩ Y))) (fun d z hd => ?_)
  have u := (TorCurl.tt_u ratR _).trans (BoxAt.one i v0 j v1 v2 v3 h0 h1 h2 h3 d z)
  have k := at_t S v0 v1 v2 v3 h0 h1 h2 h3 (BoxRot.Ro S a b (ratR.mul i0 (ratR.mul c c)) x) (d, z)
  have nn : sv ratR (hw S (BoxRot.Ro S a b (ratR.mul i0 (ratR.mul c c)) x) (d, z)) = sv ratR (hw S x (d, z)) := by
    rw [hw_ro S a b _ x (d, z) hd]
    exact congrArg (ratR.add ratR.one) (h_nr a b c i0 hi _)
  rw [nn, hw_ro S a b _ x (d, z) hd] at k
  show au ratR _ i0 (qm ratR (cy ratR (hw S x (d, z)) (invQ (sv ratR (hw S x (d, z))))) (Y (d, z))) =
    qm ratR (tt ratR (tB' i v0 j v1 v2 v3 d z)) (qm ratR (cy ratR (GridBox.mv S v0 v1 v2 v3 (BoxRot.Ro S a b (ratR.mul i0 (ratR.mul c c)) x) (d, z)) (BoxLow.wt S v0 v1 v2 v3 (BoxRot.Ro S a b (ratR.mul i0 (ratR.mul c c)) x) (d, z)))
      (qm ratR (qc ratR (tt ratR (tB' i v0 j v1 v2 v3 d z))) (au ratR _ i0 (Y (d, z)))))
  dsimp only at k
  rw [← AxisTurn.au_mul ratR _ i0 hi, au_cy a b c i0 hi, ← RectStokes.qm_assoc ratR (tt ratR (tB' i v0 j v1 v2 v3 d z)), ← k, RectStokes.qm_assoc, ← RectStokes.qm_assoc ratR (tt ratR (tB' i v0 j v1 v2 v3 d z)), RectStokes.inv_r ratR _ u, RectStokes.one_qm]

end

end BoxTurn
#print axioms BoxTurn.rel
#print axioms BoxTurn.nr_1
#print axioms BoxTurn.comm
#print axioms BoxTurn.au_h
#print axioms BoxTurn.h_nr
#print axioms BoxTurn.au_cy
#print axioms BoxTurn.t_1
#print axioms BoxTurn.sm_cm
#print axioms BoxTurn.d6
#print axioms BoxTurn.ad_cg
#print axioms BoxTurn.Ad_au
#print axioms BoxTurn.at_t
#print axioms BoxTurn.hw_ro
#print axioms BoxTurn.turned

/-
  ym/BoxNear — T45, CL1-b3 (Band0, region of BandP, step 47m-15bu): the action of a box at a configuration moved by a point of the grid.
  The base is flat, with the links t(p_l) in the torus.  The link l is t(p_l) c(v_l) y_l: c(v_l) the point of Cayley with |v_l| ≤ r (the motion), y_l a unit
  quaternion with |y_l − 1| ≤ s (the configuration of the cell).
    co_pl    the coordinate 2 v + Im y of ym/ShiftCo has the plane part up v y and the axis part ax v y
    flat     a base with p_1 p_2 = p_4 p_3 has trivial plaquettes
    near     **|Σ 2 (1 − re P) − Σ |L|²| ≤ (number of plaquettes) · e(r, s)** for a list of plaquettes of this kind
    box      **for a periodic box the form is cB of the plane parts with the twists v² + cB of the axis parts without twist**, in coordinates affine in v
  e(r, s) = er b c d 0 of ym/FixBase with b = 2 r + s + 2 r s, c = 2 r s + 2 r² + s², d = 2 r + s: of third order in r and s.
  The gauge and the numbers of the sites in the lattice action are not treated here; BandP, Band0 and T45 stay open.
  Lean 4 core only, no axioms.
-/
import ym.BoxPlq
import ym.ShiftCo
import ym.PolyLoss

namespace BoxNear

open YMChain QBinom UVRec TwistGap SheetSum RectStokes PathShift PlaqMove FlatStep CurlMove
open SU2Char (cN)
open GaussSum (sm)
open PlaqQuad (dfp)
open RadMom (ab)
open CayLink (cy sv)
open TorCurl (pm n2 tt pc)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- the plane part of the coordinate -/
def up (v : V3 R) (y : H4 R) : R × R := (K.add (K.add v.x v.x) y.v.x, K.add (K.add v.y v.y) y.v.y)
/-- the axis part of the coordinate -/
def ax (v : V3 R) (y : H4 R) : R := K.add (K.add v.z v.z) y.v.z

theorem co_pl (v : V3 R) (y : H4 R) : ShiftCo.co K v y = TorCurl.pl K (up K v y) (ax K v y) := by
  apply h4_ext <;> (dsimp only [ShiftCo.co, ShiftCo.lv, ShiftCo.im, TorCurl.pl, up, ax, qa, ad]; try lib_ring)

variable {A : Type}

/-- **a flat base** -/
theorem flat (p : A → R × R) (h : ∀ i, n2 K (p i) = K.one) (q : A × A × A × A) (e : pm K (p q.1) (p q.2.1) = pm K (p q.2.2.2) (p q.2.2.1)) :
    m1 K (plq K (fun i => tt K (p i)) q) = FixBase.z0 K := by
  obtain ⟨a, b, c, d⟩ := q
  have e3 : pm K (pm K (p a) (p b)) (pc K (p c)) = p d := by
    rw [show pm K (p a) (p b) = pm K (p d) (p c) from e]
    exact TorCurl.pm_c K _ _ (h c)
  have f : plq K (fun i => tt K (p i)) (a, b, c, d) = qm K (qm K (qm K (tt K (p a)) (tt K (p b))) (qc K (tt K (p c)))) (qc K (tt K (p d))) := rfl
  rw [f, TorCurl.tt_m, TorCurl.tt_c, TorCurl.tt_m, e3, inv_r K _ ((TorCurl.tt_u K (p d)).trans (h d))]
  apply h4_ext <;> (dsimp only [m1, qa, qg, qo, FixBase.z0, ad, ng]; lib_ring)

/-- the sizes -/
def sb (r s : R) : R := K.add (K.add (K.add r r) s) (K.mul (K.add r r) s)
def sc (r s : R) : R := K.add (K.add (K.mul (K.add r r) s) (K.add (K.mul r r) (K.mul r r))) (K.mul s s)
def sd (r s : R) : R := K.add (K.add r r) s
/-- **the error of one plaquette** -/
def ee (r s : R) : R := FixBase.er K (sb K r s) (sc K r s) (sd K r s) K.zero

section
variable (rt : Rt K O) (h1 : O.le K.zero K.one) (p : A → R × R) (hp : ∀ i, n2 K (p i) = K.one)
variable (v : A → V3 R) (i : A → R) (r : R) (h : ∀ a, K.mul (sv K (v a)) (i a) = K.one) (i0 : ∀ a, O.le K.zero (i a)) (hr : O.le K.zero r) (hv : ∀ a, O.le (nr K (v a)) (K.mul r r))
variable (y : A → H4 R) (s : R) (u : ∀ a, qn K (y a) = K.one) (hs : ∀ a, Nb K O (m1 K (y a)) s) (s0 : O.le K.zero s)

/-- the moved configuration, relative to the base -/
def gg (a : A) : H4 R := qm K (cy K (v a) (i a)) (y a)

include rt h1 hp h i0 hr hv u hs s0 in
/-- **the action near the base** -/
theorem near (P : List (A × A × A × A)) (e : ∀ q, q ∈ P → pm K (p q.1) (p q.2.1) = pm K (p q.2.2.2) (p q.2.2.1)) :
    ab K O (K.add (sm K (dfp K (fun a => tt K (p a)) (gg K v i y)) P) (K.neg (sm K (FixBase.fq K (fun a => tt K (p a)) (fun a => TorCurl.pl K (up K (v a) (y a)) (ax K (v a) (y a)))) P)))
      (K.mul (cN K P.length) (ee K r s)) := by
  have b0 : O.le K.zero (sb K r s) := nn_add K O _ _ (nn_add K O _ _ (nn_add K O _ _ hr hr) s0) (O.mul_nonneg _ _ (nn_add K O _ _ hr hr) s0)
  refine FixBase.sum K O rt h1 (sb K r s) (sc K r s) (sd K r s) K.zero b0 _ _ _ (fun a => (TorCurl.tt_u K (p a)).trans (hp a)) (fun a => ⟨?_, ?_⟩) (fun a => ?_) (fun a => ?_) P (fun q hq => ?_)
  · show qn K (qm K (cy K (v a) (i a)) (y a)) = K.one
    rw [qn_mul, CayLink.cy_un K (v a) (i a) (h a), u a, K.one_mul]
  · exact ShiftCo.mv K O rt (v a) (i a) r (h a) (i0 a) hr (hv a) (y a) s (hs a)
  · have t := ShiftCo.er K O rt (v a) (i a) r (h a) (i0 a) hr (hv a) (y a) s (u a) (hs a)
    rw [co_pl] at t
    exact t
  · have t := ShiftCo.co_nb K O rt (v a) r hr (hv a) (y a) s (hs a)
    rw [co_pl] at t
    exact t
  · rw [flat K p hp q (e q hq)]
    refine ⟨O.le_refl _, ?_⟩
    have z : qn K (FixBase.z0 K) = K.mul K.zero K.zero := by
      dsimp only [qn, nr, dot, FixBase.z0]
      lib_ring
    rw [z]
    exact O.le_refl _
end

/-! ## the box -/

section
open LibRat LibRing Open.YangMillsC.RatORing
open OrthSys HalfOb BoxShift
open BoxAt (nB tB' u1)
open BoxPlq (PL D6 lb Aw Az)

/-- **the action of a box near a flat base** -/
theorem box (i j : Nat) (v0 v1 v2 v3 : Q × Q) (h0 : n2 ratR v0 = ratR.one) (h1 : n2 ratR v1 = ratR.one) (h2 : n2 ratR v2 = ratR.one) (h3 : n2 ratR v3 = ratR.one)
    (v : Nat × (Pt i × (Pt j × (Pt j × Pt j))) → V3 Q) (w : Nat × (Pt i × (Pt j × (Pt j × Pt j))) → Q) (r : Q) (h : ∀ a, ratR.mul (sv ratR (v a)) (w a) = ratR.one) (w0 : ∀ a, ratO.le ratR.zero (w a))
    (hr : ratO.le ratR.zero r) (hv : ∀ a, ratO.le (nr ratR (v a)) (ratR.mul r r))
    (y : Nat × (Pt i × (Pt j × (Pt j × Pt j))) → H4 Q) (s : Q) (u : ∀ a, qn ratR (y a) = ratR.one) (hs : ∀ a, Nb ratR ratO (m1 ratR (y a)) s) (s0 : ratO.le ratR.zero s) :
    ab ratR ratO (ratR.add (sm ratR (dfp ratR (fun a => tt ratR (tB' i v0 j v1 v2 v3 a.1 a.2)) (gg ratR v w y)) (PL (nB i j) (lb i j) D6))
      (ratR.neg (ratR.add (SiteForm.cB (s := OrthSys.sd (sp (ps i) (sp (ps j) (sp (ps j) (ps j)))) (sp (ps i) (sp (ps j) (sp (ps j) (ps j))))) (bU i (pm ratR v0 v0) j (pm ratR v1 v1) (pm ratR v2 v2) (pm ratR v3 v3)) 4
          (Aw (tB' i v0 j v1 v2 v3) (fun a => up ratR (v a) (y a))))
        (SiteForm.cB (s := OrthSys.sd (sp (ps i) (sp (ps j) (sp (ps j) (ps j)))) (sp (ps i) (sp (ps j) (sp (ps j) (ps j))))) (bU i u1 j u1 u1 u1) 4 (Az (fun a => ax ratR (v a) (y a)))))))
      (ratR.mul (cN ratR (PL (nB i j) (lb i j) D6).length) (ee ratR r s)) := by
  rw [← BoxPlq.box i j v0 v1 v2 v3 h0 h1 h2 h3]
  exact near ratR ratO PolyLoss.rtQ RootLow.o1 (fun a : Nat × (Pt i × (Pt j × (Pt j × Pt j))) => tB' i v0 j v1 v2 v3 a.1 a.2) (fun a => BoxAt.one i v0 j v1 v2 v3 h0 h1 h2 h3 a.1 a.2) v w r h w0 hr hv y s u hs s0 _
    (BoxPlq.PL_mem (nB i j) (lb i j) _ (fun d z => (BoxAt.flat i v0 j v1 v2 v3 d.1 d.2 z).2) D6)
end

end BoxNear
#print axioms BoxNear.co_pl
#print axioms BoxNear.flat
#print axioms BoxNear.near
#print axioms BoxNear.box

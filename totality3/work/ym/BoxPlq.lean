/-
  ym/BoxPlq — T45, CL1-b3 (Band0, region of BandP, step 47m-15bt): the form of ym/FixBase at a flat base of a box is the sum of two curl forms.
  The links are (i, z), i < 4 and z a site of ym/BoxAt; PL is the list of the plaquettes ((i, z), (j, z + i), (i, z + j), (j, z)) with i < j.
    li_b     the sites of the box in a list
    cb_e     **the curl form cB of ym/SiteForm is the sum over the plaquettes i < j of the squares of the curl**
    form     **at the base with the links t(r_i(z)), Σ_PL |L + (P₀ − 1)|² = cB of the plane parts with the twists r² + cB of the axis parts without twist**
    box      the same for the box of ym/BoxShift with the twists v_0, ..., v_3
  The coordinates of the plane are turned by r_i(z)², which does not change their length.  The gauge and the numbers of the sites in the lattice action are not
  treated here.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.BoxAt
import ym.SiteForm

namespace BoxPlq

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open OrthSys HalfOb BoxShift
open PivFun (su)
open GaussSum (sm)
open OpHodge (cu nm)
open TorCurl (pm pa pn n2 tt pl bb cw ca)
open BoxAt (pv u1 At Fl nB tB' cu_at nm_at)

/-! ## lists of sites -/

theorem sm_ap {Z : Type} (f : Z → Q) : ∀ l m : List Z, sm ratR f (l ++ m) = ratR.add (sm ratR f l) (sm ratR f m)
  | [], m => by
    show sm ratR f m = ratR.add ratR.zero (sm ratR f m)
    generalize sm ratR f m = x
    lib_ring
  | a :: l, m => by
    show ratR.add (f a) (sm ratR f (l ++ m)) = ratR.add (ratR.add (f a) (sm ratR f l)) (sm ratR f m)
    rw [sm_ap f l m]
    generalize sm ratR f l = x
    generalize sm ratR f m = y
    lib_ring

theorem sm_mp {Y Z : Type} (g : Y → Z) (f : Z → Q) : ∀ l : List Y, sm ratR f (l.map g) = sm ratR (fun y => f (g y)) l
  | [] => rfl
  | a :: l => congrArg (ratR.add (f (g a))) (sm_mp g f l)

theorem sm_ex {Z : Type} (f g : Z → Q) (h : ∀ z, f z = g z) : ∀ l : List Z, sm ratR f l = sm ratR g l
  | [] => rfl
  | a :: l => by
    show ratR.add (f a) (sm ratR f l) = ratR.add (g a) (sm ratR g l)
    rw [h a, sm_ex f g h l]

/-- l is a list of the points of s -/
def Li {Z : Type} (s : (Z → Q) → Q) (l : List Z) : Prop := ∀ f, s f = sm ratR f l

theorem li_d {Y : Type} {s : (Y → Q) → Q} (l : List Y) (hs : Li s l) : Li (sd s s) (l.map Sum.inl ++ l.map Sum.inr) := fun f => by
  show ratR.add (s (fun x => f (Sum.inl x))) (s (fun x => f (Sum.inr x))) = _
  rw [sm_ap, sm_mp, sm_mp, hs, hs]

def lp : (j : Nat) → List (Pt j)
  | 0 => [()]
  | j + 1 => (lp j).map Sum.inl ++ (lp j).map Sum.inr

theorem li_p : ∀ j, Li (ps j) (lp j)
  | 0 => fun f => by
    show f () = ratR.add (f ()) ratR.zero
    generalize f () = x
    lib_ring
  | j + 1 => li_d (lp j) (li_p j)

def lx {Y Z : Type} (m : List Z) : List Y → List (Y × Z)
  | [] => []
  | y :: l => m.map (fun z => (y, z)) ++ lx m l

theorem sm_lx {Y Z : Type} (m : List Z) (f : Y × Z → Q) : ∀ l : List Y, sm ratR f (lx m l) = sm ratR (fun y => sm ratR (fun z => f (y, z)) m) l
  | [] => rfl
  | y :: l => by
    show sm ratR f (m.map (fun z => (y, z)) ++ lx m l) = ratR.add (sm ratR (fun z => f (y, z)) m) (sm ratR (fun y => sm ratR (fun z => f (y, z)) m) l)
    rw [sm_ap, sm_mp, sm_lx m f l]

theorem li_x {Y Z : Type} {s : (Y → Q) → Q} {t : (Z → Q) → Q} (l : List Y) (m : List Z) (hs : Li s l) (ht : Li t m) : Li (sp s t) (lx m l) := fun f => by
  show s (fun x => t (fun y => f (x, y))) = _
  rw [hs, sm_lx]
  exact sm_ex _ _ (fun y => ht _) l

/-- the sites of the box -/
def lb (i j : Nat) : List (Pt i × (Pt j × (Pt j × Pt j))) := lx (lx (lx (lp j) (lp j)) (lp j)) (lp i)

theorem li_b (i j : Nat) : Li (sp (ps i) (sp (ps j) (sp (ps j) (ps j)))) (lb i j) := li_x _ _ (li_p i) (li_x _ _ (li_p j) (li_x _ _ (li_p j) (li_p j)))

/-! ## the plaquettes -/

section
variable {Z : Type} (nx : Nat → Z → Z)

/-- the plaquette at z in the directions d -/
def q1 (d : Nat × Nat) (z : Z) : (Nat × Z) × (Nat × Z) × (Nat × Z) × (Nat × Z) := ((d.1, z), (d.2, nx d.1 z), (d.1, nx d.2 z), (d.2, z))

def PL (L : List Z) : List (Nat × Nat) → List ((Nat × Z) × (Nat × Z) × (Nat × Z) × (Nat × Z))
  | [] => []
  | d :: D => L.map (q1 nx d) ++ PL L D

theorem sm_PL (L : List Z) (F : (Nat × Z) × (Nat × Z) × (Nat × Z) × (Nat × Z) → Q) : ∀ D, sm ratR F (PL nx L D) = sm ratR (fun d => sm ratR (fun z => F (q1 nx d z)) L) D
  | [] => rfl
  | d :: D => by
    show sm ratR F (L.map (q1 nx d) ++ PL nx L D) = ratR.add (sm ratR (fun z => F (q1 nx d z)) L) (sm ratR (fun d => sm ratR (fun z => F (q1 nx d z)) L) D)
    rw [sm_ap, sm_mp, sm_PL L F D]

theorem PL_mem (L : List Z) (Pr : (Nat × Z) × (Nat × Z) × (Nat × Z) × (Nat × Z) → Prop) (h : ∀ d z, Pr (q1 nx d z)) : ∀ D q, q ∈ PL nx L D → Pr q := by
  have m : ∀ d (L : List Z) (M : List ((Nat × Z) × (Nat × Z) × (Nat × Z) × (Nat × Z))), (∀ q, q ∈ M → Pr q) → ∀ q, q ∈ L.map (q1 nx d) ++ M → Pr q := by
    intro d L M hM
    induction L with
    | nil => exact hM
    | cons z L ih =>
      intro q hq
      cases hq with
      | head _ => exact h d z
      | tail _ g => exact ih q g
  intro D
  induction D with
  | nil => exact fun q hq => nomatch hq
  | cons d D ih => exact m d L _ ih
end

/-- the pairs of directions -/
def D6 : List (Nat × Nat) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

section
variable {X : Type} {s : (X → Q) → Q} (hs : Sm s) (U : Nat → (X → Q) → X → Q)

include hs in
theorem nm_sw (A : Nat → X → Q) (i j : Nat) : nm (s := s) (cu U A i j) = nm (s := s) (cu U A j i) := hs.ex _ _ (fun x => by
  unfold cu
  generalize OpHodge.df U i (A j) x = a
  generalize OpHodge.df U j (A i) x = b
  lib_ring)

include hs in
theorem nm_sm (A : Nat → X → Q) (i : Nat) : nm (s := s) (cu U A i i) = ratR.zero := by
  refine (hs.ex _ (fun x => ratR.mul ratR.zero (A i x)) (fun x => ?_)).trans ((hs.ml ratR.zero (A i)).trans ?_)
  · unfold cu
    generalize OpHodge.df U i (A i) x = a
    generalize A i x = b
    lib_ring
  · generalize s (A i) = a
    lib_ring

include hs in
/-- **the curl form as a sum over i < j** -/
theorem cb_e (A : Nat → X → Q) : SiteForm.cB (s := s) U 4 A = sm ratR (fun d => nm (s := s) (cu U A d.1 d.2)) D6 := by
  unfold SiteForm.cB D6
  show ratR.mul hf (ratR.add (ratR.add (nm (s := s) (cu U A 3 3)) (ratR.add (nm (s := s) (cu U A 3 2)) (ratR.add (nm (s := s) (cu U A 3 1)) (ratR.add (nm (s := s) (cu U A 3 0)) ratR.zero))))
    (ratR.add (ratR.add (nm (s := s) (cu U A 2 3)) (ratR.add (nm (s := s) (cu U A 2 2)) (ratR.add (nm (s := s) (cu U A 2 1)) (ratR.add (nm (s := s) (cu U A 2 0)) ratR.zero))))
    (ratR.add (ratR.add (nm (s := s) (cu U A 1 3)) (ratR.add (nm (s := s) (cu U A 1 2)) (ratR.add (nm (s := s) (cu U A 1 1)) (ratR.add (nm (s := s) (cu U A 1 0)) ratR.zero))))
    (ratR.add (ratR.add (nm (s := s) (cu U A 0 3)) (ratR.add (nm (s := s) (cu U A 0 2)) (ratR.add (nm (s := s) (cu U A 0 1)) (ratR.add (nm (s := s) (cu U A 0 0)) ratR.zero)))) ratR.zero)))) =
    ratR.add (nm (s := s) (cu U A 0 1)) (ratR.add (nm (s := s) (cu U A 0 2)) (ratR.add (nm (s := s) (cu U A 0 3)) (ratR.add (nm (s := s) (cu U A 1 2)) (ratR.add (nm (s := s) (cu U A 1 3)) (ratR.add (nm (s := s) (cu U A 2 3)) ratR.zero)))))
  rw [nm_sm hs U A 0, nm_sm hs U A 1, nm_sm hs U A 2, nm_sm hs U A 3, nm_sw hs U A 1 0, nm_sw hs U A 2 0, nm_sw hs U A 3 0, nm_sw hs U A 2 1, nm_sw hs U A 3 1, nm_sw hs U A 3 2]
  generalize nm (s := s) (cu U A 0 1) = a
  generalize nm (s := s) (cu U A 0 2) = b
  generalize nm (s := s) (cu U A 0 3) = c
  generalize nm (s := s) (cu U A 1 2) = d
  generalize nm (s := s) (cu U A 1 3) = e
  generalize nm (s := s) (cu U A 2 3) = f
  refine Eq.trans (b := ratR.mul (ratR.add hf hf) (ratR.add a (ratR.add b (ratR.add c (ratR.add d (ratR.add e (ratR.add f ratR.zero))))))) (by lib_ring) ?_
  rw [hf_e]
  generalize ratR.add a (ratR.add b (ratR.add c (ratR.add d (ratR.add e (ratR.add f ratR.zero))))) = x
  lib_ring
end

/-! ## the form at a flat base -/

/-- the field with the pairs g -/
def mk {Z : Type} (g : Z → Q × Q) : Sum Z Z → Q
  | Sum.inl z => (g z).1
  | Sum.inr z => (g z).2

section
variable {Z : Type} {s : (Z → Q) → Q} (hs : Sm s) (L : List Z) (hL : Li s L) (U U0 : Nat → (Sum Z Z → Q) → Sum Z Z → Q) (nx : Nat → Z → Z) (p : Nat → Z → Q × Q)
variable (h : At U nx (fun i z => pm ratR (p i z) (p i z))) (h0 : At U0 nx (fun _ _ => u1)) (fl : Fl nx p) (p1 : ∀ i z, n2 ratR (p i z) = ratR.one)
variable (u : Nat × Z → Q × Q) (t : Nat × Z → Q)

/-- the turned plane parts as fields -/
def Aw (i : Nat) : Sum Z Z → Q := mk (fun z => bb ratR (fun a => p a.1 a.2) u (i, z))
/-- the axis parts as fields -/
def Az (i : Nat) : Sum Z Z → Q := mk (fun z => (t (i, z), ratR.zero))

include hs hL h h0 fl p1 in
/-- **the form is the sum of two curl forms** -/
theorem form : sm ratR (FixBase.fq ratR (fun a : Nat × Z => tt ratR (p a.1 a.2)) (fun a => pl ratR (u a) (t a))) (PL nx L D6) =
    ratR.add (SiteForm.cB (s := sd s s) U 4 (Aw p u)) (SiteForm.cB (s := sd s s) U0 4 (Az t)) := by
  rw [TorCurl.sum_t ratR (fun a : Nat × Z => p a.1 a.2) (fun a => p1 a.1 a.2) u t (PL nx L D6) (PL_mem nx L _ (fun d z => (fl d.1 d.2 z).2) D6),
    cb_e (sm_d hs hs) U, cb_e (sm_d hs hs) U0, sm_PL, sm_PL]
  refine congr (congrArg ratR.add (sm_ex _ _ (fun d => ?_) D6)) (sm_ex _ _ (fun d => ?_) D6)
  · rw [nm_at hs, hL]
    refine sm_ex _ _ (fun z => ?_) L
    rw [cu_at U nx _ h]
    rfl
  · rw [nm_at hs, hL]
    refine sm_ex _ _ (fun z => ?_) L
    rw [cu_at U0 nx _ h0, BoxAt.pm_u, BoxAt.pm_u]
    show ratR.mul (ratR.add (ratR.add (t (d.1, z)) (t (d.2, nx d.1 z))) (ratR.neg (ratR.add (t (d.1, nx d.2 z)) (t (d.2, z))))) (ratR.add (ratR.add (t (d.1, z)) (t (d.2, nx d.1 z))) (ratR.neg (ratR.add (t (d.1, nx d.2 z)) (t (d.2, z))))) =
      ratR.add (ratR.mul (ratR.add (ratR.add (t (d.1, z)) (t (d.2, nx d.1 z))) (ratR.neg (ratR.add (t (d.1, nx d.2 z)) (t (d.2, z))))) (ratR.add (ratR.add (t (d.1, z)) (t (d.2, nx d.1 z))) (ratR.neg (ratR.add (t (d.1, nx d.2 z)) (t (d.2, z))))))
        (ratR.mul (ratR.add (ratR.add ratR.zero ratR.zero) (ratR.neg (ratR.add ratR.zero ratR.zero))) (ratR.add (ratR.add ratR.zero ratR.zero) (ratR.neg (ratR.add ratR.zero ratR.zero))))
    lib_ring
end

/-! ## the box -/

theorem rs_u (j : Nat) (x : Pt j) : BoxAt.rs j u1 x = u1 := by
  unfold BoxAt.rs
  cases RingShift.sc j x <;> rfl

theorem tw_u (i j : Nat) : ∀ d z, tB' i u1 j u1 u1 u1 d z = u1
  | 0, _ => rs_u i _
  | 1, _ => rs_u j _
  | 2, _ => rs_u j _
  | 3, _ => rs_u j _
  | _ + 4, _ => rfl

/-- **the box** -/
theorem box (i j : Nat) (v0 v1 v2 v3 : Q × Q) (h0 : n2 ratR v0 = ratR.one) (h1 : n2 ratR v1 = ratR.one) (h2 : n2 ratR v2 = ratR.one) (h3 : n2 ratR v3 = ratR.one)
    (u : Nat × (Pt i × (Pt j × (Pt j × Pt j))) → Q × Q) (t : Nat × (Pt i × (Pt j × (Pt j × Pt j))) → Q) :
    sm ratR (FixBase.fq ratR (fun a => tt ratR (tB' i v0 j v1 v2 v3 a.1 a.2)) (fun a => pl ratR (u a) (t a))) (PL (nB i j) (lb i j) D6) =
      ratR.add (SiteForm.cB (s := sd (sp (ps i) (sp (ps j) (sp (ps j) (ps j)))) (sp (ps i) (sp (ps j) (sp (ps j) (ps j))))) (bU i (pm ratR v0 v0) j (pm ratR v1 v1) (pm ratR v2 v2) (pm ratR v3 v3)) 4 (Aw (tB' i v0 j v1 v2 v3) u))
        (SiteForm.cB (s := sd (sp (ps i) (sp (ps j) (sp (ps j) (ps j)))) (sp (ps i) (sp (ps j) (sp (ps j) (ps j))))) (bU i u1 j u1 u1 u1) 4 (Az t)) := by
  refine form (sm_p (ps_sm i) (sm_p (ps_sm j) (sm_p (ps_sm j) (ps_sm j)))) (lb i j) (li_b i j) _ _ (nB i j) (tB' i v0 j v1 v2 v3) (fun d f z => ?_) (fun d f z => ?_) (BoxAt.flat i v0 j v1 v2 v3) (BoxAt.one i v0 j v1 v2 v3 h0 h1 h2 h3) u t
  · rw [BoxAt.box, BoxAt.sqr]
  · rw [BoxAt.box, tw_u]

end BoxPlq
#print axioms BoxPlq.sm_ap
#print axioms BoxPlq.sm_mp
#print axioms BoxPlq.sm_ex
#print axioms BoxPlq.li_p
#print axioms BoxPlq.sm_lx
#print axioms BoxPlq.li_x
#print axioms BoxPlq.li_b
#print axioms BoxPlq.sm_PL
#print axioms BoxPlq.PL_mem
#print axioms BoxPlq.nm_sw
#print axioms BoxPlq.nm_sm
#print axioms BoxPlq.cb_e
#print axioms BoxPlq.form
#print axioms BoxPlq.rs_u
#print axioms BoxPlq.tw_u
#print axioms BoxPlq.box
#print axioms BoxPlq.li_d

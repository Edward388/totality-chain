/-
  ym/AxOne — T45, CL1-b3 (Band0, region of BandP, step 47m-15bx): the axis part of a moved configuration, with one number per link.
  In ym/BoxNear the axis parts are a field of pairs with the second component 0, and the form there has no twist.  Here the second component is left out.
    tU ob    the shifts of functions on the sites, and that they are orthogonal
    split    **the curl form without twist is the sum of the forms of the two components**
    Sg sg    a numbering of the links, one number each, with the tree of ym/TreeAll first
    back nb_gB   a function on the links which vanishes on the tree is that of its numbers, and conversely
    axis     **the form of the axis parts is the gauge-fixed form in these numbers**
    pair     **the product of the pivots of the form with pairs is the square of that with one number per link**
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.FreeLnk

namespace AxOne

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open YMChain (Pos)
open OrthSys OpHodge SiteForm GaugeLow HalfOb BoxShift SiteOrd TreeAll FreeLnk
open NumSys (Nm')
open TreeLink (ad_c)
open PivAdd (PD pd)
open PivFun (Is su)
open ModeSum (su_ext su_add su_mul su_zero)
open BoxPiv (pick pick_t pick_f)
open RootLow (cj)
open CurlPiv (cj_1 cj_2 Hf)
open TorCurl (pm pa pn n2)
open BoxAt (pv u1 pm_u At nB tB' cu_at nm_at)
open BoxPlq (mk Az tw_u)

/-! ## the shifts of functions -/

section
variable {Z : Type} {s : (Z → Q) → Q} (hs : Sm s) (nx : Nat → Z → Z)

def tU (d : Nat) (f : Z → Q) (z : Z) : Q := f (nx d z)

/-- a function as a field of pairs -/
def m0 (f : Z → Q) : Sum Z Z → Q
  | Sum.inl z => f z
  | Sum.inr _ => ratR.zero

variable (U R : Nat → (Sum Z Z → Q) → Sum Z Z → Q) (h : At U nx (fun _ _ => u1)) (o : ∀ i, Ob (sd s s) (sd s s) (U i) (R i) ratR.one)

/-- the inverse shifts -/
def tR (d : Nat) (f : Z → Q) (z : Z) : Q := R d (m0 f) (Sum.inl z)

include h in
theorem at1 (d : Nat) (f : Sum Z Z → Q) (z : Z) : U d f (Sum.inl z) = f (Sum.inl (nx d z)) ∧ U d f (Sum.inr z) = f (Sum.inr (nx d z)) := by
  have e := h d f z
  rw [pm_u] at e
  exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩

include hs h o in
/-- **the shifts of functions are orthogonal** -/
theorem ob (d : Nat) : Ob s s (tU nx d) (tR R d) ratR.one := by
  have m0l : ∀ (c : Q) (f g : Z → Q) (x : Sum Z Z), m0 (fun z => ratR.add (ratR.mul c (f z)) (g z)) x = ratR.add (ratR.mul c (m0 f x)) (m0 g x) := fun c f g x => by
    cases x with
    | inl _ => rfl
    | inr _ =>
      show ratR.zero = ratR.add (ratR.mul c ratR.zero) ratR.zero
      lib_ring
  have m0e : ∀ (f g : Z → Q), (∀ z, f z = g z) → ∀ x, m0 f x = m0 g x := fun f g e x => by
    cases x with
    | inl z => exact e z
    | inr _ => rfl
  refine ⟨⟨fun f g e z => e _, fun c f g z => rfl⟩, ⟨fun f g e z => (o d).lR.ex _ _ (m0e f g e) _, fun c f g z => ((o d).lR.ex _ _ (m0l c f g) _).trans ((o d).lR.ln c _ _ _)⟩, fun c z => ?_, fun g z => ?_, fun g c => ?_⟩
  · exact (at1 nx U h d (R d (m0 c)) z).1.symm.trans ((o d).tr (m0 c) (Sum.inl z))
  · refine ((o d).lR.ex _ (U d (m0 g)) (fun x => ?_) _).trans ((o d).rt (m0 g) (Sum.inl z))
    cases x with
    | inl z => exact (at1 nx U h d (m0 g) z).1.symm
    | inr z => exact (at1 nx U h d (m0 g) z).2.symm
  · have e := (o d).dl (m0 g) (m0 c)
    have z0 : ∀ f : Z → Q, (∀ z, f z = ratR.zero) → s f = ratR.zero := fun f hf => by
      refine (hs.ex f (fun z => ratR.mul ratR.zero (f z)) (fun z => ?_)).trans ((hs.ml ratR.zero f).trans ?_)
      · rw [hf z]
        lib_ring
      · generalize s f = t
        lib_ring
    have e1 : sd s s (fun k => ratR.mul (U d (m0 g) k) (m0 c k)) = s (fun k => ratR.mul (tU nx d g k) (c k)) := by
      show ratR.add (s (fun k => ratR.mul (U d (m0 g) (Sum.inl k)) (c k))) (s (fun k => ratR.mul (U d (m0 g) (Sum.inr k)) ratR.zero)) = _
      rw [z0 _ (fun k => (by
        generalize U d (m0 g) (Sum.inr k) = t
        lib_ring : ratR.mul (U d (m0 g) (Sum.inr k)) ratR.zero = ratR.zero)), hs.ex _ (fun k => ratR.mul (tU nx d g k) (c k)) (fun k => congrArg (fun t => ratR.mul t (c k)) (at1 nx U h d (m0 g) k).1)]
      generalize s (fun k => ratR.mul (tU nx d g k) (c k)) = t
      lib_ring
    have e2 : sd s s (fun x => ratR.mul (m0 g x) (R d (m0 c) x)) = s (fun x => ratR.mul (g x) (tR R d c x)) := by
      show ratR.add (s (fun x => ratR.mul (g x) (tR R d c x))) (s (fun x => ratR.mul ratR.zero (R d (m0 c) (Sum.inr x)))) = _
      rw [z0 _ (fun k => (by
        generalize R d (m0 c) (Sum.inr k) = t
        lib_ring : ratR.mul ratR.zero (R d (m0 c) (Sum.inr k)) = ratR.zero))]
      generalize s (fun x => ratR.mul (g x) (tR R d c x)) = t
      lib_ring
    rw [← e1, ← e2]
    exact e

include hs h in
/-- **the form without twist is the sum of the two components** -/
theorem split (A : Nat → Sum Z Z → Q) : cB (s := sd s s) U 4 A = ratR.add (cB (s := s) (tU nx) 4 (fun d z => A d (Sum.inl z))) (cB (s := s) (tU nx) 4 (fun d z => A d (Sum.inr z))) := by
  have e : ∀ i j, nm (s := sd s s) (cu U A i j) = ratR.add (nm (s := s) (cu (tU nx) (fun d z => A d (Sum.inl z)) i j)) (nm (s := s) (cu (tU nx) (fun d z => A d (Sum.inr z)) i j)) := fun i j => by
    show ratR.add (s (fun z => ratR.mul (cu U A i j (Sum.inl z)) (cu U A i j (Sum.inl z)))) (s (fun z => ratR.mul (cu U A i j (Sum.inr z)) (cu U A i j (Sum.inr z)))) = _
    refine congr (congrArg ratR.add (hs.ex _ _ (fun z => ?_))) (hs.ex _ _ (fun z => ?_))
    · have q : cu U A i j (Sum.inl z) = cu (tU nx) (fun d z => A d (Sum.inl z)) i j z := by
        unfold cu df
        rw [(at1 nx U h i (A j) z).1, (at1 nx U h j (A i) z).1]
        rfl
      rw [q]
    · have q : cu U A i j (Sum.inr z) = cu (tU nx) (fun d z => A d (Sum.inr z)) i j z := by
        unfold cu df
        rw [(at1 nx U h i (A j) z).2, (at1 nx U h j (A i) z).2]
        rfl
      rw [q]
  unfold cB
  rw [su_ext 4 _ _ (fun i _ => (su_ext 4 _ _ (fun j _ => e i j)).trans (su_add 4 _ _)), su_add]
  generalize su 4 (fun i => su 4 (fun j => nm (s := s) (cu (tU nx) (fun d z => A d (Sum.inl z)) i j))) = a
  generalize su 4 (fun i => su 4 (fun j => nm (s := s) (cu (tU nx) (fun d z => A d (Sum.inr z)) i j))) = b
  lib_ring

include hs in
theorem cb_0 : cB (s := s) (tU nx) 4 (fun _ _ => ratR.zero) = ratR.zero := by
  have e : ∀ i j, nm (s := s) (cu (tU nx) (fun _ _ => ratR.zero) i j) = ratR.zero := fun i j => by
    refine (hs.ex _ (fun _ => ratR.mul ratR.zero ratR.zero) (fun z => ?_)).trans ((hs.ml ratR.zero (fun _ => ratR.zero)).trans ?_)
    · show ratR.mul (ratR.add (ratR.add ratR.zero (ratR.neg ratR.zero)) (ratR.neg (ratR.add ratR.zero (ratR.neg ratR.zero)))) (ratR.add (ratR.add ratR.zero (ratR.neg ratR.zero)) (ratR.neg (ratR.add ratR.zero (ratR.neg ratR.zero)))) = ratR.mul ratR.zero ratR.zero
      lib_ring
    · generalize s (fun _ => ratR.zero) = t
      lib_ring
  unfold cB
  rw [su_ext 4 _ (fun _ => ratR.zero) (fun i _ => (su_ext 4 _ _ (fun j _ => e i j)).trans (su_zero 4)), su_zero]
  lib_ring

include hs h in
/-- the form of the axis parts -/
theorem az (t : Nat × Z → Q) : cB (s := sd s s) U 4 (Az t) = cB (s := s) (tU nx) 4 (fun d z => t (d, z)) := by
  rw [split hs nx U h]
  refine (congrArg (ratR.add (cB (s := s) (tU nx) 4 (fun d z => t (d, z)))) (cb_0 hs nx)).trans ?_
  generalize cB (s := s) (tU nx) 4 (fun d z => t (d, z)) = x
  lib_ring
end

/-! ## one number per link -/

section
variable {i j : Nat} (T : Trs i j)

/-- the sum over the sites -/
abbrev S1 (i j : Nat) : (Bx i j → Q) → Q := sp (ps i) (sp (ps j) (sp (ps j) (ps j)))

theorem S1_sm (i j : Nat) : Sm (S1 i j) := sm_p (ps_sm i) (sm_p (ps_sm j) (sm_p (ps_sm j) (ps_sm j)))

/-- a numbering of the links with the tree of T first -/
structure Sg where
  b : Nat
  σ : Nat → Nat
  t1 : Nat → Nat
  t2 : Nat → Nat
  hM : (1 + T.v) * 4 = T.v + b
  hb : Nb 4 (1 + T.v) (T.v + b) σ t1 t2
  ht : ∀ k, k < T.v → t1 k = (T.g k).1 ∧ t2 k = (T.g k).2

theorem N1 : Nm' (S1 i j) (1 + T.v) T.κ T.κ' := by
  rw [Nat.add_comm]
  exact T.hN

theorem sg : Nonempty (Sg T) := by
  have m : (1 + T.v) * 4 = T.v + (4 + T.v * 3) := by lib_nat
  obtain ⟨σ, t1, t2, _, a1, a2, _⟩ := TreeAll.link (Ω := Unit) () (fun _ => tU (nB i j)) 4 1 T.v T.κ T.κ' (N1 T) T.g (fun k hk => by
    obtain ⟨h1, h2, h3, _⟩ := T.hg k hk
    rw [Nat.add_comm 1 k]
    exact ⟨h1, h2, fun _ f => congrArg f h3⟩) _ m (Nat.le_add_right _ _)
  exact ⟨⟨_, σ, t1, t2, m, a1, a2⟩⟩

variable {T} (S : Sg T)

/-- the numbers of the form with pairs are twice as many -/
theorem Sg.two : T.b = S.b + S.b := by
  refine ad_c (T.v + T.v) _ _ ?_
  rw [← T.hM]
  refine Eq.trans (b := (1 + T.v) * 4 + (1 + T.v) * 4) (by lib_nat) ?_
  rw [S.hM]
  generalize S.b = b
  generalize T.v = v
  lib_nat

/-- the field of the numbers off the tree -/
def gB (C : Nat → Q) : Nat → Bx i j → Q := Bf T.v T.κ' (fun d y => S.σ ((1 + T.v) * d + y)) C

/-- the numbers of a function on the links -/
def n1 (t : Nat × Bx i j → Q) (l : Nat) : Q := t (S.t1 (T.v + l), T.κ (S.t2 (T.v + l)))

theorem in1 (d : Nat) (hd : d < 4) (z : Bx i j) (h : S.σ ((1 + T.v) * d + T.κ' z) < T.v) : Tz T d z := by
  have N := N1 T
  obtain ⟨e1, e2⟩ := S.hb.val d _ hd (N.1 z)
  generalize S.σ ((1 + T.v) * d + T.κ' z) = l at h e1 e2
  obtain ⟨f1, f2⟩ := S.ht l h
  refine ⟨l, h, f1.symm.trans e1, ?_⟩
  rw [← f2, e2]
  exact N.2.1 z

/-- **a function which vanishes on the tree is that of its numbers** -/
theorem back (t : Nat × Bx i j → Q) (h : ∀ d z, Tz T d z → t (d, z) = ratR.zero) (d : Nat) (hd : d < 4) (z : Bx i j) : gB S (n1 S t) d z = t (d, z) := by
  have N := N1 T
  show cj T.v (fun _ => ratR.zero) (n1 S t) (S.σ ((1 + T.v) * d + T.κ' z)) = _
  obtain ⟨e1, e2⟩ := S.hb.val d _ hd (N.1 z)
  cases Nat.lt_or_ge (S.σ ((1 + T.v) * d + T.κ' z)) T.v with
  | inl q =>
    rw [cj_1 _ _ _ q]
    exact (h d z (in1 S d hd z q)).symm
  | inr q =>
    generalize S.σ ((1 + T.v) * d + T.κ' z) = l at q e1 e2 ⊢
    have e : T.v + (l - T.v) = l := LibNatSub.add_sub_of_le q
    generalize l - T.v = k at e
    subst e
    rw [cj_2]
    show t (S.t1 (T.v + k), T.κ (S.t2 (T.v + k))) = _
    rw [e1, e2, N.2.1 z]

/-- the function of the numbers C vanishes on the tree -/
theorem gB_0 (C : Nat → Q) (d : Nat) (z : Bx i j) (h : Tz T d z) : gB S C d z = ratR.zero := by
  obtain ⟨k, hk, h1, h2⟩ := h
  have lt : (T.g k).2 < 1 + T.v := by
    rw [Nat.add_comm]
    exact Nat.lt_trans (T.hg k hk).2.1 (Nat.succ_lt_succ hk)
  have kz : T.κ' z = (T.g k).2 := by rw [← h2]; exact (N1 T).2.2.1 _ lt
  have e := (S.hb.inv k (Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _))).2.2
  rw [(S.ht k hk).1, (S.ht k hk).2, h1, ← kz] at e
  show cj T.v (fun _ => ratR.zero) C (S.σ ((1 + T.v) * d + T.κ' z)) = ratR.zero
  rw [e]
  exact cj_1 _ _ _ hk

/-- the numbers of the function of C are C -/
theorem nb_gB (C : Nat → Q) (l : Nat) (hl : l < S.b) : n1 S (fun a => gB S C a.1 a.2) l = C l := by
  obtain ⟨_, h2, h3⟩ := S.hb.inv (T.v + l) (Nat.add_lt_add_left hl _)
  show cj T.v (fun _ => ratR.zero) C (S.σ ((1 + T.v) * S.t1 (T.v + l) + T.κ' (T.κ (S.t2 (T.v + l))))) = C l
  rw [(N1 T).2.2.1 _ h2, h3]
  exact cj_2 _ _ _

/-- a link off the tree -/
theorem off (l : Nat) (hl : l < S.b) : S.t1 (T.v + l) < 4 ∧ ¬ Tz T (S.t1 (T.v + l)) (T.κ (S.t2 (T.v + l))) := by
  obtain ⟨h1, h2, h3⟩ := S.hb.inv (T.v + l) (Nat.add_lt_add_left hl _)
  refine ⟨h1, fun h => ?_⟩
  obtain ⟨k, hk, g1, g2⟩ := h
  have lt : (T.g k).2 < 1 + T.v := by
    rw [Nat.add_comm]
    exact Nat.lt_trans (T.hg k hk).2.1 (Nat.succ_lt_succ hk)
  have e := (S.hb.inv k (Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _))).2.2
  have g3 : (T.g k).2 = S.t2 (T.v + l) := by
    have q := congrArg T.κ' g2
    rw [(N1 T).2.2.1 _ lt, (N1 T).2.2.1 _ h2] at q
    exact q
  rw [(S.ht k hk).1, (S.ht k hk).2, g1, g3, h3] at e
  have c : T.v + l < T.v := by
    rw [e]
    exact hk
  exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_add_right T.v l) c)

/-- the form with one number per link -/
def H1 (μ : Q) : (Nat → Q) → Q := Hf (S1 i j) (tU (nB i j)) 1 T.v T.κ' S.σ μ

theorem at_1 (i j : Nat) : At (bU i u1 j u1 u1 u1) (nB i j) (fun _ _ => u1) := fun d f z => by rw [BoxAt.box, tw_u]

theorem ob_1 (i j d : Nat) : Ob (S1 i j) (S1 i j) (tU (nB i j) d) (tR (bR i u1 j u1 u1 u1) d) ratR.one :=
  ob (S1_sm i j) (nB i j) (bU i u1 j u1 u1 u1) (bR i u1 j u1 u1 u1) (at_1 i j) (BoxShift.box i j u1 u1 u1 u1 ScalDbl.c_1 ScalDbl.c_1 ScalDbl.c_1 ScalDbl.c_1).1.ob d

theorem ex (μ : Q) (hμ : Pos ratR ratO μ) : ∃ D : PD S.b, Is S.b D (H1 S μ) :=
  CurlPiv.ex (tU (nB i j)) (tR (bR i u1 j u1 u1 u1)) (ob_1 i j) 1 T.v S.b T.κ T.κ' (N1 T) S.σ S.t1 S.t2 S.hb μ hμ

/-- **the form of the axis parts in numbers** -/
theorem axis (t : Nat × Bx i j → Q) (h : ∀ d z, Tz T d z → t (d, z) = ratR.zero) :
    cB (s := sd (S1 i j) (S1 i j)) (bU i u1 j u1 u1 u1) 4 (Az t) = cB (s := S1 i j) (tU (nB i j)) 4 (gB S (n1 S t)) :=
  (az (S1_sm i j) (nB i j) _ (at_1 i j) t).trans (cb_x (S1_sm i j) _ _ (ob_1 i j) 4 _ _ (fun d hd z => (back S t h d hd z).symm))

/-! ## the two numberings -/

/-- the number of a component of a link off the tree -/
def ix (d : Nat) (x : Sum (Bx i j) (Bx i j)) : Nat := T.σ ((2 + (T.v + T.v)) * d + Kr' T.v T.κ' x)

theorem ix_inj (d d' : Nat) (x x' : Sum (Bx i j) (Bx i j)) (hd : d < 4) (hd' : d' < 4) (e : ix (T := T) d x = ix (T := T) d' x') : d = d' ∧ x = x' := by
  have N := roots T.hN
  obtain ⟨a1, a2⟩ := T.hb.val d _ hd (N.1 x)
  obtain ⟨b1, b2⟩ := T.hb.val d' _ hd' (N.1 x')
  have e' : T.σ ((2 + (T.v + T.v)) * d + Kr' T.v T.κ' x) = T.σ ((2 + (T.v + T.v)) * d' + Kr' T.v T.κ' x') := e
  rw [e'] at a1 a2
  exact ⟨a1.symm.trans b1, (N.2.1 x).symm.trans ((congrArg (Kr T.v T.κ) (a2.symm.trans b2)).trans (N.2.1 x'))⟩

/-- the component c of the link of the number l -/
def lx (c : Bool) (l : Nat) : Sum (Bx i j) (Bx i j) := match c with
  | true => Sum.inl (T.κ (S.t2 (T.v + l)))
  | false => Sum.inr (T.κ (S.t2 (T.v + l)))

def rho (c : Bool) (l : Nat) : Nat := ix (T := T) (S.t1 (T.v + l)) (lx S c l) - (T.v + T.v)

theorem rho_e (c : Bool) (l : Nat) (hl : l < S.b) : T.v + T.v + rho S c l = ix (T := T) (S.t1 (T.v + l)) (lx S c l) := by
  refine LibNatSub.add_sub_of_le (Nat.le_of_not_lt (fun q => ?_))
  obtain ⟨h1, h2⟩ := off S l hl
  obtain ⟨z, a, b⟩ := in_t T _ h1 _ q
  refine h2 ?_
  cases c with
  | true =>
    cases b with
    | inl e => rw [Sum.inl.inj e]; exact a
    | inr e => exact nomatch e
  | false =>
    cases b with
    | inl e => exact nomatch e
    | inr e => rw [Sum.inr.inj e]; exact a

theorem rho_l (c : Bool) (l : Nat) (hl : l < S.b) : rho S c l < T.b := by
  have q := T.hb.lt (S.t1 (T.v + l)) _ (off S l hl).1 ((roots T.hN).1 (lx S c l))
  have e := rho_e S c l hl
  have q' : T.v + T.v + rho S c l < T.v + T.v + T.b := by
    rw [e]
    exact q
  exact Nat.lt_of_add_lt_add_left q'

theorem rho_i (c c' : Bool) (l l' : Nat) (hl : l < S.b) (hl' : l' < S.b) (e : rho S c l = rho S c' l') : c = c' ∧ l = l' := by
  have a := rho_e S c l hl
  rw [e, rho_e S c' l' hl'] at a
  obtain ⟨a1, a2⟩ := ix_inj (T := T) _ _ _ _ (off S l' hl').1 (off S l hl).1 a
  obtain ⟨_, p2, p3⟩ := S.hb.inv (T.v + l) (Nat.add_lt_add_left hl _)
  obtain ⟨_, q2, q3⟩ := S.hb.inv (T.v + l') (Nat.add_lt_add_left hl' _)
  have fin' : T.κ (S.t2 (T.v + l')) = T.κ (S.t2 (T.v + l)) → l = l' := fun g => by
    have g' := congrArg T.κ' g
    rw [(N1 T).2.2.1 _ q2, (N1 T).2.2.1 _ p2] at g'
    rw [← a1, ← g', q3] at p3
    exact (ad_c _ _ _ p3).symm
  cases c with
  | true =>
    cases c' with
    | true => exact ⟨rfl, fin' (Sum.inl.inj a2)⟩
    | false => exact nomatch a2
  | false =>
    cases c' with
    | true => exact nomatch a2
    | false => exact ⟨rfl, fin' (Sum.inr.inj a2)⟩

/-- the numbers of the component c are numbers of the pairs -/
theorem comp (c : Bool) (B : Nat → Q) (l : Nat) (hl : l < S.b) : fB T B (S.t1 (T.v + l)) (lx S c l) = B (rho S c l) := by
  show cj (T.v + T.v) (fun _ => ratR.zero) B (ix (T := T) (S.t1 (T.v + l)) (lx S c l)) = _
  rw [← rho_e S c l hl]
  exact cj_2 _ _ _

/-- **the form of the pairs is the sum of the two components** -/
theorem hh (μ : Q) (B : Nat → Q) : (T.T u1 u1 u1 u1).H μ B = ratR.add (H1 S μ (fun l => B (rho S false l))) (H1 S μ (fun l => B (rho S true l))) := by
  have hs := S1_sm i j
  have v1 : ∀ d z, Tz T d z → fB T B d (Sum.inl z) = ratR.zero := fun d z h => congrArg Prod.fst (pf_0 T B d z h)
  have v2 : ∀ d z, Tz T d z → fB T B d (Sum.inr z) = ratR.zero := fun d z h => congrArg Prod.snd (pf_0 T B d z h)
  have cg : ∀ C C' : Nat → Q, (∀ l, l < S.b → C l = C' l) → ∀ d, d < 4 → ∀ z, gB S C d z = gB S C' d z := fun C C' e d hd z => by
    have lt := S.hb.lt d _ hd ((N1 T).1 z)
    show cj T.v (fun _ => ratR.zero) C (S.σ ((1 + T.v) * d + T.κ' z)) = cj T.v (fun _ => ratR.zero) C' (S.σ ((1 + T.v) * d + T.κ' z))
    generalize S.σ ((1 + T.v) * d + T.κ' z) = l at lt ⊢
    cases Nat.lt_or_ge l T.v with
    | inl q => rw [cj_1 _ _ _ q, cj_1 _ _ _ q]
    | inr q =>
      have e' : T.v + (l - T.v) = l := LibNatSub.add_sub_of_le q
      generalize l - T.v = k at e'
      subst e'
      rw [cj_2, cj_2]
      exact e k (Nat.lt_of_add_lt_add_left lt)
  have g1 : ∀ d, d < 4 → ∀ z, fB T B d (Sum.inl z) = gB S (fun l => B (rho S true l)) d z := fun d hd z =>
    (back S (fun a => fB T B a.1 (Sum.inl a.2)) v1 d hd z).symm.trans (cg _ _ (fun l hl => comp S true B l hl) d hd z)
  have g2 : ∀ d, d < 4 → ∀ z, fB T B d (Sum.inr z) = gB S (fun l => B (rho S false l)) d z := fun d hd z =>
    (back S (fun a => fB T B a.1 (Sum.inr a.2)) v2 d hd z).symm.trans (cg _ _ (fun l hl => comp S false B l hl) d hd z)
  have k1 : cB (s := sd (S1 i j) (S1 i j)) (bU i u1 j u1 u1 u1) 4 (fB T B) = ratR.add (cB (s := S1 i j) (tU (nB i j)) 4 (gB S (fun l => B (rho S true l)))) (cB (s := S1 i j) (tU (nB i j)) 4 (gB S (fun l => B (rho S false l)))) := by
    rw [split hs (nB i j) _ (at_1 i j), cb_x hs _ _ (ob_1 i j) 4 _ _ g1, cb_x hs _ _ (ob_1 i j) 4 _ _ g2]
  have k2 : su 4 (fun d => nm (s := sd (S1 i j) (S1 i j)) (fB T B d)) = ratR.add (su 4 (fun d => nm (s := S1 i j) (gB S (fun l => B (rho S true l)) d))) (su 4 (fun d => nm (s := S1 i j) (gB S (fun l => B (rho S false l)) d))) := by
    refine (su_ext 4 _ _ (fun d hd => ?_)).trans (su_add 4 _ _)
    exact congr (congrArg ratR.add (hs.ex _ _ (fun z => congr (congrArg ratR.mul (g1 d hd z)) (g1 d hd z)))) (hs.ex _ _ (fun z => congr (congrArg ratR.mul (g2 d hd z)) (g2 d hd z)))
  show ratR.add (cB (s := sd (S1 i j) (S1 i j)) (bU i u1 j u1 u1 u1) 4 (fB T B)) (ratR.mul μ (su 4 (fun d => nm (s := sd (S1 i j) (S1 i j)) (fB T B d)))) =
    ratR.add (ratR.add (cB (s := S1 i j) (tU (nB i j)) 4 (gB S (fun l => B (rho S false l)))) (ratR.mul μ (su 4 (fun d => nm (s := S1 i j) (gB S (fun l => B (rho S false l)) d)))))
      (ratR.add (cB (s := S1 i j) (tU (nB i j)) 4 (gB S (fun l => B (rho S true l)))) (ratR.mul μ (su 4 (fun d => nm (s := S1 i j) (gB S (fun l => B (rho S true l)) d)))))
  rw [k1, k2]
  generalize cB (s := S1 i j) (tU (nB i j)) 4 (gB S (fun l => B (rho S true l))) = x1
  generalize cB (s := S1 i j) (tU (nB i j)) 4 (gB S (fun l => B (rho S false l))) = x2
  generalize su 4 (fun d => nm (s := S1 i j) (gB S (fun l => B (rho S true l)) d)) = x3
  generalize su 4 (fun d => nm (s := S1 i j) (gB S (fun l => B (rho S false l)) d)) = x4
  lib_ring

/-- the numbers of the first and of the second component one after the other -/
def pr (k : Nat) : Nat := pick (rho S true k) (rho S false (k - S.b)) (Nat.decLt k S.b)

theorem pr_1 (k : Nat) (h : k < S.b) : pr S k = rho S true k := pick_t _ _ h _
theorem pr_2 (k : Nat) : pr S (S.b + k) = rho S false k := by
  have e : pr S (S.b + k) = rho S false (S.b + k - S.b) := pick_f _ _ (Nat.not_lt_of_ge (Nat.le_add_right _ _)) _
  rw [e, PivCat.sb_ad]

/-- the pivots of two copies in another order -/
theorem perm (n b : Nat) (e : n = b + b) (D1 : PD b) (F : (Nat → Q) → Q) (h1 : Is b D1 F) (D : PD n) (G : (Nat → Q) → Q) (hD : Is n D G) (σ : Nat → Nat) (hm : ∀ k, k < n → σ k < n)
    (hi : ∀ k l, k < n → l < n → σ k = σ l → k = l) (hG : ∀ B, G B = ratR.add (F (fun l => B (σ (b + l)))) (F (fun l => B (σ l)))) : pd n D = ratR.mul (pd b D1) (pd b D1) := by
  subst e
  obtain ⟨E, e1, e2⟩ := PivCat.cat b b (fun _ _ => ratR.zero) D1 D1 F F h1 h1
  refine (PivPer.per (b + b) E D _ σ hm hi e1 ⟨hD.1, fun B => (hD.2 B).trans ((hG B).trans (congrArg (fun t => ratR.add t (F (fun l => B (σ l)))) ?_))⟩).trans e2
  refine PivSum.sees b D1 F h1 _ _ (fun l _ => ?_)
  show B (σ (b + l)) = ratR.add (B (σ (b + l))) (su b (fun k => ratR.mul ratR.zero (B (σ k))))
  rw [su_mul]
  generalize su b (fun k => B (σ k)) = t
  generalize B (σ (b + l)) = t'
  lib_ring

/-- **the pivots of the form with pairs** -/
theorem pair (μ : Q) (D1 : PD S.b) (h1 : Is S.b D1 (H1 S μ)) (D : PD T.b) (hD : Is T.b D ((T.T u1 u1 u1 u1).H μ)) : pd T.b D = ratR.mul (pd S.b D1) (pd S.b D1) := by
  have tw := S.two
  have cs : ∀ k, k < T.b → (k < S.b ∧ pr S k = rho S true k) ∨ ∃ m, m < S.b ∧ k = S.b + m ∧ pr S k = rho S false m := fun k hk => by
    cases Nat.lt_or_ge k S.b with
    | inl q => exact Or.inl ⟨q, pr_1 S k q⟩
    | inr q =>
      have e : S.b + (k - S.b) = k := LibNatSub.add_sub_of_le q
      generalize k - S.b = m at e
      subst e
      rw [tw] at hk
      exact Or.inr ⟨m, Nat.lt_of_add_lt_add_left hk, rfl, pr_2 S m⟩
  refine perm T.b S.b tw D1 (H1 S μ) h1 D _ hD (pr S) (fun k hk => ?_) (fun k l hk hl e => ?_) (fun B => ?_)
  · cases cs k hk with
    | inl a =>
      rw [a.2]
      exact rho_l S true k a.1
    | inr a =>
      obtain ⟨m, a1, _, a3⟩ := a
      rw [a3]
      exact rho_l S false m a1
  · cases cs k hk with
    | inl a =>
      cases cs l hl with
      | inl a' =>
        rw [a.2, a'.2] at e
        exact (rho_i S _ _ k l a.1 a'.1 e).2
      | inr a' =>
        obtain ⟨m, b1, _, b3⟩ := a'
        rw [a.2, b3] at e
        exact Bool.noConfusion (rho_i S _ _ k m a.1 b1 e).1
    | inr a =>
      obtain ⟨m, a1, a2, a3⟩ := a
      cases cs l hl with
      | inl a' =>
        rw [a3, a'.2] at e
        exact Bool.noConfusion (rho_i S _ _ m l a1 a'.1 e).1
      | inr a' =>
        obtain ⟨m', b1, b2, b3⟩ := a'
        rw [a3, b3] at e
        rw [a2, b2, (rho_i S _ _ m m' a1 b1 e).2]
  · rw [hh S μ B]
    refine congr (congrArg ratR.add (PivSum.sees S.b D1 _ h1 _ _ (fun l _ => congrArg B (pr_2 S l).symm))) (PivSum.sees S.b D1 _ h1 _ _ (fun l hl => congrArg B (pr_1 S l hl).symm))
end

end AxOne
#print axioms AxOne.at1
#print axioms AxOne.ob
#print axioms AxOne.split
#print axioms AxOne.cb_0
#print axioms AxOne.az
#print axioms AxOne.S1_sm
#print axioms AxOne.N1
#print axioms AxOne.sg
#print axioms AxOne.Sg.two
#print axioms AxOne.in1
#print axioms AxOne.back
#print axioms AxOne.gB_0
#print axioms AxOne.nb_gB
#print axioms AxOne.off
#print axioms AxOne.at_1
#print axioms AxOne.ob_1
#print axioms AxOne.ex
#print axioms AxOne.axis
#print axioms AxOne.ix_inj
#print axioms AxOne.rho_e
#print axioms AxOne.rho_l
#print axioms AxOne.rho_i
#print axioms AxOne.comp
#print axioms AxOne.hh
#print axioms AxOne.pr_1
#print axioms AxOne.pr_2
#print axioms AxOne.perm
#print axioms AxOne.pair

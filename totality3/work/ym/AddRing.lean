/-
  ym/AddRing — T45, CL1-b3 (Band0, region of BandP, step 47m-15y): the modes of a box with several twisted directions, over the rational numbers.
    fam       an orthogonal system used in a family of places at once
    Cs        a form on the complex fields over Y with modes: an orthogonal system which commutes with i, masses, and an error lam ε |f|² on both sides
    Tn        the form of a ring, summed over the places of the other directions, does not see an orthogonal system in the other directions
    prod      **the sum of the two forms on X × Y has the modes (k, l) with the masses m_k + μ_l and the error ε + ε'**
    ring_cs, ring_tn   a ring of length 2^j with any twist is of this kind
    slice     **so a box with three twisted directions of the lengths 2^j has rational modes with the masses m_k + m_l + m_n, up to any error**
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.RingMode

namespace AddRing

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open OrthSys HalfOb RingForm RingMode
open TwCirc (n2)

/-- **a family of systems** -/
theorem fam {I V Z : Type} {r : (I → Q) → Q} {v : (V → Q) → Q} {u : (Z → Q) → Q} {T R : (V → Q) → V → Q} {lam : Q} (hr : Sm r) (hv : Sm v) (h : Ob v v T R lam)
    (κ : I × V → Z) (κ' : Z → I × V) (a : ∀ z, κ (κ' z) = z) (b : ∀ p, κ' (κ p) = p) (w : ∀ φ : Z → Q, u φ = r (fun i => v (fun x => φ (κ (i, x))))) :
    Ob u u (fun f z => T (fun x => f (κ ((κ' z).1, x))) (κ' z).2) (fun f z => R (fun x => f (κ ((κ' z).1, x))) (κ' z).2) lam := by
  have k : ∀ (G : I → V → Q) (i : I) (x : V), G (κ' (κ (i, x))).1 (κ' (κ (i, x))).2 = G i x := fun G i x => by rw [b]
  refine ⟨⟨fun f g e z => h.lT.ex _ _ (fun x => e _) _, fun c f g z => h.lT.ln c _ _ _⟩, ⟨fun f g e z => h.lR.ex _ _ (fun x => e _) _, fun c f g z => h.lR.ln c _ _ _⟩,
    fun c z => ?_, fun g z => ?_, fun g c => ?_⟩
  · exact (h.lT.ex _ _ (fun x => k (fun i => R (fun x => c (κ (i, x)))) _ x) _).trans ((h.tr _ _).trans (congrArg c (a z)))
  · exact (h.lR.ex _ _ (fun x => k (fun i => T (fun x => g (κ (i, x)))) _ x) _).trans ((h.rt _ _).trans (congrArg g (a z)))
  · rw [w, w, ← hr.ml]
    refine hr.ex _ _ (fun i => ?_)
    refine (hv.ex _ _ (fun x => ?_)).trans ((h.dl (fun x => g (κ (i, x))) (fun x => c (κ (i, x)))).trans (congrArg (ratR.mul lam) (hv.ex _ _ (fun x => ?_))))
    · exact congrArg (fun z => ratR.mul z (c (κ (i, x)))) (k (fun i => T (fun x => g (κ (i, x)))) i x)
    · exact congrArg (fun z => ratR.mul (g (κ (i, x))) z) (k (fun i => R (fun x => c (κ (i, x)))) i x).symm

/-- |f|² -/
def Nn {Y : Type} (s : (Y → Q) → Q) (f : Sum Y Y → Q) : Q := sd s s (fun k => ratR.mul (f k) (f k))

structure Cs {Y : Type} (s : (Y → Q) → Q) (F : (Sum Y Y → Q) → Q) (T R : (Sum Y Y → Q) → Sum Y Y → Q) (lam ε : Q) (μ : Y → Q) : Prop where
  sm : Sm s
  mn : ∀ f : Y → Q, (∀ y, ratO.le ratR.zero (f y)) → ratO.le ratR.zero (s f)
  ob : Ob (sd s s) (sd s s) T R lam
  ji : ∀ f k, T (Ji f) k = Ji (T f) k
  fx : ∀ f g : Sum Y Y → Q, (∀ k, f k = g k) → F f = F g
  l0 : ratO.le ratR.zero lam
  up : ∀ f, ratO.le (ratR.mul lam (F f)) (ratR.add (Di s μ (T f)) (ratR.mul lam (ratR.mul ε (Nn s f))))
  dn : ∀ f, ratO.le (Di s μ (T f)) (ratR.add (ratR.mul lam (F f)) (ratR.mul lam (ratR.mul ε (Nn s f))))

/-- a family of fields over the other places, seen at one of them -/
def ev {X Y : Type} (G : X → Sum Y Y → Q) (y : Y) : Sum X X → Q
  | Sum.inl x => G x (Sum.inl y)
  | Sum.inr x => G x (Sum.inr y)

def Tn {X : Type} (F : (Sum X X → Q) → Q) : Prop := ∀ {Y : Type} (s : (Y → Q) → Q) (T R : (Sum Y Y → Q) → Sum Y Y → Q) (lam : Q), Sm s → Ob (sd s s) (sd s s) T R lam →
  (∀ f k, T (Ji f) k = Ji (T f) k) → ∀ G : X → Sum Y Y → Q, s (fun y => F (ev (fun x => T (G x)) y)) = ratR.mul lam (s (fun y => F (ev G y)))

/-! ## sums -/

theorem sm_le {Y : Type} {s : (Y → Q) → Q} (hs : Sm s) (hn : ∀ f : Y → Q, (∀ y, ratO.le ratR.zero (f y)) → ratO.le ratR.zero (s f)) (f g : Y → Q) (h : ∀ y, ratO.le (f y) (g y)) :
    ratO.le (s f) (s g) := by
  have a := hn (fun y => ratR.add (g y) (ratR.mul (ratR.neg ratR.one) (f y))) (fun y => by
    have b := to_sub ratR ratO _ _ (h y)
    rw [show ratR.add (g y) (ratR.mul (ratR.neg ratR.one) (f y)) = ratR.add (g y) (ratR.neg (f y)) from by lib_ring]
    exact b)
  rw [hs.ad, hs.ml] at a
  exact of_cert ratR ratO _ _ _ a (by lib_ring)

/-- a + b summed with a common factor and an error -/
theorem sm3 {Y : Type} {s : (Y → Q) → Q} (hs : Sm s) (a n : Y → Q) (lam ε : Q) :
    s (fun y => ratR.add (a y) (ratR.mul lam (ratR.mul ε (n y)))) = ratR.add (s a) (ratR.mul lam (ratR.mul ε (s n))) := by
  rw [hs.ad, hs.ml, hs.ml]

theorem sw_ps : ∀ (j : Nat) {Y : Type} {s : (Y → Q) → Q}, Sm s → Sw (ps j) s
  | 0, _, _, _ => fun _ => rfl
  | j + 1, _, s, hs => fun f => by
    show ratR.add (ps j (fun x => s (fun y => f (Sum.inl x) y))) (ps j (fun x => s (fun y => f (Sum.inr x) y))) =
      s (fun y => ratR.add (ps j (fun x => f (Sum.inl x) y)) (ps j (fun x => f (Sum.inr x) y)))
    rw [hs.ad, sw_ps j hs (fun x y => f (Sum.inl x) y), sw_ps j hs (fun x y => f (Sum.inr x) y)]

/-! ## the pairs of places -/

section
variable {X Y : Type}

def k1 : X × Sum Y Y → Sum (X × Y) (X × Y)
  | (x, Sum.inl y) => Sum.inl (x, y)
  | (x, Sum.inr y) => Sum.inr (x, y)

def k1' : Sum (X × Y) (X × Y) → X × Sum Y Y
  | Sum.inl (x, y) => (x, Sum.inl y)
  | Sum.inr (x, y) => (x, Sum.inr y)

def k2 : Y × Sum X X → Sum (X × Y) (X × Y)
  | (y, Sum.inl x) => Sum.inl (x, y)
  | (y, Sum.inr x) => Sum.inr (x, y)

def k2' : Sum (X × Y) (X × Y) → Y × Sum X X
  | Sum.inl (x, y) => (y, Sum.inl x)
  | Sum.inr (x, y) => (y, Sum.inr x)

theorem k1a : ∀ z : Sum (X × Y) (X × Y), k1 (k1' z) = z
  | Sum.inl (_, _) => rfl
  | Sum.inr (_, _) => rfl

theorem k1b : ∀ p : X × Sum Y Y, k1' (k1 p) = p
  | (_, Sum.inl _) => rfl
  | (_, Sum.inr _) => rfl

theorem k2a : ∀ z : Sum (X × Y) (X × Y), k2 (k2' z) = z
  | Sum.inl (_, _) => rfl
  | Sum.inr (_, _) => rfl

theorem k2b : ∀ p : Y × Sum X X, k2' (k2 p) = p
  | (_, Sum.inl _) => rfl
  | (_, Sum.inr _) => rfl

def a1 (f : Sum (X × Y) (X × Y) → Q) (x : X) (k : Sum Y Y) : Q := f (k1 (x, k))

def a2 (f : Sum (X × Y) (X × Y) → Q) (y : Y) (k : Sum X X) : Q := f (k2 (y, k))

variable {r : (X → Q) → Q} {s : (Y → Q) → Q}

theorem w1 (hr : Sm r) (φ : Sum (X × Y) (X × Y) → Q) : sd (sp r s) (sp r s) φ = r (fun x => sd s s (fun k => φ (k1 (x, k)))) := (hr.ad _ _).symm

theorem w2 (hs : Sm s) (hw : Sw r s) (φ : Sum (X × Y) (X × Y) → Q) : sd (sp r s) (sp r s) φ = s (fun y => sd r r (fun k => φ (k2 (y, k)))) := by
  show ratR.add (r (fun x => s (fun y => φ (Sum.inl (x, y))))) (r (fun x => s (fun y => φ (Sum.inr (x, y))))) = s (fun y => ratR.add (r (fun x => φ (Sum.inl (x, y)))) (r (fun x => φ (Sum.inr (x, y)))))
  rw [hs.ad, hw (fun x y => φ (Sum.inl (x, y))), hw (fun x y => φ (Sum.inr (x, y)))]

variable (T R : (Sum Y Y → Q) → Sum Y Y → Q) (W W' : (Sum X X → Q) → Sum X X → Q)

/-- T in the direction Y -/
def tA (f : Sum (X × Y) (X × Y) → Q) (z : Sum (X × Y) (X × Y)) : Q := T (fun k => f (k1 ((k1' z).1, k))) (k1' z).2

/-- W in the direction X -/
def tB (f : Sum (X × Y) (X × Y) → Q) (z : Sum (X × Y) (X × Y)) : Q := W (fun k => f (k2 ((k2' z).1, k))) (k2' z).2

theorem tA_a1 (f : Sum (X × Y) (X × Y) → Q) (x : X) (k : Sum Y Y) : a1 (tA T f) x k = T (a1 f x) k := by
  show T (fun k' => f (k1 ((k1' (k1 (x, k))).1, k'))) (k1' (k1 (x, k))).2 = _
  rw [k1b]
  rfl

theorem tB_a2 (f : Sum (X × Y) (X × Y) → Q) (y : Y) (k : Sum X X) : a2 (tB W f) y k = W (a2 f y) k := by
  show W (fun k' => f (k2 ((k2' (k2 (y, k))).1, k'))) (k2' (k2 (y, k))).2 = _
  rw [k2b]
  rfl

theorem ev_a2 (f : Sum (X × Y) (X × Y) → Q) (y : Y) : ∀ k : Sum X X, ev (a1 f) y k = a2 f y k
  | Sum.inl _ => rfl
  | Sum.inr _ => rfl

theorem tA_j (hT : Ln T) (ji : ∀ f k, T (Ji f) k = Ji (T f) k) (f : Sum (X × Y) (X × Y) → Q) : ∀ z, tA T (Ji f) z = Ji (tA T f) z := by
  have q : ∀ (x : X) (k : Sum Y Y), Ji f (k1 (x, k)) = Ji (fun k => f (k1 (x, k))) k := fun x k => by cases k <;> rfl
  intro z
  match z with
  | Sum.inl (x, y) => exact (hT.ex _ _ (q x) (Sum.inl y)).trans (ji _ (Sum.inl y))
  | Sum.inr (x, y) => exact (hT.ex _ _ (q x) (Sum.inr y)).trans (ji _ (Sum.inr y))

theorem tB_j (hT : Ln W) (ji : ∀ f k, W (Ji f) k = Ji (W f) k) (f : Sum (X × Y) (X × Y) → Q) : ∀ z, tB W (Ji f) z = Ji (tB W f) z := by
  have q : ∀ (y : Y) (k : Sum X X), Ji f (k2 (y, k)) = Ji (fun k => f (k2 (y, k))) k := fun y k => by cases k <;> rfl
  intro z
  match z with
  | Sum.inl (x, y) => exact (hT.ex _ _ (q y) (Sum.inl x)).trans (ji _ (Sum.inl x))
  | Sum.inr (x, y) => exact (hT.ex _ _ (q y) (Sum.inr x)).trans (ji _ (Sum.inr x))

/-- the sum of the two forms -/
def FF (r : (X → Q) → Q) (s : (Y → Q) → Q) (E : (Sum X X → Q) → Q) (F : (Sum Y Y → Q) → Q) (f : Sum (X × Y) (X × Y) → Q) : Q :=
  ratR.add (r (fun x => F (a1 f x))) (s (fun y => E (a2 f y)))

/-- the sum of the masses -/
def mm (m : X → Q) (μ : Y → Q) (p : X × Y) : Q := ratR.add (m p.1) (μ p.2)

theorem di_split (hr : Sm r) (hs : Sm s) (hw : Sw r s) (m : X → Q) (μ : Y → Q) (h : Sum (X × Y) (X × Y) → Q) :
    Di (sp r s) (mm m μ) h = ratR.add (r (fun x => Di s μ (a1 h x))) (s (fun y => Di r m (a2 h y))) := by
  have e1 := w1 (s := s) hr (fun z => ratR.mul (μ (pl z).2) (ratR.mul (h z) (h z)))
  have e2 := w2 hs hw (fun z => ratR.mul (m (pl z).1) (ratR.mul (h z) (h z)))
  have p1 : r (fun x => Di s μ (a1 h x)) = r (fun x => sd s s (fun k => (fun z => ratR.mul (μ (pl z).2) (ratR.mul (h z) (h z))) (k1 (x, k)))) :=
    hr.ex _ _ (fun x => (sm_d hs hs).ex _ _ (fun k => by cases k <;> rfl))
  have p2 : s (fun y => Di r m (a2 h y)) = s (fun y => sd r r (fun k => (fun z => ratR.mul (m (pl z).1) (ratR.mul (h z) (h z))) (k2 (y, k)))) :=
    hs.ex _ _ (fun y => (sm_d hr hr).ex _ _ (fun k => by cases k <;> rfl))
  rw [p1, p2, ← e1, ← e2, ← (sm_d (sm_p hr hs) (sm_p hr hs)).ad]
  refine (sm_d (sm_p hr hs) (sm_p hr hs)).ex _ _ (fun z => ?_)
  show ratR.mul (ratR.add (m (pl z).1) (μ (pl z).2)) (ratR.mul (h z) (h z)) = _
  generalize m (pl z).1 = p
  generalize μ (pl z).2 = q
  generalize h z = t
  lib_ring

/-- **the product** -/
theorem prod {E : (Sum X X → Q) → Q} {F : (Sum Y Y → Q) → Q} {T R : (Sum Y Y → Q) → Sum Y Y → Q} {W W' : (Sum X X → Q) → Sum X X → Q} {L e lam ε : Q} {m : X → Q} {μ : Y → Q}
    (hX : Cs r E W W' L e m) (hE : Tn E) (hY : Cs s F T R lam ε μ) (hw : Sw r s) :
    Cs (sp r s) (FF r s E F) (fun f => tB W (tA T f)) (fun c => tA R (tB W' c)) (ratR.mul L lam) (ratR.add ε e) (mm m μ) := by
  have hr := hX.sm
  have hs := hY.sm
  have dr := sm_d hr hr
  have ds := sm_d hs hs
  have oA : Ob (sd (sp r s) (sp r s)) (sd (sp r s) (sp r s)) (tA (X := X) T) (tA R) lam := fam hr ds hY.ob k1 k1' k1a k1b (w1 hr)
  have oB : Ob (sd (sp r s) (sp r s)) (sd (sp r s) (sp r s)) (tB (Y := Y) W) (tB W') L := fam hs dr hX.ob k2 k2' k2a k2b (w2 hs hw)
  have key : ∀ f : Sum (X × Y) (X × Y) → Q,
      ratO.le (ratR.mul (ratR.mul L lam) (FF r s E F f)) (ratR.add (Di (sp r s) (mm m μ) (tB W (tA T f))) (ratR.mul (ratR.mul L lam) (ratR.mul (ratR.add ε e) (Nn (sp r s) f)))) ∧
      ratO.le (Di (sp r s) (mm m μ) (tB W (tA T f))) (ratR.add (ratR.mul (ratR.mul L lam) (FF r s E F f)) (ratR.mul (ratR.mul L lam) (ratR.mul (ratR.add ε e) (Nn (sp r s) f)))) := fun f => by
    -- the direction Y
    have n1 : Nn (sp r s) f = r (fun x => Nn s (a1 f x)) := w1 hr _
    have h1 := sm_le hr hX.mn _ _ (fun x => hY.up (a1 f x))
    have h1' := sm_le hr hX.mn _ _ (fun x => hY.dn (a1 f x))
    rw [hr.ml, sm3 hr, ← n1] at h1
    rw [sm3 hr, hr.ml, ← n1] at h1'
    have q1 : r (fun x => Di s μ (T (a1 f x))) = r (fun x => Di s μ (a1 (tA T f) x)) :=
      hr.ex _ _ (fun x => ds.ex _ _ (fun k => by rw [tA_a1]))
    rw [q1] at h1 h1'
    -- the form of X does not see T
    have h2 := hE s T R lam hs hY.ob hY.ji (a1 f)
    have q2 : s (fun y => E (ev (fun x => T (a1 f x)) y)) = s (fun y => E (a2 (tA T f) y)) :=
      hs.ex _ _ (fun y => hX.fx _ _ (fun k => by
        rw [← ev_a2]
        cases k with
        | inl x => exact (tA_a1 T f x (Sum.inl y)).symm
        | inr x => exact (tA_a1 T f x (Sum.inr y)).symm))
    have q3 : s (fun y => E (ev (a1 f) y)) = s (fun y => E (a2 f y)) := hs.ex _ _ (fun y => hX.fx _ _ (ev_a2 f y))
    rw [q2, q3] at h2
    -- the direction X
    have n2' : Nn (sp r s) (tA T f) = s (fun y => Nn r (a2 (tA T f) y)) := w2 hs hw _
    have n3 : Nn (sp r s) (tA T f) = ratR.mul lam (Nn (sp r s) f) := pars (sm_d (sm_p hr hs) (sm_p hr hs)) oA f
    have h3 := sm_le hs hY.mn _ _ (fun y => hX.up (a2 (tA T f) y))
    have h3' := sm_le hs hY.mn _ _ (fun y => hX.dn (a2 (tA T f) y))
    rw [hs.ml, sm3 hs, ← n2', n3, h2] at h3
    rw [sm3 hs, hs.ml, ← n2', n3, h2] at h3'
    have q4 : s (fun y => Di r m (W (a2 (tA T f) y))) = s (fun y => Di r m (a2 (tB W (tA T f)) y)) :=
      hs.ex _ _ (fun y => dr.ex _ _ (fun k => by rw [tB_a2]))
    rw [q4] at h3 h3'
    -- the masses of Y do not see W
    have h4 : r (fun x => Di s μ (a1 (tB W (tA T f)) x)) = ratR.mul L (r (fun x => Di s μ (a1 (tA T f) x))) := by
      generalize tA T f = g
      have v : ∀ h : Sum (X × Y) (X × Y) → Q, r (fun x => Di s μ (a1 h x)) = s (fun y => ratR.mul (μ y) (Nn r (a2 h y))) := fun h => by
        have e1 := w1 (s := s) hr (fun z => ratR.mul (μ (pl z).2) (ratR.mul (h z) (h z)))
        have e2 := w2 hs hw (fun z => ratR.mul (μ (pl z).2) (ratR.mul (h z) (h z)))
        have p1 : r (fun x => Di s μ (a1 h x)) = r (fun x => sd s s (fun k => (fun z => ratR.mul (μ (pl z).2) (ratR.mul (h z) (h z))) (k1 (x, k)))) :=
          hr.ex _ _ (fun x => ds.ex _ _ (fun k => by cases k <;> rfl))
        refine p1.trans (e1.symm.trans (e2.trans (hs.ex _ _ (fun y => ?_))))
        refine Eq.trans (dr.ex _ (fun k => ratR.mul (μ y) (ratR.mul (a2 h y k) (a2 h y k))) (fun k => by cases k <;> rfl)) (dr.ml _ _)
      rw [v, v, ← hs.ml]
      refine hs.ex _ _ (fun y => ?_)
      have p := pars dr hX.ob (a2 g y)
      have p' : Nn r (a2 (tB W g) y) = ratR.mul L (Nn r (a2 g y)) := (dr.ex _ _ (fun k => by rw [tB_a2])).trans p
      rw [p']
      generalize Nn r (a2 g y) = n
      generalize μ y = a
      lib_ring
    rw [di_split hr hs hw, h4]
    unfold FF
    have L0 := hX.l0
    generalize r (fun x => F (a1 f x)) = A at h1 h1' ⊢
    generalize r (fun x => Di s μ (a1 (tA T f) x)) = A' at h1 h1' ⊢
    generalize s (fun y => E (a2 f y)) = B at h3 h3' ⊢
    generalize s (fun y => Di r m (a2 (tB W (tA T f)) y)) = D at h3 h3' ⊢
    generalize Nn (sp r s) f = n at h1 h1' h3 h3' ⊢
    exact ⟨of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ L0 (to_sub ratR ratO _ _ h1)) (to_sub ratR ratO _ _ h3)) (by lib_ring),
      of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ L0 (to_sub ratR ratO _ _ h1')) (to_sub ratR ratO _ _ h3')) (by lib_ring)⟩
  exact ⟨sm_p hr hs, fun f h => hX.mn _ (fun x => hY.mn _ (fun y => h (x, y))), OrthSys.comp oA oB,
    fun f k => (oB.lT.ex _ _ (tA_j T hY.ob.lT hY.ji f) k).trans (tB_j W hX.ob.lT hX.ji (tA T f) k),
    fun f g h => by
      have u := hr.ex (fun x => F (a1 f x)) (fun x => F (a1 g x)) (fun x => hY.fx _ _ (fun k => h _))
      have v := hs.ex (fun y => E (a2 f y)) (fun y => E (a2 g y)) (fun y => hX.fx _ _ (fun k => h _))
      unfold FF
      rw [u, v],
    ratO.mul_nonneg _ _ hX.l0 hY.l0, fun f => (key f).1, fun f => (key f).2⟩
end

/-! ## the ring -/

section
variable {Y : Type} (s : (Y → Q) → Q) (T R : (Sum Y Y → Q) → Sum Y Y → Q) (lam : Q) (hs : Sm s) (hO : Ob (sd s s) (sd s s) T R lam) (hJ : ∀ f k, T (Ji f) k = Ji (T f) k)
include hs hO hJ

theorem lk_t (c d : Q) (U V : Sum Y Y → Q) :
    s (fun y => cl c d (T U (Sum.inl y)) (T U (Sum.inr y)) (T V (Sum.inl y)) (T V (Sum.inr y))) = ratR.mul lam (s (fun y => cl c d (U (Sum.inl y)) (U (Sum.inr y)) (V (Sum.inl y)) (V (Sum.inr y)))) := by
  have p := pars (sm_d hs hs) hO (fun k => ratR.add (ratR.mul (ratR.neg c) (U k)) (ratR.add (ratR.mul (ratR.neg d) (Ji U k)) (V k)))
  have e : ∀ k, T (fun k => ratR.add (ratR.mul (ratR.neg c) (U k)) (ratR.add (ratR.mul (ratR.neg d) (Ji U k)) (V k))) k =
      ratR.add (ratR.mul (ratR.neg c) (T U k)) (ratR.add (ratR.mul (ratR.neg d) (Ji (T U) k)) (T V k)) := fun k => by
    refine (hO.lT.ln _ _ _ k).trans ?_
    rw [hO.lT.ln, hJ]
  have a : ∀ U V : Sum Y Y → Q, s (fun y => cl c d (U (Sum.inl y)) (U (Sum.inr y)) (V (Sum.inl y)) (V (Sum.inr y))) =
      sd s s (fun k => ratR.mul (ratR.add (ratR.mul (ratR.neg c) (U k)) (ratR.add (ratR.mul (ratR.neg d) (Ji U k)) (V k))) (ratR.add (ratR.mul (ratR.neg c) (U k)) (ratR.add (ratR.mul (ratR.neg d) (Ji U k)) (V k)))) := fun U V => by
    unfold sd
    rw [← hs.ad]
    refine hs.ex _ _ (fun y => ?_)
    show cl c d (U (Sum.inl y)) (U (Sum.inr y)) (V (Sum.inl y)) (V (Sum.inr y)) =
      ratR.add (ratR.mul (ratR.add (ratR.mul (ratR.neg c) (U (Sum.inl y))) (ratR.add (ratR.mul (ratR.neg d) (ratR.neg (U (Sum.inr y)))) (V (Sum.inl y)))) (ratR.add (ratR.mul (ratR.neg c) (U (Sum.inl y))) (ratR.add (ratR.mul (ratR.neg d) (ratR.neg (U (Sum.inr y)))) (V (Sum.inl y)))))
        (ratR.mul (ratR.add (ratR.mul (ratR.neg c) (U (Sum.inr y))) (ratR.add (ratR.mul (ratR.neg d) (U (Sum.inl y))) (V (Sum.inr y)))) (ratR.add (ratR.mul (ratR.neg c) (U (Sum.inr y))) (ratR.add (ratR.mul (ratR.neg d) (U (Sum.inl y))) (V (Sum.inr y)))))
    unfold cl n2
    generalize U (Sum.inl y) = x1
    generalize U (Sum.inr y) = x2
    generalize V (Sum.inl y) = x3
    generalize V (Sum.inr y) = x4
    lib_ring
  rw [a, a, ← p]
  exact (sm_d hs hs).ex _ _ (fun k => by rw [e])

theorem op_t : ∀ (j : Nat) (G : Pt j → Sum Y Y → Q),
    s (fun y => op j (fun x => T (G x) (Sum.inl y)) (fun x => T (G x) (Sum.inr y))) = ratR.mul lam (s (fun y => op j (fun x => G x (Sum.inl y)) (fun x => G x (Sum.inr y))))
  | 0, _ => by
    have z : s (fun _ => ratR.zero) = ratR.zero := by
      have a := hs.ml ratR.zero (fun _ => ratR.zero)
      rw [show ratR.mul ratR.zero ratR.zero = ratR.zero from by lib_ring] at a
      rw [a]
      generalize s (fun _ => ratR.zero) = u
      lib_ring
    show s (fun _ => ratR.zero) = ratR.mul lam (s (fun _ => ratR.zero))
    rw [z]
    lib_ring
  | j + 1, G => by
    have i1 := op_t j (fun x => G (Sum.inl x))
    have i2 := op_t j (fun x => G (Sum.inr x))
    have l := lk_t s T R lam hs hO hJ ratR.one ratR.zero (G (Sum.inr (p0 j))) (G (Sum.inl (p1 j)))
    have o : ∀ x y u v : Q, n2 (ratR.add x (ratR.neg u)) (ratR.add y (ratR.neg v)) = cl ratR.one ratR.zero x y u v := fun x y u v => by
      unfold cl n2
      lib_ring
    have q : ∀ G : Pt (j + 1) → Sum Y Y → Q, s (fun y => op (j + 1) (fun x => G x (Sum.inl y)) (fun x => G x (Sum.inr y))) =
        ratR.add (ratR.add (s (fun y => op j (fun x => G (Sum.inl x) (Sum.inl y)) (fun x => G (Sum.inl x) (Sum.inr y)))) (s (fun y => op j (fun x => G (Sum.inr x) (Sum.inl y)) (fun x => G (Sum.inr x) (Sum.inr y)))))
          (s (fun y => cl ratR.one ratR.zero (G (Sum.inr (p0 j)) (Sum.inl y)) (G (Sum.inr (p0 j)) (Sum.inr y)) (G (Sum.inl (p1 j)) (Sum.inl y)) (G (Sum.inl (p1 j)) (Sum.inr y)))) := fun G => by
      rw [← hs.ad, ← hs.ad]
      refine hs.ex _ _ (fun y => ?_)
      rw [← o]
      rfl
    rw [q G]
    refine (q (fun x => T (G x))).trans ?_
    rw [i1, i2, l]
    lib_ring
end

theorem ring_tn (j : Nat) (c d : Q) : Tn (En j c d) := fun s T R lam hs hO hJ G => by
  have a := op_t s T R lam hs hO hJ j G
  have b := lk_t s T R lam hs hO hJ c d (G (p0 j)) (G (p1 j))
  show s (fun y => ratR.add (op j (fun x => T (G x) (Sum.inl y)) (fun x => T (G x) (Sum.inr y))) (cl c d (T (G (p0 j)) (Sum.inl y)) (T (G (p0 j)) (Sum.inr y)) (T (G (p1 j)) (Sum.inl y)) (T (G (p1 j)) (Sum.inr y)))) =
    ratR.mul lam (s (fun y => ratR.add (op j (fun x => G x (Sum.inl y)) (fun x => G x (Sum.inr y))) (cl c d (G (p0 j) (Sum.inl y)) (G (p0 j) (Sum.inr y)) (G (p1 j) (Sum.inl y)) (G (p1 j) (Sum.inr y)))))
  rw [hs.ad, hs.ad, a, b]
  lib_ring

theorem op_ex : ∀ (j : Nat) (a b a' b' : Pt j → Q), (∀ x, a x = a' x) → (∀ x, b x = b' x) → op j a b = op j a' b'
  | 0, _, _, _, _, _, _ => rfl
  | j + 1, a, b, a', b', h, h' => by
    unfold op
    rw [op_ex j _ _ _ _ (fun x => h (Sum.inl x)) (fun x => h' (Sum.inl x)), op_ex j _ _ _ _ (fun x => h (Sum.inr x)) (fun x => h' (Sum.inr x)), h (Sum.inr (p0 j)), h (Sum.inl (p1 j)), h' (Sum.inr (p0 j)), h' (Sum.inl (p1 j))]

/-- **a ring with any twist** -/
theorem ring_cs (δ : Q) (hδ : YMChain.Pos ratR ratO δ) (δ1 : ratO.le δ ratR.one) (j : Nat) (c d : Q) (h : ratR.add (ratR.mul c c) (ratR.mul d d) = ratR.one) :
    ∃ t : Tr j, On t ∧ Nr δ c d (rt t).1 (rt t).2 ∧ Fit δ t ∧ Cs (ps j) (En j c d) (cT t) (cR t) (l2 j) (er δ (j + 1)) (lm t) := by
  obtain ⟨t, t1, t2, t3, t4⟩ := RingMode.modes δ hδ δ1 j c d h
  refine ⟨t, t1, t2, t3, ps_sm j, fun f h => (pt_le j f h).1, RingMode.full t t1, comm t t1, fun f g e => ?_, l2_nn j, fun f => (t4 f).1, fun f => (t4 f).2⟩
  unfold En
  rw [op_ex j _ _ _ _ (fun x => e (Sum.inl x)) (fun x => e (Sum.inr x)), e, e, e, e]

/-- the form of a slice with three twisted directions -/
def Sl (j : Nat) (w1 w2 w3 : Q × Q) : (Sum (Pt j × (Pt j × Pt j)) (Pt j × (Pt j × Pt j)) → Q) → Q :=
  FF (ps j) (sp (ps j) (ps j)) (En j w1.1 w1.2) (FF (ps j) (ps j) (En j w2.1 w2.2) (En j w3.1 w3.2))

/-- **rational modes of a slice** -/
theorem slice (δ : Q) (hδ : YMChain.Pos ratR ratO δ) (δ1 : ratO.le δ ratR.one) (j : Nat) (w1 w2 w3 : Q × Q) (h1 : ratR.add (ratR.mul w1.1 w1.1) (ratR.mul w1.2 w1.2) = ratR.one)
    (h2 : ratR.add (ratR.mul w2.1 w2.1) (ratR.mul w2.2 w2.2) = ratR.one) (h3 : ratR.add (ratR.mul w3.1 w3.1) (ratR.mul w3.2 w3.2) = ratR.one) :
    ∃ t1 t2 t3 : Tr j, (Nr δ w1.1 w1.2 (rt t1).1 (rt t1).2 ∧ Fit δ t1 ∧ On t1) ∧ (Nr δ w2.1 w2.2 (rt t2).1 (rt t2).2 ∧ Fit δ t2 ∧ On t2) ∧ (Nr δ w3.1 w3.2 (rt t3).1 (rt t3).2 ∧ Fit δ t3 ∧ On t3) ∧
      ∃ T R, Cs (sp (ps j) (sp (ps j) (ps j))) (Sl j w1 w2 w3) T R (ratR.mul (l2 j) (ratR.mul (l2 j) (l2 j))) (ratR.add (ratR.add (er δ (j + 1)) (er δ (j + 1))) (er δ (j + 1)))
        (mm (lm t1) (mm (lm t2) (lm t3))) := by
  obtain ⟨t1, a1, a2, a3, a4⟩ := ring_cs δ hδ δ1 j w1.1 w1.2 h1
  obtain ⟨t2, b1, b2, b3, b4⟩ := ring_cs δ hδ δ1 j w2.1 w2.2 h2
  obtain ⟨t3, c1, c2, c3, c4⟩ := ring_cs δ hδ δ1 j w3.1 w3.2 h3
  have p := prod b4 (ring_tn j _ _) c4 (sw_ps j (ps_sm j))
  exact ⟨t1, t2, t3, ⟨a2, a3, a1⟩, ⟨b2, b3, b1⟩, ⟨c2, c3, c1⟩, _, _, prod a4 (ring_tn j _ _) p (sw_ps j (sm_p (ps_sm j) (ps_sm j)))⟩

end AddRing
#print axioms AddRing.fam
#print axioms AddRing.sm_le
#print axioms AddRing.sm3
#print axioms AddRing.sw_ps
#print axioms AddRing.k1a
#print axioms AddRing.k1b
#print axioms AddRing.k2a
#print axioms AddRing.k2b
#print axioms AddRing.w1
#print axioms AddRing.w2
#print axioms AddRing.tA_a1
#print axioms AddRing.tB_a2
#print axioms AddRing.ev_a2
#print axioms AddRing.tA_j
#print axioms AddRing.tB_j
#print axioms AddRing.di_split
#print axioms AddRing.prod
#print axioms AddRing.lk_t
#print axioms AddRing.op_t
#print axioms AddRing.ring_tn
#print axioms AddRing.op_ex
#print axioms AddRing.ring_cs
#print axioms AddRing.slice

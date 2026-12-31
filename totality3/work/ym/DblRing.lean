/-
  ym/DblRing — T45, CL1-b3 (Band0, region of BandP, step 47m-15ba): the scalar form of the box doubled in time.
  The ring of 2^(i+1) times is two copies lo, hi of the ring of 2^i times.  If f = φ on lo and f = φ + 2 z on hi, then
    dbl   **G(f) = 2 G₊(φ + z) + 2 G₋(z)**, G = Σ_d |U_d f − f|² + μ |f|², G₊ the form of the short box and G₋ the same with a sign after one turn in time.
  This is the hypothesis of ym/DblPiv.split.  The other directions may have any twists.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.DblPiv

namespace DblRing

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open OrthSys HalfOb RingForm RingMode AddRing RingShift BoxShift
open PivFun (su)
open ModeSum (su_ext su_add)
open DblPiv (t2)

/-- the square of a difference -/
def q (a b : Q) : Q := ratR.mul (ratR.add a (ratR.neg b)) (ratR.add a (ratR.neg b))

section
variable {Y : Type} (i : Nat)

/-- the first copy -/
def lo : Sum (Pt i × Y) (Pt i × Y) → Sum (Pt (i + 1) × Y) (Pt (i + 1) × Y)
  | Sum.inl (x, y) => Sum.inl (Sum.inl x, y)
  | Sum.inr (x, y) => Sum.inr (Sum.inl x, y)

/-- the second copy -/
def hi : Sum (Pt i × Y) (Pt i × Y) → Sum (Pt (i + 1) × Y) (Pt (i + 1) × Y)
  | Sum.inl (x, y) => Sum.inl (Sum.inr x, y)
  | Sum.inr (x, y) => Sum.inr (Sum.inr x, y)

variable {t : (Y → Q) → Q}

/-- a sum over the long box -/
theorem two (g : Sum (Pt (i + 1) × Y) (Pt (i + 1) × Y) → Q) : sd (sp (ps (i + 1)) t) (sp (ps (i + 1)) t) g = ratR.add (sd (sp (ps i) t) (sp (ps i) t) (fun k => g (lo i k))) (sd (sp (ps i) t) (sp (ps i) t) (fun k => g (hi i k))) := by
  show ratR.add (ratR.add (ps i (fun x => t (fun y => g (Sum.inl (Sum.inl x, y))))) (ps i (fun x => t (fun y => g (Sum.inl (Sum.inr x, y))))))
      (ratR.add (ps i (fun x => t (fun y => g (Sum.inr (Sum.inl x, y))))) (ps i (fun x => t (fun y => g (Sum.inr (Sum.inr x, y)))))) =
    ratR.add (ratR.add (ps i (fun x => t (fun y => g (Sum.inl (Sum.inl x, y))))) (ps i (fun x => t (fun y => g (Sum.inr (Sum.inl x, y))))))
      (ratR.add (ps i (fun x => t (fun y => g (Sum.inl (Sum.inr x, y))))) (ps i (fun x => t (fun y => g (Sum.inr (Sum.inr x, y))))))
  generalize ps i (fun x => t (fun y => g (Sum.inl (Sum.inl x, y)))) = x1
  generalize ps i (fun x => t (fun y => g (Sum.inl (Sum.inr x, y)))) = x2
  generalize ps i (fun x => t (fun y => g (Sum.inr (Sum.inl x, y)))) = x3
  generalize ps i (fun x => t (fun y => g (Sum.inr (Sum.inr x, y)))) = x4
  lib_ring

theorem sm_t2 {X : Type} {s : (X → Q) → Q} (hs : Sm s) (a b : X → Q) : s (fun x => ratR.add (t2 (a x)) (t2 (b x))) = ratR.add (t2 (s a)) (t2 (s b)) := by
  unfold t2
  rw [hs.ad (fun x => ratR.add (a x) (a x)) (fun x => ratR.add (b x) (b x)), hs.ad, hs.ad]

section
variable (f : Sum (Pt (i + 1) × Y) (Pt (i + 1) × Y) → Q) (φ z : Sum (Pt i × Y) (Pt i × Y) → Q) (hl : ∀ k, f (lo i k) = φ k) (hh : ∀ k, f (hi i k) = ratR.add (φ k) (ratR.add (z k) (z k)))

include hl hh in
/-- a direction of the slice -/
theorem side (T : (Sum Y Y → Q) → Sum Y Y → Q) (hT : Ln T) (k : Sum (Pt i × Y) (Pt i × Y)) :
    ratR.add (q (tA T f (lo i k)) (f (lo i k))) (q (tA T f (hi i k)) (f (hi i k))) = ratR.add (t2 (q (tA T (fun k => ratR.add (φ k) (z k)) k) (ratR.add (φ k) (z k)))) (t2 (q (tA T z k) (z k))) := by
  have key : ∀ (x : Pt i) (l : Sum Y Y), T (fun k => f (lo i (k1 (x, k)))) l = T (a1 φ x) l ∧ T (fun k => f (hi i (k1 (x, k)))) l = ratR.add (T (a1 φ x) l) (ratR.add (T (a1 z x) l) (T (a1 z x) l)) ∧
      T (a1 (fun k => ratR.add (φ k) (z k)) x) l = ratR.add (T (a1 φ x) l) (T (a1 z x) l) := fun x l => by
    have l1 : ∀ g h : Sum Y Y → Q, T (fun k => ratR.add (g k) (h k)) l = ratR.add (T g l) (T h l) := fun g h => by
      refine (hT.ex _ _ (fun k => ?_) l).trans ((hT.ln ratR.one g h l).trans ?_)
      · exact congrArg (fun w => ratR.add w (h k)) (ratR.one_mul _).symm
      · exact congrArg (fun w => ratR.add w (T h l)) (ratR.one_mul _)
    refine ⟨hT.ex _ _ (fun k => hl _) l, ?_, l1 (a1 φ x) (a1 z x)⟩
    exact (hT.ex _ _ (fun k => hh _) l).trans ((l1 (a1 φ x) (fun k => ratR.add (a1 z x k) (a1 z x k))).trans (congrArg (ratR.add (T (a1 φ x) l)) (l1 (a1 z x) (a1 z x))))
  have fin : ∀ (x : Pt i) (l : Sum Y Y) (A B : Q), A = T (fun k => f (lo i (k1 (x, k)))) l → B = T (fun k => f (hi i (k1 (x, k)))) l → ∀ k, ratR.add (q A (f (lo i k))) (q B (f (hi i k))) =
      ratR.add (t2 (q (T (a1 (fun k => ratR.add (φ k) (z k)) x) l) (ratR.add (φ k) (z k)))) (t2 (q (T (a1 z x) l) (z k))) := fun x l A B eA eB k => by
    obtain ⟨c1, c2, c3⟩ := key x l
    rw [eA, eB, c1, c2, c3, hl, hh]
    generalize T (a1 φ x) l = u
    generalize T (a1 z x) l = v
    generalize φ k = u'
    generalize z k = v'
    unfold q t2
    lib_ring
  cases k with
  | inl p => exact fin p.1 (Sum.inl p.2) _ _ (hT.ex _ _ (fun k => by cases k <;> rfl) _) (hT.ex _ _ (fun k => by cases k <;> rfl) _) (Sum.inl p)
  | inr p => exact fin p.1 (Sum.inr p.2) _ _ (hT.ex _ _ (fun k => by cases k <;> rfl) _) (hT.ex _ _ (fun k => by cases k <;> rfl) _) (Sum.inr p)

include hl hh in
/-- the direction of the time -/
theorem time (k : Sum (Pt i × Y) (Pt i × Y)) :
    ratR.add (q (tB (Us (i + 1) ratR.one ratR.zero) f (lo i k)) (f (lo i k))) (q (tB (Us (i + 1) ratR.one ratR.zero) f (hi i k)) (f (hi i k))) =
      ratR.add (t2 (q (tB (Us i ratR.one ratR.zero) (fun k => ratR.add (φ k) (z k)) k) (ratR.add (φ k) (z k)))) (t2 (q (tB (Us i (ratR.neg ratR.one) ratR.zero) z k) (z k))) := by
  rw [hl k, hh k]
  cases k with
  | inl p =>
    obtain ⟨x, y⟩ := p
    have l0 : ∀ x', f (Sum.inl (Sum.inl x', y)) = φ (Sum.inl (x', y)) := fun x' => hl (Sum.inl (x', y))
    have h0 : ∀ x', f (Sum.inl (Sum.inr x', y)) = ratR.add (φ (Sum.inl (x', y))) (ratR.add (z (Sum.inl (x', y))) (z (Sum.inl (x', y)))) := fun x' => hh (Sum.inl (x', y))
    show ratR.add (q (el (ratR.add (ratR.mul ratR.one (f (Sum.inl (Sum.inl (p0 i), y)))) (ratR.neg (ratR.mul ratR.zero (f (Sum.inr (Sum.inl (p0 i), y)))))) (fun x' => f (Sum.inl (x', y))) (el (some (Sum.inr (p0 i))) (fun y => some (Sum.inl y)) (sc i x))) _)
        (q (el (ratR.add (ratR.mul ratR.one (f (Sum.inl (Sum.inl (p0 i), y)))) (ratR.neg (ratR.mul ratR.zero (f (Sum.inr (Sum.inl (p0 i), y)))))) (fun x' => f (Sum.inl (x', y))) (el none (fun y => some (Sum.inr y)) (sc i x))) _) =
      ratR.add (t2 (q (el (ratR.add (ratR.mul ratR.one (ratR.add (φ (Sum.inl (p0 i, y))) (z (Sum.inl (p0 i, y))))) (ratR.neg (ratR.mul ratR.zero (ratR.add (φ (Sum.inr (p0 i, y))) (z (Sum.inr (p0 i, y))))))) (fun x' => ratR.add (φ (Sum.inl (x', y))) (z (Sum.inl (x', y)))) (sc i x)) _))
        (t2 (q (el (ratR.add (ratR.mul (ratR.neg ratR.one) (z (Sum.inl (p0 i, y)))) (ratR.neg (ratR.mul ratR.zero (z (Sum.inr (p0 i, y)))))) (fun x' => z (Sum.inl (x', y))) (sc i x)) _))
    cases sc i x with
    | none =>
      show ratR.add (q (f (Sum.inl (Sum.inr (p0 i), y))) _) (q (ratR.add (ratR.mul ratR.one (f (Sum.inl (Sum.inl (p0 i), y)))) (ratR.neg (ratR.mul ratR.zero (f (Sum.inr (Sum.inl (p0 i), y)))))) _) =
        ratR.add (t2 (q (ratR.add (ratR.mul ratR.one (ratR.add (φ (Sum.inl (p0 i, y))) (z (Sum.inl (p0 i, y))))) (ratR.neg (ratR.mul ratR.zero (ratR.add (φ (Sum.inr (p0 i, y))) (z (Sum.inr (p0 i, y))))))) _))
          (t2 (q (ratR.add (ratR.mul (ratR.neg ratR.one) (z (Sum.inl (p0 i, y)))) (ratR.neg (ratR.mul ratR.zero (z (Sum.inr (p0 i, y)))))) _))
      rw [l0, h0]
      unfold q t2
      lib_ring
    | some x' =>
      show ratR.add (q (f (Sum.inl (Sum.inl x', y))) _) (q (f (Sum.inl (Sum.inr x', y))) _) = ratR.add (t2 (q (ratR.add (φ (Sum.inl (x', y))) (z (Sum.inl (x', y)))) _)) (t2 (q (z (Sum.inl (x', y))) _))
      rw [l0, h0]
      unfold q t2
      lib_ring
  | inr p =>
    obtain ⟨x, y⟩ := p
    have l0 : ∀ x', f (Sum.inr (Sum.inl x', y)) = φ (Sum.inr (x', y)) := fun x' => hl (Sum.inr (x', y))
    have h0 : ∀ x', f (Sum.inr (Sum.inr x', y)) = ratR.add (φ (Sum.inr (x', y))) (ratR.add (z (Sum.inr (x', y))) (z (Sum.inr (x', y)))) := fun x' => hh (Sum.inr (x', y))
    show ratR.add (q (el (ratR.add (ratR.mul ratR.one (f (Sum.inr (Sum.inl (p0 i), y)))) (ratR.mul ratR.zero (f (Sum.inl (Sum.inl (p0 i), y))))) (fun x' => f (Sum.inr (x', y))) (el (some (Sum.inr (p0 i))) (fun y => some (Sum.inl y)) (sc i x))) _)
        (q (el (ratR.add (ratR.mul ratR.one (f (Sum.inr (Sum.inl (p0 i), y)))) (ratR.mul ratR.zero (f (Sum.inl (Sum.inl (p0 i), y))))) (fun x' => f (Sum.inr (x', y))) (el none (fun y => some (Sum.inr y)) (sc i x))) _) =
      ratR.add (t2 (q (el (ratR.add (ratR.mul ratR.one (ratR.add (φ (Sum.inr (p0 i, y))) (z (Sum.inr (p0 i, y))))) (ratR.mul ratR.zero (ratR.add (φ (Sum.inl (p0 i, y))) (z (Sum.inl (p0 i, y)))))) (fun x' => ratR.add (φ (Sum.inr (x', y))) (z (Sum.inr (x', y)))) (sc i x)) _))
        (t2 (q (el (ratR.add (ratR.mul (ratR.neg ratR.one) (z (Sum.inr (p0 i, y)))) (ratR.mul ratR.zero (z (Sum.inl (p0 i, y))))) (fun x' => z (Sum.inr (x', y))) (sc i x)) _))
    cases sc i x with
    | none =>
      show ratR.add (q (f (Sum.inr (Sum.inr (p0 i), y))) _) (q (ratR.add (ratR.mul ratR.one (f (Sum.inr (Sum.inl (p0 i), y)))) (ratR.mul ratR.zero (f (Sum.inl (Sum.inl (p0 i), y))))) _) =
        ratR.add (t2 (q (ratR.add (ratR.mul ratR.one (ratR.add (φ (Sum.inr (p0 i, y))) (z (Sum.inr (p0 i, y))))) (ratR.mul ratR.zero (ratR.add (φ (Sum.inl (p0 i, y))) (z (Sum.inl (p0 i, y)))))) _))
          (t2 (q (ratR.add (ratR.mul (ratR.neg ratR.one) (z (Sum.inr (p0 i, y)))) (ratR.mul ratR.zero (z (Sum.inl (p0 i, y))))) _))
      rw [l0, h0]
      unfold q t2
      lib_ring
    | some x' =>
      show ratR.add (q (f (Sum.inr (Sum.inl x', y))) _) (q (f (Sum.inr (Sum.inr x', y))) _) = ratR.add (t2 (q (ratR.add (φ (Sum.inr (x', y))) (z (Sum.inr (x', y)))) _)) (t2 (q (z (Sum.inr (x', y))) _))
      rw [l0, h0]
      unfold q t2
      lib_ring

/-- the scalar form with the mass μ -/
def G (t : (Y → Q) → Q) (j : Nat) (c s : Q) (U : Nat → (Sum Y Y → Q) → Sum Y Y → Q) (n : Nat) (μ : Q) (f : Sum (Pt j × Y) (Pt j × Y) → Q) : Q :=
  ratR.add (en (sp (ps j) t) (cU j c s U) (n + 1) f) (ratR.mul μ (sd (sp (ps j) t) (sp (ps j) t) (fun k => ratR.mul (f k) (f k))))

include hl hh in
/-- **the doubled box** -/
theorem dbl (ht : Sm t) (U : Nat → (Sum Y Y → Q) → Sum Y Y → Q) (hU : ∀ d, Ln (U d)) (n : Nat) (μ : Q) :
    G t (i + 1) ratR.one ratR.zero U n μ f = ratR.add (t2 (G t i ratR.one ratR.zero U n μ (fun k => ratR.add (φ k) (z k)))) (t2 (G t i (ratR.neg ratR.one) ratR.zero U n μ z)) := by
  have hs := sm_p (ps_sm i) ht
  have hd := sm_d hs hs
  have e1 : ∀ d, Fd (sp (ps (i + 1)) t) (cU (i + 1) ratR.one ratR.zero U d) f = ratR.add (t2 (Fd (sp (ps i) t) (cU i ratR.one ratR.zero U d) (fun k => ratR.add (φ k) (z k)))) (t2 (Fd (sp (ps i) t) (cU i (ratR.neg ratR.one) ratR.zero U d) z)) := fun d => by
    unfold Fd
    rw [two i, ← hd.ad, ← sm_t2 hd]
    refine hd.ex _ _ (fun k => ?_)
    cases d with
    | zero => exact time i f φ z hl hh k
    | succ d => exact side i f φ z hl hh (U d) (hU d) k
  have e2 : sd (sp (ps (i + 1)) t) (sp (ps (i + 1)) t) (fun k => ratR.mul (f k) (f k)) =
      ratR.add (t2 (sd (sp (ps i) t) (sp (ps i) t) (fun k => ratR.mul (ratR.add (φ k) (z k)) (ratR.add (φ k) (z k))))) (t2 (sd (sp (ps i) t) (sp (ps i) t) (fun k => ratR.mul (z k) (z k)))) := by
    rw [two i, ← hd.ad, ← sm_t2 hd]
    refine hd.ex _ _ (fun k => ?_)
    show ratR.add (ratR.mul (f (lo i k)) (f (lo i k))) (ratR.mul (f (hi i k)) (f (hi i k))) = _
    rw [hl, hh]
    generalize φ k = u
    generalize z k = v
    unfold t2
    lib_ring
  have e3 : en (sp (ps (i + 1)) t) (cU (i + 1) ratR.one ratR.zero U) (n + 1) f =
      ratR.add (t2 (en (sp (ps i) t) (cU i ratR.one ratR.zero U) (n + 1) (fun k => ratR.add (φ k) (z k)))) (t2 (en (sp (ps i) t) (cU i (ratR.neg ratR.one) ratR.zero U) (n + 1) z)) := by
    unfold en t2
    rw [← su_add, ← su_add, ← su_add]
    exact su_ext (n + 1) _ _ (fun d _ => e1 d)
  unfold G
  rw [e2, e3]
  generalize en (sp (ps i) t) (cU i ratR.one ratR.zero U) (n + 1) (fun k => ratR.add (φ k) (z k)) = x1
  generalize en (sp (ps i) t) (cU i (ratR.neg ratR.one) ratR.zero U) (n + 1) z = x2
  generalize sd (sp (ps i) t) (sp (ps i) t) (fun k => ratR.mul (ratR.add (φ k) (z k)) (ratR.add (φ k) (z k))) = x3
  generalize sd (sp (ps i) t) (sp (ps i) t) (fun k => ratR.mul (z k) (z k)) = x4
  unfold t2
  lib_ring
end
end

end DblRing
#print axioms DblRing.two
#print axioms DblRing.sm_t2
#print axioms DblRing.side
#print axioms DblRing.time
#print axioms DblRing.dbl

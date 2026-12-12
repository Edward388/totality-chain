/-
  lib/ContAlg.lean — T46 shared library: ε-δ continuous functions into an ordered field (K, P, F), 1 ≠ 0, from any
  closeness space (MetricTop.ESp) form an algebra: constants, negatives, sums and products are continuous,
  and a polynomial of a continuous function is continuous.
    ed_const, ed_neg, ed_add, ed_mul   CtsED S kSp of const, −f, f + g, f g
    ed_comp                             composition of ε-δ continuous maps
    ed_poly                             f continuous ⇒ x ↦ p(f(x)) continuous (PolyCont.ev_ed)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolyCont

namespace LibContAlg
open DetChain LibRing LibCS LibGron LibCauchy LibMetricTop

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)
variable {α : Type} (S : ESp K P α)

theorem ed_const (c : R) : CtsED K P S (kSp K P) (fun _ => c) := fun _ e he =>
  ⟨e, he, fun _ _ => close_refl K P he.1 c⟩

theorem ed_neg (f : α → R) (hf : CtsED K P S (kSp K P) f) : CtsED K P S (kSp K P) (fun x => K.neg (f x)) := fun x e he => by
  obtain ⟨d, hd, h⟩ := hf x e he
  exact ⟨d, hd, fun y hy => close_neg K P (h y hy)⟩

include F in
theorem ed_add (f g : α → R) (hf : CtsED K P S (kSp K P) f) (hg : CtsED K P S (kSp K P) g) :
    CtsED K P S (kSp K P) (fun x => K.add (f x) (g x)) := fun x e he => by
  have hh := half_pos K P F he
  obtain ⟨d1, hd1, h1⟩ := hf x _ hh
  obtain ⟨d2, hd2, h2⟩ := hg x _ hh
  obtain ⟨d, hd, m1, m2⟩ := min2 K P F hd1 hd2
  refine ⟨d, hd, fun y hy => ?_⟩
  have c := close_add K P (h1 y (S.mono _ _ _ _ m1 hy)) (h2 y (S.mono _ _ _ _ m2 hy))
  rw [half_add K P F he] at c
  exact c

include F h10 in
theorem ed_mul (f g : α → R) (hf : CtsED K P S (kSp K P) f) (hg : CtsED K P S (kSp K P) g) :
    CtsED K P S (kSp K P) (fun x => K.mul (f x) (g x)) := fun x e he => by
  obtain ⟨A, hA, bA⟩ := abs_bound K P F (f x)
  obtain ⟨Bg, hBg, bB⟩ := abs_bound K P F (g x)
  have hB : P.nn (K.add Bg K.one) := P.nn_add _ _ hBg (LibOF.nn_one K P)
  obtain ⟨e', pe', le'⟩ := scale K P F h10 he hA hB
  obtain ⟨e1, pe1, l1, l2⟩ := min2 K P F pe' ⟨LibOF.nn_one K P, h10⟩
  obtain ⟨d1, hd1, h1⟩ := hf x _ pe1
  obtain ⟨d2, hd2, h2⟩ := hg x _ pe1
  obtain ⟨d, hd, m1, m2⟩ := min2 K P F hd1 hd2
  refine ⟨d, hd, fun y hy => ?_⟩
  have cf : Close K P e1 (f x) (f y) := h1 y (S.mono _ _ _ _ m1 hy)
  have cg : Close K P e1 (g x) (g y) := h2 y (S.mono _ _ _ _ m2 hy)
  have by' : Close K P (K.add Bg K.one) (g y) K.zero := by
    have t := close_tri K P (close_symm K P cg) bB
    apply close_mono K P _ t
    show P.nn (sub K (K.add Bg K.one) (K.add e1 Bg))
    have q : sub K (K.add Bg K.one) (K.add e1 Bg) = sub K K.one e1 := by unfold sub; lib_ring
    rw [q]; exact l2
  have p := close_prod K P F h10 bA by' (close_mono K P l1 cf) (close_mono K P l1 cg)
  exact close_mono K P le' p

theorem ed_comp {β : Type} (S₂ : ESp K P β) (g : α → β) (f : β → R) (hg : CtsED K P S S₂ g)
    (hf : CtsED K P S₂ (kSp K P) f) : CtsED K P S (kSp K P) (fun x => f (g x)) := fun x e he => by
  obtain ⟨d1, hd1, h1⟩ := hf (g x) e he
  obtain ⟨d, hd, h⟩ := hg x d1 hd1
  exact ⟨d, hd, fun y hy => h1 (g y) (h y hy)⟩

include F h10 in
/-- **A polynomial of a continuous function is continuous.** -/
theorem ed_poly (f : α → R) (hf : CtsED K P S (kSp K P) f) (p : List R) :
    CtsED K P S (kSp K P) (fun x => LibPoly.ev K p (f x)) :=
  ed_comp K P S (kSp K P) f (LibPoly.ev K p) hf (LibPolyCont.ev_ed K P F h10 p)

end LibContAlg

#print axioms LibContAlg.ed_const
#print axioms LibContAlg.ed_neg
#print axioms LibContAlg.ed_add
#print axioms LibContAlg.ed_mul
#print axioms LibContAlg.ed_comp
#print axioms LibContAlg.ed_poly

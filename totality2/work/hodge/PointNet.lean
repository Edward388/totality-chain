/-
  hodge/PointNet.lean — HODGE HB-0: the Riemann net of a form over a 0-simplex depends only on the point of the
  simplex. For d = 0 the determinant gdet 0 _ is 1, so each pulled-back term is coef(σ([])) and two 0-simplices with
  the same point have the same net, grid by grid.
    foldl_congr   two folds with pointwise equal steps agree (by induction, no funext)
    pull0         pullTerm over two 0-simplices with the same point agree
    pullForm0     the same for pullForm
    intNet0       intNet σ ω k n = intNet ρ ω k n for 0-simplices σ, ρ with σ.map [] = ρ.map []
  Lean 4 core plus hodge/HB0Net. Proofs by hand.
-/
import hodge.HB0Net

namespace PointNet
open Open.HodgeF LibRat Open.RQ

theorem foldl_congr {α β : Type} (f g : β → α → β) (hfg : ∀ b a, f b a = g b a) :
    ∀ (l : List α) (b : β), l.foldl f b = l.foldl g b
  | [], _ => rfl
  | a :: l, b => by
    show l.foldl f (f b a) = l.foldl g (g b a)
    rw [hfg b a]
    exact foldl_congr f g hfg l (g b a)

/-- **Over a 0-simplex a pulled-back term depends only on the point.** -/
theorem pull0 (σ ρ : SSimplex) (τ : FTerm) (n : Nat) (hs : σ.d = 0) (hr : ρ.d = 0) (hm : σ.map [] = ρ.map []) :
    pullTerm σ τ [] n = pullTerm ρ τ [] n := by
  unfold pullTerm
  rw [hs, hr, hm]
  rfl

theorem pullForm0 (σ ρ : SSimplex) (ω : Form) (n : Nat) (hs : σ.d = 0) (hr : ρ.d = 0) (hm : σ.map [] = ρ.map []) :
    pullForm σ ω [] n = pullForm ρ ω [] n := by
  unfold pullForm
  exact foldl_congr _ _ (fun s τ => by rw [pull0 σ ρ τ n hs hr hm]) ω gzero

/-- **Two 0-simplices with the same point have the same Riemann net.** -/
theorem intNet0 (σ ρ : SSimplex) (ω : Form) (k n : Nat) (hs : σ.d = 0) (hr : ρ.d = 0) (hm : σ.map [] = ρ.map []) :
    intNet σ ω k n = intNet ρ ω k n := by
  rw [HB0Net.net0 σ ω k n hs, HB0Net.net0 ρ ω k n hr, pullForm0 σ ρ ω n hs hr hm]

end PointNet

#print axioms PointNet.foldl_congr
#print axioms PointNet.pull0
#print axioms PointNet.pullForm0
#print axioms PointNet.intNet0

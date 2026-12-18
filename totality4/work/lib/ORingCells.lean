/-
  lib/ORingCells.lean — T46 shared library: covering an interval (and a rectangle) by cells between arbitrary breakpoints
  in an ordered commutative ring (YMChain.ORing), and the staircase certificate for comparing monotone functions.
  No sortedness of the breakpoints and no uniform width are assumed (compare lib/Cover, lib/ORingCover): only the
  totality of the order is used.
    cell_of       b_0 ≤ x ≤ b_(n+1)  ⇒  ∃ i ≤ n, b_i ≤ x ≤ b_(i+1)
    cover_cells   P on every cell [b_i, b_(i+1)] (i ≤ n)  ⇒  P on [b_0, b_(n+1)]
    cover_rect    P on every cell [b_i, b_(i+1)] × [c_j, c_(j+1)]  ⇒  P on [b_0, b_(n+1)] × [c_0, c_(m+1)]
    stair         f, g nondecreasing on [b_0, b_(n+1)], g(b_(i+1)) ≤ f(b_i) for all i ≤ n  ⇒  g ≤ f on [b_0, b_(n+1)]
    qstair        the same over Q with rational breakpoints
  (For agent3's region covering in the e10 proof: per-region bounds to one statement.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.QBnd

namespace LibORingCells
open DetChain YMChain

section
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- **Every point of [b_0, b_(n+1)] lies in some cell.** -/
theorem cell_of (b : Nat → R) : ∀ n x, O.le (b 0) x → O.le x (b (n + 1)) →
    ∃ i, i ≤ n ∧ O.le (b i) x ∧ O.le x (b (i + 1))
  | 0, _, h0, h1 => ⟨0, Nat.le_refl 0, h0, h1⟩
  | n + 1, x, h0, h1 =>
    match O.le_total x (b (n + 1)) with
    | Or.inl hx =>
      match cell_of b n x h0 hx with
      | ⟨i, hi, hb, hc⟩ => ⟨i, Nat.le.step hi, hb, hc⟩
    | Or.inr hx => ⟨n + 1, Nat.le_refl _, hx, h1⟩

/-- **From cells to the interval.** -/
theorem cover_cells (b : Nat → R) (n : Nat) (P : R → Prop)
    (h : ∀ i, i ≤ n → ∀ x, O.le (b i) x → O.le x (b (i + 1)) → P x) :
    ∀ x, O.le (b 0) x → O.le x (b (n + 1)) → P x := fun x h0 h1 =>
  match cell_of K O b n x h0 h1 with
  | ⟨i, hi, hb, hc⟩ => h i hi x hb hc

/-- **From cells to the rectangle.** -/
theorem cover_rect (b c : Nat → R) (n m : Nat) (P : R → R → Prop)
    (h : ∀ i j, i ≤ n → j ≤ m → ∀ x y, O.le (b i) x → O.le x (b (i + 1)) → O.le (c j) y → O.le y (c (j + 1)) → P x y) :
    ∀ x y, O.le (b 0) x → O.le x (b (n + 1)) → O.le (c 0) y → O.le y (c (m + 1)) → P x y := fun x y hx0 hx1 hy0 hy1 =>
  match cell_of K O b n x hx0 hx1, cell_of K O c m y hy0 hy1 with
  | ⟨i, hi, hb, hb'⟩, ⟨j, hj, hc, hc'⟩ => h i j hi hj x y hb hb' hc hc'

/-- **Staircase certificate.** -/
theorem stair (b : Nat → R) (n : Nat) (f g : R → R)
    (hf : ∀ x y, O.le (b 0) x → O.le x y → O.le y (b (n + 1)) → O.le (f x) (f y))
    (hg : ∀ x y, O.le (b 0) x → O.le x y → O.le y (b (n + 1)) → O.le (g x) (g y))
    (hb0 : ∀ i, i ≤ n → O.le (b 0) (b i)) (hb1 : ∀ i, i ≤ n → O.le (b (i + 1)) (b (n + 1)))
    (hc : ∀ i, i ≤ n → O.le (g (b (i + 1))) (f (b i))) :
    ∀ x, O.le (b 0) x → O.le x (b (n + 1)) → O.le (g x) (f x) :=
  cover_cells K O b n (fun x => O.le (g x) (f x)) (fun i hi x h0 h1 =>
    O.le_trans _ _ _ (hg x (b (i + 1)) (O.le_trans _ _ _ (hb0 i hi) h0) h1 (hb1 i hi))
      (O.le_trans _ _ _ (hc i hi) (hf (b i) x (hb0 i hi) h0 (O.le_trans _ _ _ h1 (hb1 i hi)))))
end

open LibRat LibRatORing in
theorem qstair (b : Nat → Q) (n : Nat) (f g : Q → Q)
    (hf : ∀ x y, ratO.le (b 0) x → ratO.le x y → ratO.le y (b (n + 1)) → ratO.le (f x) (f y))
    (hg : ∀ x y, ratO.le (b 0) x → ratO.le x y → ratO.le y (b (n + 1)) → ratO.le (g x) (g y))
    (hb0 : ∀ i, i ≤ n → ratO.le (b 0) (b i)) (hb1 : ∀ i, i ≤ n → ratO.le (b (i + 1)) (b (n + 1)))
    (hc : ∀ i, i ≤ n → ratO.le (g (b (i + 1))) (f (b i))) :
    ∀ x, ratO.le (b 0) x → ratO.le x (b (n + 1)) → ratO.le (g x) (f x) :=
  stair ratR ratO b n f g hf hg hb0 hb1 hc

end LibORingCells

#print axioms LibORingCells.cell_of
#print axioms LibORingCells.cover_cells
#print axioms LibORingCells.cover_rect
#print axioms LibORingCells.stair
#print axioms LibORingCells.qstair

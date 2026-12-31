/-
  ym/TreeNum — T45, CL1-b3 (Band0, region of BandP, step 47m-15an): the numbering of the links by a tree.
  The a sites off the root are numbered 0, …, a − 1 and the link of the tree which ends at the site i has the number i; the other b links have the numbers a + j.
  If the difference dφ on the tree link i is φ_i plus a combination of φ_0, …, φ_{i−1} (the parent comes before the child, and the link has no twist), then
    tree, link   (φ, B) ↦ B + dφ, with B = 0 on the tree, is a triangular change of variables with ones on the diagonal
    all          mf (mt a p c) f = B + dφ on every link, for f = (φ, B)
  which is the matrix M asked for by ym/RootLow.low and ym/GaugePiv.gauge.  The lattice and its tree are not treated here.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.PivSum

namespace TreeNum

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open PivFun (su mf)
open ModeSum (su_ext su_zero)
open BoxPiv (pick pick_t pick_f su_spl)
open PivCat (sb_ad)

section
variable (a : Nat) (p c : Nat → Nat → Q)

/-- the matrix: p on the tree, c on the other links -/
def mt (i j : Nat) : Q := pick (p i j) (pick (c (i - a) j) ratR.zero (Nat.decLt j a)) (Nat.decLt i a)

theorem tree (f : Nat → Q) (i : Nat) (hi : i < a) : mf (mt a p c) f i = ratR.add (f i) (su i (fun j => ratR.mul (p i j) (f j))) := by
  unfold mf
  rw [su_ext i (fun j => ratR.mul (mt a p c i j) (f j)) (fun j => ratR.mul (p i j) (f j)) (fun j _ => by
    have q : mt a p c i j = p i j := pick_t _ _ hi _
    rw [q])]

theorem link (f : Nat → Q) (j : Nat) : mf (mt a p c) f (a + j) = ratR.add (f (a + j)) (su a (fun k => ratR.mul (c j k) (f k))) := by
  have n : ¬ a + j < a := Nat.not_lt_of_ge (Nat.le_add_right a j)
  have e1 : ∀ k, k < a → mt a p c (a + j) k = c j k := fun k hk => by
    have q : mt a p c (a + j) k = pick (c (a + j - a) k) ratR.zero (Nat.decLt k a) := pick_f _ _ n _
    rw [q, pick_t _ _ hk, sb_ad]
  have e2 : ∀ k, mt a p c (a + j) (a + k) = ratR.zero := fun k => by
    have q : mt a p c (a + j) (a + k) = pick (c (a + j - a) (a + k)) ratR.zero (Nat.decLt (a + k) a) := pick_f _ _ n _
    rw [q]
    exact pick_f _ _ (Nat.not_lt_of_ge (Nat.le_add_right a k)) _
  unfold mf
  rw [su_spl, su_ext j (fun k => ratR.mul (mt a p c (a + j) (a + k)) (f (a + k))) (fun _ => ratR.zero) (fun k _ => by
      rw [e2]
      lib_ring), su_zero,
    su_ext a (fun k => ratR.mul (mt a p c (a + j) k) (f k)) (fun k => ratR.mul (c j k) (f k)) (fun k hk => by rw [e1 k hk])]
  generalize su a (fun k => ratR.mul (c j k) (f k)) = z
  lib_ring

/-- **the change of variables** -/
theorem all (b : Nat) (d : (Nat → Q) → Nat → Q) (hp : ∀ φ i, i < a → d φ i = ratR.add (φ i) (su i (fun j => ratR.mul (p i j) (φ j))))
    (hc : ∀ φ j, j < b → d φ (a + j) = su a (fun k => ratR.mul (c j k) (φ k))) (f φ B : Nat → Q) (h1 : ∀ i, i < a → f i = φ i) (h2 : ∀ j, j < b → f (a + j) = B j) :
    (∀ i, i < a → mf (mt a p c) f i = d φ i) ∧ ∀ j, j < b → mf (mt a p c) f (a + j) = ratR.add (B j) (d φ (a + j)) := by
  refine ⟨fun i hi => ?_, fun j hj => ?_⟩
  · rw [tree a p c f i hi, hp φ i hi, h1 i hi, su_ext i (fun j => ratR.mul (p i j) (f j)) (fun j => ratR.mul (p i j) (φ j)) (fun j hj => by rw [h1 j (Nat.lt_trans hj hi)])]
  · rw [link a p c f j, hc φ j hj, h2 j hj, su_ext a (fun k => ratR.mul (c j k) (f k)) (fun k => ratR.mul (c j k) (φ k)) (fun k hk => by rw [h1 k hk])]
end

end TreeNum
#print axioms TreeNum.tree
#print axioms TreeNum.link
#print axioms TreeNum.all

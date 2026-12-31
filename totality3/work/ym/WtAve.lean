/-
  ym/WtAve — T45, CL1-b3 (Band0, region of BandP, step 47m-15dw): **grid averages with weights**.
  In ym/FunAve and ym/CellRep a grid average of f is compared with the number of the points of the grid.  Then the function of a cell has to be at least 1/2 on the whole grid, which costs
  a factor for every link.  Here the number of the points is replaced by the grid sum of the function of the cell itself: with g_t(y) = g(y t⁻¹),
        ∫ (Σ_t g_t(y)) f(y) dy = ∫ g(y) (Σ_t f(y t)) dy.
  So only the ratio of the largest and the smallest value of Σ_t g_t enters, and this is near 1 when the grid covers the support of g.
    ex       **the exchange**
    dn       if Σ_t g_t ≤ R and Σ_t f(y t) ≥ m where g is not small, then m ∫ g ≤ R ∫ f + e
    up       **if the sums Σ_t g_t of the cells are at least R together, then R ∫ f ≤ Σ (M ∫ g + e) + r**
    ratio    the two together
  The functions of the lattice are not put in here; BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.GridAve

namespace WtAve

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open GaussSum (sm)
open SU2Char (cN)
open CubeMono (I I_cg)
open GridAve (Sg I_ad I_ml I_mo I_nn)

theorem I_0 {Y : Type} (w : Y → Q) (l : List Y) : I ratR w l (fun _ => ratR.zero) = ratR.zero := by
  have h := I_ml w l ratR.zero (fun _ => ratR.zero)
  have e : I ratR w l (fun _ => ratR.zero) = I ratR w l (fun _ => ratR.mul ratR.zero ratR.zero) := I_cg ratR w l _ _ (fun _ => by lib_ring)
  rw [e, h]
  generalize I ratR w l (fun _ => ratR.zero) = x
  lib_ring

section
variable {Y T : Type} (w : Y → Q) (l : List Y) (tr : T → Y → Y) (f : Y → Q)

/-- **the exchange** -/
theorem ex (g : Y → Q) (gi : T → Y → Q) : ∀ X : List T, (∀ t, t ∈ X → I ratR w l (fun y => ratR.mul (gi t y) (f y)) = I ratR w l (fun y => ratR.mul (g y) (f (tr t y)))) →
    I ratR w l (fun y => ratR.mul (sm ratR (fun t => gi t y) X) (f y)) = I ratR w l (fun y => ratR.mul (g y) (Sg tr f X y))
  | [], _ => I_cg ratR w l _ _ (fun y => by
      show ratR.mul ratR.zero (f y) = ratR.mul (g y) ratR.zero
      generalize f y = a
      generalize g y = b
      lib_ring)
  | t :: X, h => by
    have e1 : I ratR w l (fun y => ratR.mul (sm ratR (fun t => gi t y) (t :: X)) (f y)) = ratR.add (I ratR w l (fun y => ratR.mul (gi t y) (f y))) (I ratR w l (fun y => ratR.mul (sm ratR (fun t => gi t y) X) (f y))) := by
      rw [← I_ad]
      refine I_cg ratR w l _ _ (fun y => ?_)
      show ratR.mul (ratR.add (gi t y) (sm ratR (fun t => gi t y) X)) (f y) = _
      generalize sm ratR (fun t => gi t y) X = a
      lib_ring
    have e2 : I ratR w l (fun y => ratR.mul (g y) (Sg tr f (t :: X) y)) = ratR.add (I ratR w l (fun y => ratR.mul (g y) (f (tr t y)))) (I ratR w l (fun y => ratR.mul (g y) (Sg tr f X y))) := by
      rw [← I_ad]
      refine I_cg ratR w l _ _ (fun y => ?_)
      show ratR.mul (g y) (ratR.add (f (tr t y)) (Sg tr f X y)) = _
      generalize Sg tr f X y = a
      lib_ring
    rw [e1, e2, h t (List.Mem.head _), ex g gi X (fun s hs => h s (List.Mem.tail _ hs))]

variable (w0 : ∀ y, ratO.le ratR.zero (w y)) (w1 : ∀ c : Q, I ratR w l (fun _ => c) = c) (f0 : ∀ y, ratO.le ratR.zero (f y)) (X : List T)

include w0 w1 f0 in
/-- **from below** -/
theorem dn (g : Y → Q) (gi : T → Y → Q) (hx : ∀ t, t ∈ X → I ratR w l (fun y => ratR.mul (gi t y) (f y)) = I ratR w l (fun y => ratR.mul (g y) (f (tr t y))))
    (R m e : Q) (hR : ∀ y, y ∈ l → ratO.le (sm ratR (fun t => gi t y) X) R) (hm : ∀ y, y ∈ l → ratO.le (ratR.mul m (g y)) (ratR.add (ratR.mul (g y) (Sg tr f X y)) e)) :
    ratO.le (ratR.mul m (I ratR w l g)) (ratR.add (ratR.mul R (I ratR w l f)) e) := by
  have a := I_mo w l w0 _ _ hm
  rw [I_ml, I_ad, w1, ← ex w l tr f g gi X hx] at a
  have b := I_mo w l w0 (fun y => ratR.mul (sm ratR (fun t => gi t y) X) (f y)) (fun y => ratR.mul R (f y)) (fun y hy => by
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ (hR y hy)) (f0 y)) ?_
    generalize sm ratR (fun t => gi t y) X = a
    lib_ring)
  rw [I_ml] at b
  exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ a) (to_sub ratR ratO _ _ b)) (by lib_ring)

include w0 w1 in
/-- the sum over the cells -/
theorem cells {A : Type} (g : A → Y → Q) (gi : A → T → Y → Q) (M : A → Q) (e : Q) : ∀ C : List A,
    (∀ a, a ∈ C → ∀ t, t ∈ X → I ratR w l (fun y => ratR.mul (gi a t y) (f y)) = I ratR w l (fun y => ratR.mul (g a y) (f (tr t y)))) →
    (∀ a, a ∈ C → ∀ y, y ∈ l → ratO.le (ratR.mul (g a y) (Sg tr f X y)) (ratR.add (ratR.mul (M a) (g a y)) e)) →
    ratO.le (I ratR w l (fun y => ratR.mul (sm ratR (fun a => sm ratR (fun t => gi a t y) X) C) (f y))) (sm ratR (fun a => ratR.add (ratR.mul (M a) (I ratR w l (g a))) e) C)
  | [], _, _ => by
    refine R2aAbs.leq ratR ratO _ _ (Eq.trans (I_cg ratR w l _ (fun _ => ratR.zero) (fun y => ?_)) (I_0 w l))
    show ratR.mul ratR.zero (f y) = ratR.zero
    generalize f y = a
    lib_ring
  | a :: C, hx, hM => by
    have ih := cells g gi M e C (fun b hb => hx b (List.Mem.tail _ hb)) (fun b hb => hM b (List.Mem.tail _ hb))
    have h := I_mo w l w0 _ _ (hM a (List.Mem.head _))
    rw [I_ad, I_ml, w1, ← ex w l tr f (g a) (gi a) X (hx a (List.Mem.head _))] at h
    have e1 : I ratR w l (fun y => ratR.mul (sm ratR (fun a => sm ratR (fun t => gi a t y) X) (a :: C)) (f y)) = ratR.add (I ratR w l (fun y => ratR.mul (sm ratR (fun t => gi a t y) X) (f y)))
        (I ratR w l (fun y => ratR.mul (sm ratR (fun a => sm ratR (fun t => gi a t y) X) C) (f y))) := by
      rw [← I_ad]
      refine I_cg ratR w l _ _ (fun y => ?_)
      show ratR.mul (ratR.add (sm ratR (fun t => gi a t y) X) (sm ratR (fun a => sm ratR (fun t => gi a t y) X) C)) (f y) = _
      generalize sm ratR (fun a => sm ratR (fun t => gi a t y) X) C = u
      generalize sm ratR (fun t => gi a t y) X = v
      lib_ring
    rw [e1]
    show ratO.le _ (ratR.add (ratR.add (ratR.mul (M a) (I ratR w l (g a))) e) (sm ratR (fun a => ratR.add (ratR.mul (M a) (I ratR w l (g a))) e) C))
    exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ h) (to_sub ratR ratO _ _ ih)) (by lib_ring)

include w0 w1 in
/-- **from above** -/
theorem up {A : Type} (g : A → Y → Q) (gi : A → T → Y → Q) (M : A → Q) (e R r : Q) (C : List A)
    (hx : ∀ a, a ∈ C → ∀ t, t ∈ X → I ratR w l (fun y => ratR.mul (gi a t y) (f y)) = I ratR w l (fun y => ratR.mul (g a y) (f (tr t y))))
    (hM : ∀ a, a ∈ C → ∀ y, y ∈ l → ratO.le (ratR.mul (g a y) (Sg tr f X y)) (ratR.add (ratR.mul (M a) (g a y)) e))
    (hR : ∀ y, y ∈ l → ratO.le (ratR.mul R (f y)) (ratR.add (ratR.mul (sm ratR (fun a => sm ratR (fun t => gi a t y) X) C) (f y)) r)) :
    ratO.le (ratR.mul R (I ratR w l f)) (ratR.add (sm ratR (fun a => ratR.add (ratR.mul (M a) (I ratR w l (g a))) e) C) r) := by
  have h := I_mo w l w0 _ _ hR
  rw [I_ml, I_ad, w1] at h
  have k := cells w l tr f w0 w1 X g gi M e C hx hM
  exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ h) (to_sub ratR ratO _ _ k)) (by lib_ring)
end

end WtAve
#print axioms WtAve.I_0
#print axioms WtAve.ex
#print axioms WtAve.dn
#print axioms WtAve.cells
#print axioms WtAve.up

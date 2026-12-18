/-
  hodge/LiftSum.lean — HODGE goal HC-T3d-3c (the lifted corners and their sum): the lifted corners of the lattice
  k m, liftAll d k m = the m c + j for c a corner of the lattice k and j in the cube d m (hodge/CubeList), are
  corners of the lattice k m, and the gadd-sum of a function over them is the double sum over c and j:
      sum over liftAll d k m of t = sum over c in corners d k of (sum over j in cube d m of t (m c + j)).
  With hodge/CornerInj (no point counted twice) this splits the Riemann sum of the lattice k m into the cells of the
  lattice k and the boundary band (HC-T3d).
    liftAll          the lifted corners
    fold_memL        membership in a fold of appends over a list of lists
    liftAll_mem      the lifted corners are corners of the lattice k m
    gsum_fold_appL   sums over a fold of appends over a list of lists
    fold_congrG      sums of equal terms
    lift_sum         the double sum
  Lean 4 core plus hodge/CornerSum, hodge/CornerLift, hodge/CubeList. Proofs by hand.
-/
import hodge.CornerSum
import hodge.CornerLift
import hodge.CubeList

namespace LiftSum
open Open.HodgeF CornerMem CornerLift CubeList CornerSum

/-- The lifted corners m c + j, c in corners d k, j in cube d m. -/
def liftAll (d k m : Nat) : List (List Nat) :=
  (corners d k).foldl (fun acc c => acc ++ (cube d m).map (liftC m c)) []

section
variable {α β : Type} (F : β → List α)

theorem fold_memL {x : α} : ∀ (l : List β) (a : List α),
    x ∈ l.foldl (fun acc c => acc ++ F c) a → x ∈ a ∨ ∃ c, c ∈ l ∧ x ∈ F c
  | [], _, h => Or.inl h
  | c :: l, a, h => by
    cases fold_memL l (a ++ F c) h with
    | inl h1 =>
      cases mem_app_or a (F c) h1 with
      | inl ha => exact Or.inl ha
      | inr hf => exact Or.inr ⟨c, List.Mem.head _, hf⟩
    | inr h2 =>
      obtain ⟨c', hc', hx⟩ := h2
      exact Or.inr ⟨c', List.Mem.tail _ hc', hx⟩

theorem gsum_fold_appL (t : α → GQ) : ∀ (l : List β) (a : List α),
    gsumL t (l.foldl (fun acc c => acc ++ F c) a)
      = gadd (gsumL t a) (l.foldl (fun s c => gadd s (gsumL t (F c))) gzero)
  | [], _ => (gadd_zero _).symm
  | c :: l, a => by
    show gsumL t (l.foldl (fun acc c => acc ++ F c) (a ++ F c))
      = gadd (gsumL t a) (l.foldl (fun s c => gadd s (gsumL t (F c))) (gadd gzero (gsumL t (F c))))
    rw [gsum_fold_appL t l (a ++ F c), gsum_app, fold_shiftG (fun c => gsumL t (F c)) l (gadd gzero (gsumL t (F c))),
      zero_gadd (gsumL t (F c)), gadd_assoc]
    rfl

theorem fold_congrG (f g : β → GQ) (h : ∀ c, f c = g c) : ∀ (l : List β) (a : GQ),
    l.foldl (fun s c => gadd s (f c)) a = l.foldl (fun s c => gadd s (g c)) a
  | [], _ => rfl
  | c :: l, a => by
    show l.foldl (fun s c => gadd s (f c)) (gadd a (f c)) = l.foldl (fun s c => gadd s (g c)) (gadd a (g c))
    rw [h c]
    exact fold_congrG f g h l (gadd a (g c))

end

/-- **The lifted corners are corners of the lattice k m.** -/
theorem liftAll_mem (d k m : Nat) (x : List Nat) (hx : x ∈ liftAll d k m) : x ∈ corners d (k * m) := by
  cases fold_memL (fun c => (cube d m).map (liftC m c)) (corners d k) [] hx with
  | inl h0 => exact nomatch h0
  | inr h1 =>
    obtain ⟨c, hc, hxc⟩ := h1
    obtain ⟨j, hj, e⟩ := mem_map_ex (liftC m c) _ hxc
    have hj' := cube_mem d m j hj
    rw [e]
    exact lift_mem d k m c j hc hj'.1 hj'.2

/-- **The sum over the lifted corners is the double sum over cells and sub-cells.** -/
theorem lift_sum (t : List Nat → GQ) (d k m : Nat) :
    gsumL t (liftAll d k m)
      = (corners d k).foldl (fun s c => gadd s (gsumL (fun j => t (liftC m c j)) (cube d m))) gzero := by
  show gsumL t ((corners d k).foldl (fun acc c => acc ++ (cube d m).map (liftC m c)) []) = _
  rw [gsum_fold_appL (fun c => (cube d m).map (liftC m c)) t (corners d k) []]
  exact (zero_gadd _).trans (fold_congrG _ _ (fun c => gsum_map t (liftC m c) (cube d m)) (corners d k) gzero)

end LiftSum

#print axioms LiftSum.fold_memL
#print axioms LiftSum.gsum_fold_appL
#print axioms LiftSum.fold_congrG
#print axioms LiftSum.liftAll_mem
#print axioms LiftSum.lift_sum

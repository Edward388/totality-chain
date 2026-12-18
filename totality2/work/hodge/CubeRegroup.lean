/-
  hodge/CubeRegroup.lean — HODGE goal HC-T3d-3b (regrouping a cube sum into cells): a gadd-sum over the cube
  [0, m k)^d of the fine grid is the sum over the cells c in [0, k)^d of the coarse grid of the sums over the
  points m c + j, j in [0, m)^d, of the cell (hodge/CornerLift.liftC):
      sum_{x in cube d (m k)} g x = sum_{c in cube d k} sum_{j in cube d m} g (m c + j).
  First in one dimension (range (m k) = the blocks m q + range m), then coordinate by coordinate, swapping the order
  of two finite sums in between.
    gadd_comm, gadd_swap4, gsum_cons, gsum_one, gsum_nil, gsum_zero, gsum_congr, gsum_add, gsum_swap
    range_add          List.range (a + b) = List.range a ++ (List.range b).map (a + ·)
    gsum_range_mul     the one-dimensional regrouping
    gsum_cube_succ     a sum over cube (d + 1) N, first coordinate first
    cube_regroup       the statement
  Lean 4 core plus hodge/CornerCnt, hodge/CubeList, hodge/CornerSum, hodge/CornerLift. Proofs by hand.
-/
import hodge.CornerCnt
import hodge.CubeList
import hodge.CornerSum
import hodge.CornerLift

namespace CubeRegroup
open Open.HodgeF LibRat Open.RQ LibRing CornerSum CubeList CornerLift

local notation "A" => ratR.add

theorem gadd_comm (a b : GQ) : gadd a b = gadd b a := by
  have e1 : A a.1 b.1 = A b.1 a.1 := by lib_ring
  have e2 : A a.2 b.2 = A b.2 a.2 := by lib_ring
  show (A a.1 b.1, A a.2 b.2) = (A b.1 a.1, A b.2 a.2)
  rw [e1, e2]

theorem gadd_swap4 (a b c d : GQ) : gadd (gadd a b) (gadd c d) = gadd (gadd a c) (gadd b d) := by
  rw [gadd_assoc a b (gadd c d), ← gadd_assoc b c d, gadd_comm b c, gadd_assoc c b d, ← gadd_assoc a c (gadd b d)]

section
variable {α β : Type}

theorem gsum_nil (t : α → GQ) : gsumL t [] = gzero := rfl

theorem gsum_cons (t : α → GQ) (x : α) (l : List α) : gsumL t (x :: l) = gadd (t x) (gsumL t l) := by
  show l.foldl (fun s c => gadd s (t c)) (gadd gzero (t x)) = _
  rw [fold_shiftG, zero_gadd]

theorem gsum_one (t : α → GQ) (x : α) : gsumL t [x] = t x := zero_gadd (t x)

theorem gsum_congr (f g : α → GQ) (h : ∀ x, f x = g x) : ∀ l : List α, gsumL f l = gsumL g l
  | [] => rfl
  | x :: l => by
    rw [gsum_cons, gsum_cons, h x, gsum_congr f g h l]

theorem gsum_zero : ∀ l : List α, gsumL (fun _ => gzero) l = gzero
  | [] => rfl
  | x :: l => by
    rw [gsum_cons, gsum_zero l]
    exact zero_gadd gzero

theorem gsum_add (f g : α → GQ) : ∀ l : List α,
    gsumL (fun x => gadd (f x) (g x)) l = gadd (gsumL f l) (gsumL g l)
  | [] => (zero_gadd gzero).symm
  | x :: l => by
    rw [gsum_cons (fun x => gadd (f x) (g x)) x l, gsum_cons f, gsum_cons g, gsum_add f g l]
    exact gadd_swap4 _ _ _ _

/-- **Swapping the order of two finite sums.** -/
theorem gsum_swap (f : α → β → GQ) (lb : List β) : ∀ la : List α,
    gsumL (fun a => gsumL (fun b => f a b) lb) la = gsumL (fun b => gsumL (fun a => f a b) la) lb
  | [] => (gsum_zero lb).symm
  | a :: la => by
    rw [gsum_cons (fun a => gsumL (fun b => f a b) lb) a la, gsum_swap f lb la,
      gsum_congr (fun b => gsumL (fun a => f a b) (a :: la)) (fun b => gadd (f a b) (gsumL (fun a => f a b) la))
        (fun b => gsum_cons _ _ _) lb,
      gsum_add]
end

/-! ## One dimension -/

theorem range_add (a : Nat) : ∀ b : Nat, List.range (a + b) = List.range a ++ (List.range b).map (fun j => a + j)
  | 0 => (CornerCnt.app_nil _).symm
  | b + 1 => by
    show List.range (a + b + 1) = _
    rw [CornerCnt.range_succ (a + b), range_add a b, CornerCnt.range_succ b, CornerCnt.map_app, CornerCnt.app_assoc]
    all_goals rfl

/-- **The one-dimensional regrouping: the blocks m q + [0, m).** -/
theorem gsum_range_mul (g : Nat → GQ) (m : Nat) : ∀ k : Nat,
    gsumL g (List.range (m * k)) = gsumL (fun q => gsumL (fun j => g (m * q + j)) (List.range m)) (List.range k)
  | 0 => rfl
  | k + 1 => by
    show gsumL g (List.range (m * k + m)) = _
    rw [range_add (m * k) m, gsum_app, gsum_map, gsum_range_mul g m k, CornerCnt.range_succ k, gsum_app, gsum_one]
    all_goals rfl

/-! ## The cube -/

/-- **A sum over cube (d + 1) N, first coordinate first.** -/
theorem gsum_cube_succ (g : List Nat → GQ) (d N : Nat) :
    gsumL g (cube (d + 1) N) = gsumL (fun i => gsumL (fun y => g (i :: y)) (cube d N)) (List.range N) := by
  show gsumL g ((List.range N).foldl (fun acc i => acc ++ (cube d N).map (fun j => i :: j)) []) = _
  rw [gsum_fold_app]
  refine (zero_gadd _).trans ?_
  show gsumL (fun i => gsumL g ((cube d N).map (fun j => i :: j))) (List.range N) = _
  exact gsum_congr _ _ (fun i => gsum_map g (fun j => i :: j) (cube d N)) (List.range N)

/-- **The regrouping of a cube sum into the cells of the coarse grid.** -/
theorem cube_regroup (m k : Nat) : ∀ (d : Nat) (g : List Nat → GQ),
    gsumL g (cube d (m * k)) = gsumL (fun c => gsumL (fun j => g (liftC m c j)) (cube d m)) (cube d k)
  | 0, g => by
    show gadd gzero (g []) = gadd gzero (gadd gzero (g (liftC m [] [])))
    rw [zero_gadd (g (liftC m [] []))]
    all_goals rfl
  | d + 1, g => by
    rw [gsum_cube_succ g d (m * k),
      gsum_congr (fun i => gsumL (fun y => g (i :: y)) (cube d (m * k)))
        (fun i => gsumL (fun c => gsumL (fun j => g (i :: liftC m c j)) (cube d m)) (cube d k))
        (fun i => cube_regroup m k d (fun y => g (i :: y))) (List.range (m * k)),
      gsum_range_mul _ m k, gsum_cube_succ _ d k]
    refine gsum_congr _ _ (fun q => ?_) (List.range k)
    show gsumL (fun j0 => gsumL (fun c => gsumL (fun j => g ((m * q + j0) :: liftC m c j)) (cube d m)) (cube d k))
        (List.range m)
      = gsumL (fun c => gsumL (fun j => g (liftC m (q :: c) j)) (cube (d + 1) m)) (cube d k)
    rw [gsum_swap (fun j0 c => gsumL (fun j => g ((m * q + j0) :: liftC m c j)) (cube d m)) (cube d k) (List.range m)]
    refine gsum_congr _ _ (fun c => ?_) (cube d k)
    show gsumL (fun j0 => gsumL (fun j => g ((m * q + j0) :: liftC m c j)) (cube d m)) (List.range m)
      = gsumL (fun j => g (liftC m (q :: c) j)) (cube (d + 1) m)
    rw [gsum_cube_succ (fun j => g (liftC m (q :: c) j)) d m]
    all_goals rfl

end CubeRegroup

#print axioms CubeRegroup.gadd_comm
#print axioms CubeRegroup.gsum_swap
#print axioms CubeRegroup.range_add
#print axioms CubeRegroup.gsum_range_mul
#print axioms CubeRegroup.gsum_cube_succ
#print axioms CubeRegroup.cube_regroup

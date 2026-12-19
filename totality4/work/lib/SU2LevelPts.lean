/-
  lib/SU2LevelPts.lean — T46 shared library: the weighted sums W(g, n) of lib/SU2LevelArea are sums over all labels of
  n marked points: W(g, n) = Σ_(a_1, ..., a_n ≤ k) f(a_1) ... f(a_n) Sf k g [a_1, ..., a_n] 0.
    ls k F n       Σ over all lists l of length n with entries ≤ k of F l
    ls_congr, ls_comb    the sum respects equality and linear combinations
    wt f l         product of the weights of the entries
    Mp_pts         Mp k f n i x = Σ_l wt f l * Ch k l i x
    Hf_pts, Wg_pts the same for the surfaces of genus g with one boundary circle and for closed surfaces
    Wg_count       weight 1:  Wg k 1 g n = Σ_l Sf k g l 0
    pts_check      spot checks
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2LevelArea

namespace LibSU2LevelPts
open LibSU2WalkImages LibSU2LevelMoments LibSU2LevelCG LibSU2LevelChain LibSU2LevelHandle LibSU2LevelSurf LibSU2LevelArea

def ls (k : Nat) : (List Nat → Nat) → Nat → Nat
  | F, 0 => F []
  | F, n + 1 => sN (fun a => ls k (fun l => F (a :: l)) n) (k + 1)

theorem ls_congr (k : Nat) : ∀ n (F G : List Nat → Nat), (∀ l, F l = G l) → ls k F n = ls k G n
  | 0, _, _, h => h []
  | n + 1, _, _, h => sN_congr _ _ (fun a => ls_congr k n _ _ (fun l => h (a :: l))) _

theorem ls_comb (k M : Nat) (c : Nat → Nat) : ∀ n (F : Nat → List Nat → Nat),
    ls k (fun l => sN (fun m => c m * F m l) M) n = sN (fun m => c m * ls k (F m) n) M
  | 0, _ => rfl
  | n + 1, F => by
    show sN (fun a => ls k (fun l => sN (fun m => c m * F m (a :: l)) M) n) (k + 1) = _
    rw [sN_congr _ (fun a => sN (fun m => c m * ls k (fun l => F m (a :: l)) n) M)
        (fun a => ls_comb k M c n (fun m l => F m (a :: l))) (k + 1),
      sN_swap (fun a m => c m * ls k (fun l => F m (a :: l)) n) M (k + 1)]
    exact sN_congr _ _ (fun m => sN_mul_l (c m) (fun a => ls k (fun l => F m (a :: l)) n) (k + 1)) M

def wt (f : Nat → Nat) : List Nat → Nat
  | [] => 1
  | a :: l => f a * wt f l

/-- **Powers of the multiplication matrix as sums over chains.** -/
theorem Mp_pts (k : Nat) (f : Nat → Nat) (x : Nat) : ∀ n i, Mp k f n i x = ls k (fun l => wt f l * Ch k l i x) n
  | 0, i => (Nat.one_mul _).symm
  | n + 1, i => by
    show sN (fun m => sN (fun a => f a * fus k i a m) (k + 1) * Mp k f n m x) (k + 1)
      = sN (fun a => ls k (fun l => f a * wt f l * sN (fun m => fus k i a m * Ch k l m x) (k + 1)) n) (k + 1)
    rw [← sN_assoc f (fun a m => fus k i a m) (fun m => Mp k f n m x) (k + 1)]
    refine sN_congr _ _ (fun a => ?_) (k + 1)
    rw [ls_congr k n _ (fun l => sN (fun m => f a * fus k i a m * (wt f l * Ch k l m x)) (k + 1)) (fun l => by
        rw [← sN_mul_l]
        exact sN_congr _ _ (fun m => by
          generalize fus k i a m = p; generalize wt f l = q; generalize Ch k l m x = r; generalize f a = s; lib_nat) (k + 1)),
      ls_comb k (k + 1) (fun m => f a * fus k i a m) n (fun m l => wt f l * Ch k l m x), ← sN_mul_l]
    exact sN_congr _ _ (fun m => by
      rw [Mp_pts k f x n m]
      generalize fus k i a m = p; generalize f a = s; generalize ls k (fun l => wt f l * Ch k l m x) n = r; lib_nat) (k + 1)

/-- **One boundary circle.** -/
theorem Hf_pts (k : Nat) (f : Nat → Nat) (g n x : Nat) : Hf k f g n x = ls k (fun l => wt f l * Sf k g l x) n := by
  show sN (fun m => Hp k g 0 m * Mp k f n m x) (k + 1) = _
  rw [sN_congr _ (fun m => Hp k g 0 m * ls k (fun l => wt f l * Ch k l m x) n) (fun m => by rw [Mp_pts]) (k + 1),
    ← ls_comb k (k + 1) (Hp k g 0) n (fun m l => wt f l * Ch k l m x)]
  refine ls_congr k n _ _ (fun l => ?_)
  show _ = wt f l * sN (fun m => Hp k g 0 m * Ch k l m x) (k + 1)
  rw [← sN_mul_l]
  exact sN_congr _ _ (fun m => by
    generalize Hp k g 0 m = p; generalize wt f l = q; generalize Ch k l m x = r; lib_nat) (k + 1)

/-- **W(g, n) is the sum over the labels of n marked points.** -/
theorem Wg_pts (k : Nat) (f : Nat → Nat) (g n : Nat) : Wg k f g n = ls k (fun l => wt f l * Sf k g l 0) n := Hf_pts k f g n 0

theorem wt_one : ∀ l, wt (fun _ => 1) l = 1
  | [] => rfl
  | _ :: l => by show 1 * wt _ l = 1; rw [wt_one l]

theorem Wg_count (k g n : Nat) : Wg k (fun _ => 1) g n = ls k (fun l => Sf k g l 0) n :=
  (Wg_pts k _ g n).trans (ls_congr k n _ _ (fun l => by rw [wt_one, Nat.one_mul]))

/-- **Spot checks with the weight f(a) = 3 - a at level 2.** -/
theorem pts_check : ls 2 (fun l => wt (fun a => 3 - a) l * Sf 2 0 l 0) 2 = 14 ∧ ls 2 (fun l => wt (fun a => 3 - a) l * Sf 2 1 l 0) 1 = 10 ∧
    ls 1 (fun _ => 1) 3 = 8 := by decide

end LibSU2LevelPts

#print axioms LibSU2LevelPts.ls_congr
#print axioms LibSU2LevelPts.ls_comb
#print axioms LibSU2LevelPts.Mp_pts
#print axioms LibSU2LevelPts.Hf_pts
#print axioms LibSU2LevelPts.Wg_pts
#print axioms LibSU2LevelPts.wt_one
#print axioms LibSU2LevelPts.Wg_count
#print axioms LibSU2LevelPts.pts_check

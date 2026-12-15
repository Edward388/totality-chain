/-
  ym/MaskCover — T45C-g5 step g5-8 (supports of the family observable, part 2): an observable whose variables lie on
  the links of a time slab lo … hi (ym/SlabVars.SlabV) depends only on the union mask of any plaquette set S that
  contains, for every link (site t c, μ) of the slab, the plaquette at the same site whose plane contains μ.  This
  is the dependence hypothesis (Indep.depOn on the mask) of the clustering bound ym/GapWilsonLimG.
    nth_zadd_l, nth_zadd_r   a nonzero entry of a summand is a nonzero entry of the sum
    mask_mem                 the links of a member of S are in the union mask of S
    planeOf, link_in_quad    the link (z, μ) is a link of the plaquette (z, planeOf μ)
    slab_blocks              SlabV lo hi ⇒ BlockDep.VarsIn on the mask of S (under the covering hypothesis)
    slab_dep                 the dependence on the mask
  Lean 4 core only, no axioms.
-/
import ym.TorusSlab
import ym.SlabVars
import ym.BlockDep

namespace MaskCover

open YMChain hiding Site sites up planes tsh
open Closure Factor Seeds Degree Open.YangMills Open.YangMillsC TorusDeg TorusSlab SiteSum TorusRefl

theorem nthB_mapN : ∀ (x : List Nat) (j : Nat), nthB (x.map nzb) j = nzb (nthN x j)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: x, j + 1 => nthB_mapN x j

theorem nzb_add_l : ∀ a b : Nat, nzb a = true → nzb (a + b) = true
  | 0, _, h => Bool.noConfusion h
  | a + 1, b, _ => by rw [Nat.add_right_comm]; rfl

theorem nzb_add_r : ∀ a b : Nat, nzb b = true → nzb (a + b) = true
  | _, 0, h => Bool.noConfusion h
  | _, _ + 1, _ => rfl

theorem nth_zadd_l : ∀ (u v : List Nat) (l : Nat), nzb (nthN u l) = true → nzb (nthN (GKS.zadd u v) l) = true
  | [], _, _, h => Bool.noConfusion h
  | _ :: _, [], _, h => h
  | a :: _, b :: _, 0, h => nzb_add_l a b h
  | _ :: u, _ :: v, l + 1, h => nth_zadd_l u v l h

theorem nth_zadd_r : ∀ (u v : List Nat) (l : Nat), nzb (nthN v l) = true → nzb (nthN (GKS.zadd u v) l) = true
  | [], _, _, h => h
  | _ :: _, [], _, h => Bool.noConfusion h
  | a :: _, b :: _, 0, h => nzb_add_r a b h
  | _ :: u, _ :: v, l + 1, h => nth_zadd_r u v l h

/-- **the links of a member of S are in the union mask of S** -/
theorem mask_mem (H L l : Nat) (hl : l < L) : ∀ (S : List (Site × (Dir × Dir))) (b : Site × (Dir × Dir)),
    memL b S → inQ l (quadOf H b) = true → nthB ((maskOf H L S).map nzb) l = true
  | [], _, hb, _ => False.elim hb
  | b' :: S, b, hb, hq => by
    rw [nthB_mapN]
    show nzb (nthN (GKS.zadd (vecT L (quadOf H b')) (maskOf H L S)) l) = true
    cases hb with
    | inl e =>
      subst e
      refine nth_zadd_l _ _ l ?_
      rw [← nthB_mapN, GapWilson.nthB_vec L _ l hl]
      exact hq
    | inr h =>
      refine nth_zadd_r _ _ l ?_
      rw [← nthB_mapN]
      exact mask_mem H L l hl S b h hq

/-! ## the plaquette of a link -/

/-- the plane of the plaquette chosen for a link in direction μ -/
def planeOf : Nat → Dir × Dir
  | 0 => (.d0, .d1)
  | 1 => (.d1, .d2)
  | 2 => (.d2, .d3)
  | _ + 3 => (.d2, .d3)

theorem mc_or_l {a b : Bool} (h : a = true) : (a || b) = true := by rw [h]; rfl

theorem mc_or_r {a b : Bool} (h : b = true) : (a || b) = true := by
  cases a with
  | true => rfl
  | false => exact h

theorem mc_beq_self : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => mc_beq_self n

/-- **the link (site t c, μ) is a link of the plaquette (site t c, planeOf μ)** -/
theorem link_in_quad (H t c1 c2 c3 : Nat) : ∀ μ, μ < 4 →
    inQ (idxL H t c1 c2 c3 μ) (quadOf H (site H t c1 c2 c3, planeOf μ)) = true
  | 0, _ => by
    show inQ _ (linkIdx H (site H t c1 c2 c3) .d0, _, _, _) = true
    rw [SiteSum.linkIdx_site]
    exact mc_or_l (mc_beq_self _)
  | 1, _ => by
    show inQ _ (linkIdx H (site H t c1 c2 c3) .d1, _, _, _) = true
    rw [SiteSum.linkIdx_site]
    exact mc_or_l (mc_beq_self _)
  | 2, _ => by
    show inQ _ (linkIdx H (site H t c1 c2 c3) .d2, _, _, _) = true
    rw [SiteSum.linkIdx_site]
    exact mc_or_l (mc_beq_self _)
  | 3, _ => by
    show inQ _ (_, _, _, linkIdx H (site H t c1 c2 c3) .d3) = true
    rw [SiteSum.linkIdx_site H t c1 c2 c3 .d3]
    exact mc_or_r (mc_or_r (mc_or_r (mc_beq_self _)))
  | n + 4, h => absurd (Nat.lt_of_le_of_lt (Nat.le_add_left 4 n) h) (Nat.lt_irrefl 4)

/-- **a slab observable has its variables on the mask of a covering plaquette set** -/
theorem slab_blocks (N H lo hi : Nat) (S : List (Site × (Dir × Dir)))
    (hcov : ∀ t c1 c2 c3 μ, lo ≤ t → t ≤ hi → c1 < 2 * H → c2 < 2 * H → c3 < 2 * H → μ < 4 →
      memL (site H t c1 c2 c3, planeOf μ) S)
    (hhi : hi < 2 * H) (F : MP) (hF : ThetaDep.VarsIn (SlabVars.SlabV N H lo hi) F) :
    BlockDep.VarsIn (2 * N * N) ((maskOf H (nLinks H) S).map nzb) F := fun t ht v hv => by
  obtain ⟨t0, c1, c2, c3, μ, r, hl, hh, h1, h2, h3, hμ, hr, e⟩ := hF t ht v hv
  refine ⟨idxL H t0 c1 c2 c3 μ, r, e, hr, ?_⟩
  have hlt : idxL H t0 c1 c2 c3 μ < nLinks H := by
    rw [LatSides.nLinks_eq]
    exact LatSides.idx_lt H t0 c1 c2 c3 μ (Nat.lt_of_le_of_lt hh hhi) h1 h2 h3 hμ
  exact mask_mem H (nLinks H) _ hlt S _ (hcov t0 c1 c2 c3 μ hl hh h1 h2 h3 hμ) (link_in_quad H t0 c1 c2 c3 μ hμ)

/-- **the dependence of a slab observable on the mask of a covering plaquette set** -/
theorem slab_dep (N H lo hi : Nat) (S : List (Site × (Dir × Dir)))
    (hcov : ∀ t c1 c2 c3 μ, lo ≤ t → t ≤ hi → c1 < 2 * H → c2 < 2 * H → c3 < 2 * H → μ < 4 →
      memL (site H t c1 c2 c3, planeOf μ) S)
    (hhi : hi < 2 * H) (F : MP) (hF : ThetaDep.VarsIn (SlabVars.SlabV N H lo hi) F) :
    Indep.depOn ((maskOf H (nLinks H) S).map nzb) (fun c => HaarGenI.evC N F c) :=
  BlockDep.dep_blocks N _ F (slab_blocks N H lo hi S hcov hhi F hF)

end MaskCover

#print axioms MaskCover.nth_zadd_l
#print axioms MaskCover.nth_zadd_r
#print axioms MaskCover.mask_mem
#print axioms MaskCover.link_in_quad
#print axioms MaskCover.slab_blocks
#print axioms MaskCover.slab_dep

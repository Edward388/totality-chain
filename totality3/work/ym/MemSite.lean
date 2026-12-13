/-
  ym/MemSite — T45C-g5 step 6d(ii): membership of a site given by index coordinates in the site list of the
  periodic box, and of its time-like plaquette in the plaquette list PL (the hypotheses hp0, hq0 of
  GapWilsonLim.gap_wilson_lim for the plaquettes w_t of ym/CSPlaq).
    mem_loop_of, mem_range_of   x < n ⇒ x ∈ List.range n
    mem_coords_of               i < 2H ⇒ i − H ∈ coords H
    mem_site                    all indices < 2H ⇒ site H i ∈ sites H
    plane0                      (d0, ν) is a plane for ν ≠ d0
    mem_PL_site                 (site H t c, (d0, ν)) ∈ PL H
  Lean 4 core only, no axioms.
-/
import ym.TorusDeg
import ym.SiteSum

namespace MemSite

open YMChain hiding Site sites up planes tsh
open Open.YangMills Open.YangMillsC TorusSites TorusDeg SiteSum

theorem mem_loop_of : ∀ (n : Nat) (acc : List Nat) (x : Nat), (x < n ∨ memL x acc) → memL x (List.range.loop n acc)
  | 0, _, x, h => h.elim (fun hx => absurd hx (Nat.not_lt_zero x)) id
  | n + 1, acc, x, h => mem_loop_of n (n :: acc) x (by
      cases h with
      | inl hx =>
        cases Nat.decEq x n with
        | isTrue e => exact Or.inr (Or.inl e)
        | isFalse ne => exact Or.inl (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hx) ne)
      | inr hx => exact Or.inr (Or.inr hx))

theorem mem_range_of (n x : Nat) (h : x < n) : memL x (List.range n) := mem_loop_of n [] x (Or.inl h)

theorem mem_coords_of (H i : Nat) (h : i < 2 * H) : memL (Int.ofNat i - Int.ofNat H) (coords H) :=
  mem_map_of (fun i => Int.ofNat i - Int.ofNat H) i _ (mem_range_of _ i h)

/-- **a site in index coordinates lies in the box** -/
theorem mem_site (H i0 i1 i2 i3 : Nat) (h0 : i0 < 2 * H) (h1 : i1 < 2 * H) (h2 : i2 < 2 * H) (h3 : i3 < 2 * H) :
    memL (site H i0 i1 i2 i3) (sites H) := by
  rw [sites_eq]
  refine mem_cat_of (blk1 H) _ _ (coords H) (mem_coords_of H i0 h0) ?_
  unfold blk1
  refine mem_cat_of (blk2 H _) _ _ (coords H) (mem_coords_of H i1 h1) ?_
  unfold blk2
  refine mem_cat_of (blk3 H _ _) _ _ (coords H) (mem_coords_of H i2 h2) ?_
  unfold blk3
  exact mem_map_of (fun d => (⟨Int.ofNat i0 - Int.ofNat H, Int.ofNat i1 - Int.ofNat H, Int.ofNat i2 - Int.ofNat H, d⟩ : Site))
    _ (coords H) (mem_coords_of H i3 h3)

/-- the time-like planes -/
theorem plane0 (ν : Dir) (hν : ν ≠ Dir.d0) : memL (Dir.d0, ν) planes := by
  cases ν with
  | d0 => exact absurd rfl hν
  | d1 => exact Or.inl rfl
  | d2 => exact Or.inr (Or.inl rfl)
  | d3 => exact Or.inr (Or.inr (Or.inl rfl))

/-- **the time-like plaquette at a site of the box is in PL** -/
theorem mem_PL_site (H t c1 c2 c3 : Nat) (ν : Dir) (hν : ν ≠ Dir.d0) (ht : t < 2 * H) (h1 : c1 < 2 * H)
    (h2 : c2 < 2 * H) (h3 : c3 < 2 * H) : memL (site H t c1 c2 c3, (Dir.d0, ν)) (PL H) :=
  mem_cat_of blkP (site H t c1 c2 c3) _ (sites H) (mem_site H t c1 c2 c3 ht h1 h2 h3)
    (mem_map_of (fun pl => (site H t c1 c2 c3, pl)) _ planes (plane0 ν hν))

end MemSite

#print axioms MemSite.mem_loop_of
#print axioms MemSite.mem_range_of
#print axioms MemSite.mem_coords_of
#print axioms MemSite.mem_site
#print axioms MemSite.plane0
#print axioms MemSite.mem_PL_site

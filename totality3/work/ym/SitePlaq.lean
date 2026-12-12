/-
  ym/SitePlaq — T45C-g7d step 4c: the plaquette matrices of stmt/clay/WilsonG at a site in index coordinates.
    sh_site0..3    (site H i).sh H μ is the site with the μ-th index coordinate replaced by nxt H iμ
    linkM_site     linkM G H (site H i) μ = LM N H i₀ i₁ i₂ i₃ μ.idx
    plaqM_eq       plaqM G H z μ ν = plaqCM N (linkM z μ) (linkM (z + μ) ν) (linkM (z + ν) μ) (linkM z ν)
  Lean 4 core only, no axioms.
-/
import ym.SiteSum
import ym.LatPlaq

namespace SitePlaq

open LibRat Open.YangMills Open.YangMillsC Open.YangMillsC.Lem PlaqEv SiteSum LatPlaq TorusSh

theorem sh_site0 (H i0 i1 i2 i3 : Nat) : (site H i0 i1 i2 i3).sh H .d0 = site H (nxt H i0) i1 i2 i3 := by
  show (⟨up H (Int.ofNat i0 - Int.ofNat H), _, _, _⟩ : Site) = _
  rw [up_site]; rfl

theorem sh_site1 (H i0 i1 i2 i3 : Nat) : (site H i0 i1 i2 i3).sh H .d1 = site H i0 (nxt H i1) i2 i3 := by
  show (⟨_, up H (Int.ofNat i1 - Int.ofNat H), _, _⟩ : Site) = _
  rw [up_site]; rfl

theorem sh_site2 (H i0 i1 i2 i3 : Nat) : (site H i0 i1 i2 i3).sh H .d2 = site H i0 i1 (nxt H i2) i3 := by
  show (⟨_, _, up H (Int.ofNat i2 - Int.ofNat H), _⟩ : Site) = _
  rw [up_site]; rfl

theorem sh_site3 (H i0 i1 i2 i3 : Nat) : (site H i0 i1 i2 i3).sh H .d3 = site H i0 i1 i2 (nxt H i3) := by
  show (⟨_, _, _, up H (Int.ofNat i3 - Int.ofNat H)⟩ : Site) = _
  rw [up_site]; rfl

theorem linkM_site (G : GG) (H i0 i1 i2 i3 : Nat) (μ : Dir) :
    linkM G H (site H i0 i1 i2 i3) μ = LM G.N H i0 i1 i2 i3 μ.idx := by
  show cmVar G.N (linkIdx H (site H i0 i1 i2 i3) μ * (2 * G.N * G.N)) = _
  rw [linkIdx_site]; rfl

/-- the plaquette matrix of WilsonG has the shape plaqCM -/
theorem plaqM_eq (G : GG) (H : Nat) (z : Site) (μ ν : Dir) :
    plaqM G H z μ ν = plaqCM G.N (linkM G H z μ) (linkM G H (z.sh H μ) ν) (linkM G H (z.sh H ν) μ) (linkM G H z ν) := rfl

end SitePlaq

#print axioms SitePlaq.sh_site0
#print axioms SitePlaq.sh_site1
#print axioms SitePlaq.sh_site2
#print axioms SitePlaq.sh_site3
#print axioms SitePlaq.linkM_site
#print axioms SitePlaq.plaqM_eq

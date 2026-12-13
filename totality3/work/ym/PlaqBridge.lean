/-
  ym/PlaqBridge — T45C-g5 step c8: the scaled time-like plaquette w_t of ym/CSPlaq in index coordinates is the
  plaquette code wq of the clustering bound ym/GapWilsonLim at the site (t, c) in the plane (d0, ν):
      w_t(c, ν, d) ≡ wq N (quadOf H (site H t c1 c2 c3, (d0, ν)))     (d = c + ν).
    quadOf_site   quadOf at a site in index coordinates
    ev_wT         the values agree at every point
  Lean 4 core only, no axioms.
-/
import ym.CSPlaq
import ym.SitePlaq
import ym.GapWilson

namespace PlaqBridge

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP WSplit TorusSh LatPlaq SiteSum
  SitePlaq CSPlaq TorusRefl

theorem quadOf_site (H t c1 c2 c3 d1 d2 d3 : Nat) (ν : Dir) (hd : (site H t c1 c2 c3).sh H ν = site H t d1 d2 d3) :
    TorusDeg.quadOf H (site H t c1 c2 c3, (Dir.d0, ν)) =
      (idxL H t c1 c2 c3 0, idxL H (nxt H t) c1 c2 c3 ν.idx, idxL H t d1 d2 d3 0, idxL H t c1 c2 c3 ν.idx) := by
  unfold TorusDeg.quadOf
  show (linkIdx H (site H t c1 c2 c3) Dir.d0, linkIdx H ((site H t c1 c2 c3).sh H Dir.d0) ν,
    linkIdx H ((site H t c1 c2 c3).sh H ν) Dir.d0, linkIdx H (site H t c1 c2 c3) ν) = _
  rw [sh_site0, hd, linkIdx_site, linkIdx_site, linkIdx_site, linkIdx_site]
  rfl

theorem ev_wT (N : Nat) (hN : 0 < N) (H t c1 c2 c3 d1 d2 d3 : Nat) (ν : Dir)
    (hd : (site H t c1 c2 c3).sh H ν = site H t d1 d2 d3) (ρ : Nat → Q) :
    evP ρ (wT N H t c1 c2 c3 ν.idx d1 d2 d3) = evP ρ (GapWilson.wq N (TorusDeg.quadOf H (site H t c1 c2 c3, (Dir.d0, ν)))) := by
  rw [quadOf_site H t c1 c2 c3 d1 d2 d3 ν hd]
  unfold wT
  rw [ev_scale]
  have e : Tq N H t c1 c2 c3 ν.idx d1 d2 d3 = WilsonMatch.rq N
      (idxL H t c1 c2 c3 0, idxL H (nxt H t) c1 c2 c3 ν.idx, idxL H t d1 d2 d3 0, idxL H t c1 c2 c3 ν.idx) := rfl
  rw [e]
  exact (WilsonMatch.wM_ev N hN ρ _).symm

end PlaqBridge

#print axioms PlaqBridge.quadOf_site
#print axioms PlaqBridge.ev_wT

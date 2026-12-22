/-
  ym/LocWit — T45C-g5 step g5-9d: local observables in the sense of ym/LocFam.Loc exist.  The time-like plaquette at
  time 0 (scaled by 1/N), on its four links, satisfies every field: the links have times at most 1, the polynomial is
  bounded by 1, and the polynomials of two boxes have the same value at corresponding evaluations
  (ym/PlaqMap.time_emb).  So the hypothesis of ym/LocInf.loc_inf is not empty, and loc_inf contains the plaquette case.
    plaq_loc     **the plaquette is a local observable**
    plaq_inf     the infinite-volume gap inequality of ym/LocInf for it
  Lean 4 core only, no axioms.
-/
import ym.LocInf
import ym.FamWit

namespace LocWit

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP LinkIntegral
  PlaqMap BoxMap LatQuad LinkShift LocBox LocFam LocInf GapInf FamWit

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

/-- **the time-like plaquette is a local observable** -/
theorem plaq_loc (hN : 0 < G.N) (w c1 c2 c3 ν d1 d2 d3 : Nat) (hw : 2 ≤ w) (c : Cd w c1 c2 c3 ν d1 d2 d3) :
    Loc G h hh w 1 (plaqLk c1 c2 c3 ν d1 d2 d3) (fun H => CSPlaq.wT G.N H 0 c1 c2 c3 ν d1 d2 d3) where
  lb := ⟨wit_time c1 c2 c3 ν d1 d2 d3, wit_box w c1 c2 c3 ν d1 d2 d3 c.h1 c.h2 c.h3 c.k1 c.k2 c.k3⟩
  vars := fun K hK => by
    have c' := cd_mono (Nat.le_trans hK (le_two (K + 1))) c
    exact wit_vars G.N (K + 1) c1 c2 c3 ν d1 d2 d3 (Nat.le_trans (Nat.le_trans hw hK) (le_two (K + 1)))
      c'.h1 c'.h2 c'.h3 c'.k1 c'.k2 c'.k3 c.hν
  bd := fun K hK => by
    have c' := cd_mono (Nat.le_trans hK (le_two (K + 1))) c
    exact CSPlaq.bd_wT G h hh (K + 1) 0 c1 c2 c3 ν d1 d2 d3 hN
      (Nat.lt_of_lt_of_le (Nat.succ_pos K) (le_two (K + 1))) c'.h1 c'.h2 c'.h3 c'.k1 c'.k2 c'.k3 c.hν
  same := fun K d hK ρ => by
    have c1' := cd_mono hK c
    have c' := cd_mono (le_two (K + 1)) c1'
    have h1 : 0 + 1 ≠ K + 1 := Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_trans hw hK))
    have t := time_emb G.N (K + 1) d ρ 0 (Nat.lt_of_lt_of_le (Nat.succ_pos K) (le_two (K + 1))) h1 c1 c2 c3 d1 d2 d3 ν
      c'.h1 c'.h2 c'.h3 c'.k1 c'.k2 c'.k3 c.hν
    rw [emb_lo (K + 1) d 0 (Nat.succ_pos K), emb_lo (K + 1) d c1 c1'.h1, emb_lo (K + 1) d c2 c1'.h2, emb_lo (K + 1) d c3 c1'.h3,
      emb_lo (K + 1) d d1 c1'.k1, emb_lo (K + 1) d d2 c1'.k2, emb_lo (K + 1) d d3 c1'.k3] at t
    show evP ρ (CSPlaq.wT G.N (K + 1 + d) 0 c1 c2 c3 ν d1 d2 d3) = _
    unfold CSPlaq.wT
    rw [WSplit.ev_scale, WSplit.ev_scale, t]

include hh in
/-- **the infinite-volume gap inequality for the plaquette, from the general statement** -/
theorem plaq_inf (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (hB : 0 < 2 * G.N * G.N)
    (β : Q) (mf κf : Nat → Q) (ms κs u x y : Q) (sm : Sm β mf κf ms κs u x y)
    (w c1 c2 c3 ν d1 d2 d3 : Nat) (hw : 2 ≤ w) (c : Cd w c1 c2 c3 ν d1 d2 d3) (a0 st : Nat)
    (r : Q) (hr : ratO.le ratR.zero r) (hr1 : ratPos.nn (sub ratR ratR.one r)) (hur : ratO.le (pwR ratR u st) (ratR.mul r r)) :
    let F0 : Nat → MP := fun H => CSPlaq.wT G.N H 0 c1 c2 c3 ν d1 d2 d3
    RNonneg (rSub (rScale r (Cpc G h hh β (w + 1 + (a0 + 2) + st + 2) (lo G F0 (a0 + 2)) (mir G F0 (a0 + 2))))
      (Cpc G h hh β (w + 1 + (a0 + 2) + st + 2) (lo G F0 (a0 + 2)) (mir G F0 (a0 + 2 + st)))) :=
  loc_inf G h hh hgrp hOX hN hB β mf κf ms κs u x y sm w 1 (Nat.lt_of_lt_of_le (Nat.succ_pos 1) hw) (0, c1, c2, c3, 0)
    [(1, c1, c2, c3, ν), (0, d1, d2, d3, 0), (0, c1, c2, c3, ν)] _ (plaq_loc G h hh hN w c1 c2 c3 ν d1 d2 d3 hw c) a0 st
    r hr hr1 hur

end

end LocWit

#print axioms LocWit.plaq_loc
#print axioms LocWit.plaq_inf

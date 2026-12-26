/-
  lib/acc/AccMixBlock.lean — T46 shared library, P vs NP cell 5' (round 789). **Zero blocks do not change a mixed-weight
  coefficient.** kap g t (AccMixWindow) depends only on the residues mod 6 of the four type counts once Nof >= 2
  (kap_cong); so adding six inputs of one type leaves it unchanged (kap_six). Two gates whose coefficients agree on a set
  L = pair + blocks therefore agree on the pair (pair_from_big). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMixWindow
namespace LibAccMixBlock
set_option autoImplicit false
open LibMod (md md_add_mul)
open LibAccMixDiff (Dpow Per6 Dpow_per)
open LibAccMixWin (Nof)
open LibAccMixRes (per_md)
open LibAccMixWindow (Off kap h6 nof_cong off_cong pow_res2)

/-- **A mixed-weight coefficient depends only on the counts mod 6** (when Nof >= 2). -/
theorem kap_cong (g : Nat → Bool) (hg : Per6 g) (x0 x1 x2 x3 y0 y1 y2 y3 : Nat)
    (e0 : md 6 x0 = md 6 y0) (e1 : md 6 x1 = md 6 y1) (e2 : md 6 x2 = md 6 y2) (e3 : md 6 x3 = md 6 y3)
    (hx : 2 ≤ Nof x0 x1 x2 x3) (hy : 2 ≤ Nof y0 y1 y2 y3) : kap g x0 x1 x2 x3 = kap g y0 y1 y2 y3 := by
  show Dpow 1 (Nof x0 x1 x2 x3) g (Off x2 x3) = Dpow 1 (Nof y0 y1 y2 y3) g (Off y2 y3)
  rw [pow_res2 g hg _ _ hx hy (nof_cong x0 x1 x2 x3 y0 y1 y2 y3 e0 e1 e2 e3)]
  have hp := Dpow_per 1 (Nof y0 y1 y2 y3) g hg
  rw [per_md _ hp (Off x2 x3), per_md _ hp (Off y2 y3), off_cong x2 x3 y2 y3 e2 e3]

theorem md6 (x q : Nat) : md 6 (x + 6 * q) = md 6 x := md_add_mul h6 x q

/-- **Adding blocks of six inputs per type leaves the coefficient unchanged.** -/
theorem kap_six (g : Nat → Bool) (hg : Per6 g) (x0 x1 x2 x3 q0 q1 q2 q3 : Nat) (hx : 2 ≤ Nof x0 x1 x2 x3)
    (hy : 2 ≤ Nof (x0 + 6 * q0) (x1 + 6 * q1) (x2 + 6 * q2) (x3 + 6 * q3)) :
    kap g (x0 + 6 * q0) (x1 + 6 * q1) (x2 + 6 * q2) (x3 + 6 * q3) = kap g x0 x1 x2 x3 :=
  kap_cong g hg _ _ _ _ _ _ _ _ (md6 x0 q0) (md6 x1 q1) (md6 x2 q2) (md6 x3 q3) hy hx

/-- **Agreement on pair + blocks gives agreement on the pair**, for two gates g, G with their own type counts. -/
theorem pair_from_big (g G : Nat → Bool) (hg : Per6 g) (hG : Per6 G)
    (x0 x1 x2 x3 q0 q1 q2 q3 y0 y1 y2 y3 r0 r1 r2 r3 : Nat)
    (hx : 2 ≤ Nof x0 x1 x2 x3) (hy : 2 ≤ Nof y0 y1 y2 y3)
    (hx' : 2 ≤ Nof (x0 + 6 * q0) (x1 + 6 * q1) (x2 + 6 * q2) (x3 + 6 * q3))
    (hy' : 2 ≤ Nof (y0 + 6 * r0) (y1 + 6 * r1) (y2 + 6 * r2) (y3 + 6 * r3))
    (agree : kap g (x0 + 6 * q0) (x1 + 6 * q1) (x2 + 6 * q2) (x3 + 6 * q3)
      = kap G (y0 + 6 * r0) (y1 + 6 * r1) (y2 + 6 * r2) (y3 + 6 * r3)) :
    kap g x0 x1 x2 x3 = kap G y0 y1 y2 y3 := by
  rw [← kap_six g hg x0 x1 x2 x3 q0 q1 q2 q3 hx hx', ← kap_six G hG y0 y1 y2 y3 r0 r1 r2 r3 hy hy']
  exact agree

end LibAccMixBlock

#print axioms LibAccMixBlock.kap_cong
#print axioms LibAccMixBlock.md6
#print axioms LibAccMixBlock.kap_six
#print axioms LibAccMixBlock.pair_from_big

/-
  hodge/LoFill.lean — HODGE goal HC-T1c-e4f (the defect bound at a chosen depth): bisect a starting bracket iv
  (tst2 false at iv.1, true at iv.2, 0 ≤ iv.1, EndOk at iv.2) k times (hodge/OctBisSq.bis_bracket2,
  hodge/BisIn); with a direction d of hodge/LoDir6 (P²ι² ≤ 4|u|², P = 2^k) the defect at the upper end satisfies
    P·|X|² ≤ 32·wid(iv) + 32|u|²,
  a bound independent of k (hodge/LoBracket.bracket_scaled, hodge/LoConst.lo_const).
    lo_fill     the statement
  Lean 4 core plus hodge/LoBracket, hodge/LoConst, hodge/OctBisSq, hodge/BisIn, hodge/KPick. Proofs by hand.
-/
import hodge.LoBracket
import hodge.LoConst
import hodge.OctBisSq
import hodge.BisIn
import hodge.KPick

namespace LoFill
open Open.HodgeF LibRat Open.RQ P1OctBox Bisect QBle OctBis OctBisSq BisIn LoMod LoWedge LoBracket

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "q2" => ratR.add ratR.one ratR.one

/-- **The defect bound at depth k with a constant independent of k.** -/
theorem lo_fill (u d : GQ) (c : Q) (iv : Q × Q) (k : Nat) (hc : ratPos.nn c) (hc2 : ratPos.nn (A q2 (N (M c c))))
    (hiv : ratPos.nn iv.1) (hw0 : ratPos.nn (wid iv)) (eh0 : EndOk c iv.2)
    (h0 : tst2 c (A (M u.1 u.1) (M u.2 u.2)) iv.1 = false) (h1 : tst2 c (A (M u.1 u.1) (M u.2 u.2)) iv.2 = true)
    (hd : nd d = ratR.one) (hρ : ratPos.nn (rho u d))
    (hι : ratPos.nn (A (M (LibRing.castN ratR 4) (A (M u.1 u.1) (M u.2 u.2)))
      (N (M (M (pw k) (pw k)) (M (iota u d) (iota u d)))))) :
    ratPos.nn (A (A (M (M q2 (M q2 (M q2 (M q2 q2)))) (wid iv)) (M (M q2 (M q2 (M q2 (M q2 q2)))) (A (M u.1 u.1) (M u.2 u.2))))
      (N (M (pw k) (xn u d (fd c (bis (tst2 c (A (M u.1 u.1) (M u.2 u.2))) k iv).2)
        (fn c (bis (tst2 c (A (M u.1 u.1) (M u.2 u.2))) k iv).2))))) := by
  have bb := bis_bracket2 c (A (M u.1 u.1) (M u.2 u.2)) k iv h0 h1
  have bi := bis_in (tst2 c (A (M u.1 u.1) (M u.2 u.2))) k iv hw0
  have bo := bis_ord (tst2 c (A (M u.1 u.1) (M u.2 u.2))) k iv hw0
  have hlo : ratPos.nn (bis (tst2 c (A (M u.1 u.1) (M u.2 u.2))) k iv).1 := by
    have t := ratPos.nn_add _ _ bi.1 hiv
    have e : A (A (bis (tst2 c (A (M u.1 u.1) (M u.2 u.2))) k iv).1 (N iv.1)) iv.1
        = (bis (tst2 c (A (M u.1 u.1) (M u.2 u.2))) k iv).1 := by lib_ring
    rw [e] at t
    exact t
  have hhi_nn : ratPos.nn (bis (tst2 c (A (M u.1 u.1) (M u.2 u.2))) k iv).2 := by
    have t := ratPos.nn_add _ _ hlo bo
    have e : A (bis (tst2 c (A (M u.1 u.1) (M u.2 u.2))) k iv).1
        (A (bis (tst2 c (A (M u.1 u.1) (M u.2 u.2))) k iv).2 (N (bis (tst2 c (A (M u.1 u.1) (M u.2 u.2))) k iv).1))
        = (bis (tst2 c (A (M u.1 u.1) (M u.2 u.2))) k iv).2 := by lib_ring
    rw [e] at t
    exact t
  have eh : EndOk c (bis (tst2 c (A (M u.1 u.1) (M u.2 u.2))) k iv).2 :=
    lo_ok c _ iv.2 hc hhi_nn bi.2 eh0
  have hbr := bracket_scaled u d c (bis (tst2 c (A (M u.1 u.1) (M u.2 u.2))) k iv).1
    (bis (tst2 c (A (M u.1 u.1) (M u.2 u.2))) k iv).2 (pw k) hd hρ hc hc2 hlo bo eh bb.1 bb.2.1
    (KPick.pw_one k) hι
  have hwq : ratPos.nn (A (wid iv) (N (M (pw k) (A (bis (tst2 c (A (M u.1 u.1) (M u.2 u.2))) k iv).2
      (N (bis (tst2 c (A (M u.1 u.1) (M u.2 u.2))) k iv).1))))) := by
    have e2 : M (pw k) (A (bis (tst2 c (A (M u.1 u.1) (M u.2 u.2))) k iv).2
        (N (bis (tst2 c (A (M u.1 u.1) (M u.2 u.2))) k iv).1)) = wid iv := bb.2.2
    rw [e2]
    exact self_nn (wid iv)
  exact LoConst.lo_const (pw k) _ (wid iv) _ _ hbr hwq

end LoFill

#print axioms LoFill.lo_fill

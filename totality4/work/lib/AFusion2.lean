/-
  lib/AFusion2.lean — T46 shared library (G2616, for agent3 (SU(2) Haar orthogonality from fusion) / agent1):
    wt_orth_ne     the V_0-coefficient of V_i V_{i+r+1} is 0
    wt_orth_eq     the V_0-coefficient of V_i V_i is p^i         (p = 1: ∫ χ_a χ_b dg = δ_{ab})
    wt_top         the top coefficient: wt(i, r, r + 2i) = 1      (V_{a+b} occurs once)
    wt_bottom      the bottom coefficient: wt(i, r, r) = p^i      (V_{|a−b|} with weight p^{min(a,b)})
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AFusion

namespace LibAFusion2
open LibInt LibAVPoly LibAWeil LibAFusion

theorem wt_orth_ne (p : Int) (i r : Nat) : wt p i (r + 1) 0 = 0 :=
  wt_below p i (r + 1) 0 (Nat.zero_lt_succ r)

theorem wt_orth_eq (p : Int) (i : Nat) : wt p i 0 0 = powZ p i := by
  have h := wt_at p 0 0 i
  rw [Nat.zero_add] at h
  exact h

theorem wt_top (p : Int) (i r : Nat) : wt p i r (r + 2 * i) = 1 := by
  have h := wt_at p r i 0
  exact h

theorem wt_bottom (p : Int) (i r : Nat) : wt p i r r = powZ p i := by
  have h := wt_at p r 0 i
  rw [Nat.zero_add] at h
  exact h

end LibAFusion2

#print axioms LibAFusion2.wt_orth_ne
#print axioms LibAFusion2.wt_orth_eq
#print axioms LibAFusion2.wt_top
#print axioms LibAFusion2.wt_bottom

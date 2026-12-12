/-
  lib/HeckeOpTrunc.lean — T46 shared library (G1488–G1489, agent1 T51): truncation for the divisor-sum Hecke operators.

    cof_le     d ∣ n, 0 < d ⇒ n/d ≤ n
    T_agree    a = b on [1, n·X] ⇒ T_n a = T_n b on [1, X]       (0 < n)
  so T_n a is computable on x ≤ X from the coefficients of a up to n·X (truncated q-expansions).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeOpMul

namespace LibHeckeOpTrunc
open DetChain LibRing LibSum LibDivs LibDivSum LibFastGcd LibCRTList LibHeckeOpMul

variable {R : Type} (K : CRing R)

theorem cof_le {n d : Nat} (hn : 0 < n) (hd : 0 < d) (h : d ∣ n) : cof n d ≤ n :=
  LibPrimePow.le_of_dvd hn (cof_dvd hd h)

theorem T_agree (c : Nat → R) {n X : Nat} (hn : 0 < n) (a b : Nat → R)
    (h : ∀ y, 0 < y → y ≤ X * n → a y = b y) {x : Nat} (hx : 0 < x) (hxX : x ≤ X) :
    T K c n a x = T K c n b x :=
  sum_ext_mem (toSemi K) _ _ _ (fun d hd => by
    obtain ⟨p1, q1⟩ := mem_divs hd
    have dx : d ∣ x := dvd_trans' q1 (fgcd_dvd_left x n)
    have dn : d ∣ n := dvd_trans' q1 (fgcd_dvd_right x n)
    show K.mul (c d) (a (cof x d * cof n d)) = K.mul (c d) (b (cof x d * cof n d))
    rw [h _ (Nat.mul_pos (cof_pos hx p1 dx) (cof_pos hn p1 dn))
      (Nat.mul_le_mul (Nat.le_trans (cof_le hx p1 dx) hxX) (cof_le hn p1 dn))])

end LibHeckeOpTrunc

#print axioms LibHeckeOpTrunc.cof_le
#print axioms LibHeckeOpTrunc.T_agree

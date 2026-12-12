/-
  ym/CgExact — T45, G78m route (f), part 6e(a'): the SU(2) product coefficient of any two lists, exactly, through
  their U(1) Cauchy coefficients C_T and distance coefficients R_D:
    c_n(a·b) + Σ_{D<B} R_D(a,b) [n+2 ≤ D, D ≡ n] = Σ_{T<B'} C_T(a,b) [n ≤ T, T ≡ n]    (B ≥ |a|,|b|;  B' ≥ |a|+|b|).
  Lean 4 core only, no axioms.
-/
import ym.CgUp

namespace CgExact

open YMChain LinkIntegral SU2Char HeatPair ThetaDup2 CgSplit CgSum CgCorr MigdalCone

variable {R : Type} (K : DetChain.CRing R)

theorem cgc_exact (a b : List R) (n B B' : Nat) (ha : a.length ≤ B) (hb : b.length ≤ B)
    (hB' : a.length + b.length ≤ B') :
    K.add (cgc K a b n) (QBinom.sumN K (fun D => K.mul (Rd K a b D) (cN K (lp (n + 2) D))) B)
      = QBinom.sumN K (fun T => K.mul (anti K (fun j k => K.mul (co K a j) (co K b k)) T) (cN K (lp n T))) B' := by
  rw [← corr_sum K (fun D => cN K (lp (n + 2) D)) a b B ha hb, ← cauchy_part K a b (fun T => cN K (lp n T)) B' hB']
  exact cgc_split K a b n

end CgExact

#print axioms CgExact.cgc_exact

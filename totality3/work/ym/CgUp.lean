/-
  ym/CgUp — T45, G78m route (f), part 6e(a): for nonnegative lists the SU(2) product coefficient is at most the
  U(1) (Cauchy) tail of the same parity:
    c_n(a·b) ≤ Σ_{T<B} C_T(a,b) [n ≤ T, T ≡ n],   C_T = Σ_{j+k=T} a_j b_k,  B ≥ |a| + |b|.
  (CgSplit.cgc_split with the nonnegative distance part dropped, then CgSum.cauchy_part.)  Lean 4 core only, no axioms.
-/
import ym.GaussTailR

namespace CgUp

open YMChain LinkIntegral SU2Char HeatPair ThetaDup2 CgSplit CgSum MigdalCone

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem cgc_le (h1 : O.le K.zero K.one) (a b : List R) (ha : ∀ x, memL x a → O.le K.zero x)
    (hb : ∀ x, memL x b → O.le K.zero x) (n B : Nat) (hB : a.length + b.length ≤ B) :
    O.le (cgc K a b n)
      (QBinom.sumN K (fun T => K.mul (anti K (fun j k => K.mul (co K a j) (co K b k)) T) (cN K (lp n T))) B) := by
  have hs := cgc_split K a b n
  have h2 : O.le K.zero (dot K 0 a (fun j => dot K 0 b (fun k => cN K (lp (n + 2) (dist j k))))) :=
    ConeBound.dot_nn K O _ (fun j => ConeBound.dot_nn K O _ (fun k => SU2CharExp.cN_nn K O h1 _) 0 b hb) 0 a ha
  have h3 := O.add_le_add _ _ _ _ (O.le_refl (cgc K a b n)) h2
  rw [hs, DetChain.add_zero'] at h3
  rw [← cauchy_part K a b (fun T => cN K (lp n T)) B hB]
  exact h3

end CgUp

#print axioms CgUp.cgc_le

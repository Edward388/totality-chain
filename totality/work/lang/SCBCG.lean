/-
  lang/SCBCG — SC_MAP step S11-B4c-2c-7: the Clebsch–Gordan strings on the product of two Lefschetz strings. In the
  vectors u_n = L₂ⁿ v_k (lang/SCBStr.it2 of the lowest-weight vector v_k of lang/SCBPrim), the operators of the
  product act as on one string with top position M_k = m + m′ − 2k (lang/SCLam):
      L₂ u_n = u_(n+1)                                    (definition of it2)
      Λ₂ u_(n+1) = c_(M_k)(n + 1) u_n,   c_M(i) = i (M − i + 1)                                     (cg_lam)
      h₂ u_n = (2n − M_k) u_n                                                                       (cg_wt)
  (lang/SCBStr.str_k, it2_wt with w = 2k − m − m′ = −M_k). So the span of u_0, u_1, … is a Lefschetz string of top
  M_k for the triple (L₂, Λ₂, h₂): the strings m + m′, m + m′ − 2, … of the decomposition.
    Mk, cg_lam, cg_wt
  Lean 4 core plus lang/SCBStr (lib_int); proofs by hand, no axioms.
-/
import lang.SCBStr

namespace SCBCG

open SCLam SCBTwo SCBStr

/-- the top position m + m′ − 2k of the k-th string. -/
def Mk (m m' : Int) (k : Nat) : Int := m + m' - 2 * Int.ofNat k

/-- **Λ₂ acts on L₂ⁿ v_k as Λ on the string of top M_k.** -/
theorem cg_lam (m m' : Int) (k n j j' : Nat) :
    Λ2 m m' (it2 (n + 1) (SCBPrim.pv m m' k)) j j' = cc (Mk m m' k) (Int.ofNat (n + 1)) * it2 n (SCBPrim.pv m m' k) j j' := by
  rw [str_k m m' k n j j']
  show -(Int.ofNat (n + 1) * (2 * Int.ofNat k - m - m' + Int.ofNat n)) * it2 n (SCBPrim.pv m m' k) j j'
    = Int.ofNat (n + 1) * (m + m' - 2 * Int.ofNat k - Int.ofNat (n + 1) + 1) * it2 n (SCBPrim.pv m m' k) j j'
  rw [ofNat_succ n]
  lib_int

/-- **h₂ acts on L₂ⁿ v_k as h on the string of top M_k.** -/
theorem cg_wt (m m' : Int) (k n j j' : Nat) :
    h2 m m' (it2 n (SCBPrim.pv m m' k)) j j' = (2 * Int.ofNat n - Mk m m' k) * it2 n (SCBPrim.pv m m' k) j j' := by
  rw [it2_wt m m' (2 * Int.ofNat k - m - m') (SCBPrim.pv m m' k) (SCBPrim.wt_k m m' k) n j j']
  show (2 * Int.ofNat k - m - m' + 2 * Int.ofNat n) * it2 n (SCBPrim.pv m m' k) j j'
    = (2 * Int.ofNat n - (m + m' - 2 * Int.ofNat k)) * it2 n (SCBPrim.pv m m' k) j j'
  lib_int

end SCBCG

#print axioms SCBCG.Mk
#print axioms SCBCG.cg_lam
#print axioms SCBCG.cg_wt

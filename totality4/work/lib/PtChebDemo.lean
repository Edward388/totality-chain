/-
  lib/PtChebDemo.lean — T46 shared library: lib_ring inside the polynomial ring Pt K combines the chain
  rule (lib/PtDer) with T_m ∘ T_n = T_(m n) (lib/PtCheb):
    Cp_mul           c d as constants:  Cp c · Cp d = Cp (c d)
    cheb_chain       m n · (U_(m−1) ∘ T_n) · U_(n−1) = (m n) · U_(m n − 1)     (m = m'+1, n = n'+1)
    cheb_chain'      the same with the constant m n written as the product of the constants m and n
    demo_T2          T_2 = 2x² − 1 over Int, in normal form
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtCheb

namespace LibPtChebDemo
open DetChain LibRing LibPoly LibSylvRes LibSylvScal LibCfMul LibResCoprime LibPolyNorm LibPolyCRing
  LibPolyComp LibCompLaws LibPolyEv LibPtComp LibPtDer LibPtCheb

variable {R : Type} [DecidableEq R] (K : CRing R)

theorem Cp_mul (c d : R) : (polyR K).mul (Cp K c) (Cp K d) = Cp K (K.mul c d) := by
  show (polyR K).mul (emb K [c]) (emb K [d]) = emb K [K.mul c d]
  rw [← emb_mul]
  exact emb_ext K _ _ (fun j => by
    rw [cf_mulP_single]
    cases j with
    | zero => rfl
    | succ j => show K.mul c K.zero = K.zero; lib_ring)

/-- **Chain rule on T_m ∘ T_n = T_(m n), computed two ways.** -/
theorem cheb_chain (m' n' : Nat) :
    (polyR K).mul (Cp K (castN K (m' + 1))) ((polyR K).mul (Cp K (castN K (n' + 1)))
      ((polyR K).mul (compT K (Tt K (n' + 1)) (Ut K m')) (Ut K n')))
    = (polyR K).mul (Cp K (castN K ((m' + 1) * (n' + 1)))) (Ut K ((m' + 1) * n' + m')) := by
  have h1 := derT_comp K (Tt K (n' + 1)) (Tt K (m' + 1))
  rw [Tt_comp, Tt_der, Tt_der, compT_mul, compT_C] at h1
  have h2 : derT K (Tt K ((m' + 1) * (n' + 1)))
      = (polyR K).mul (Cp K (castN K ((m' + 1) * (n' + 1)))) (Ut K ((m' + 1) * n' + m')) :=
    Tt_der K ((m' + 1) * n' + m')
  rw [← h2, h1]
  lib_ring

theorem cheb_chain' (m' n' : Nat) :
    (polyR K).mul (Cp K (castN K (m' + 1))) ((polyR K).mul (Cp K (castN K (n' + 1)))
      ((polyR K).mul (compT K (Tt K (n' + 1)) (Ut K m')) (Ut K n')))
    = (polyR K).mul (Cp K (castN K (m' + 1))) ((polyR K).mul (Cp K (castN K (n' + 1)))
      (Ut K ((m' + 1) * n' + m'))) := by
  rw [cheb_chain, LibRingZ.castN_mul', ← Cp_mul]
  lib_ring

theorem demo_T2 : (Tt LibInt.intR 2).1 = [-1, 0, 2] := by decide

end LibPtChebDemo

#print axioms LibPtChebDemo.Cp_mul
#print axioms LibPtChebDemo.cheb_chain
#print axioms LibPtChebDemo.cheb_chain'
#print axioms LibPtChebDemo.demo_T2

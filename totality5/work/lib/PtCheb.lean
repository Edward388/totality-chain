/-
  lib/PtCheb.lean — T46 shared library: Chebyshev polynomials as elements of the polynomial ring Pt K of
  lib/PolyCRing, and their classical identities as equalities in Pt K:
    Tt n, Ut n           T_n, U_n in normal form
    Tt_rec, Ut_rec       T_(n+2) = 2x T_(n+1) − T_n,  U_(n+2) = 2x U_(n+1) − U_n
    Tt_comp              T_m ∘ T_n = T_(m n)
    Tt_der               T_(n+1)' = (n+1) U_n
    Tt_prod              2 T_a T_(a+d) = T_(2a+d) + T_d
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtDer
import lib.PolyCRingDemo
import lib.ChebDer

namespace LibPtCheb
open DetChain LibRing LibPoly LibSylvRes LibSylvScal LibCfMul LibResCoprime LibPolyNorm LibPolyCRing
  LibPolyComp LibCompLaws LibPolyEv LibPtComp LibPtDer LibChebPoly LibChebU LibChebComp LibChebDer
  LibPolyCRingDemo

variable {R : Type} [DecidableEq R] (K : CRing R)

/-- T_n and U_n in normal form. -/
def Tt (n : Nat) : Pt K := emb K (chT K n)
def Ut (n : Nat) : Pt K := emb K (chU K n)

/-- The element 2 of Pt K. -/
def twoT : Pt K := (polyR K).add (polyR K).one (polyR K).one

theorem Tt_rec (n : Nat) :
    Tt K (n + 2) = (polyR K).add ((polyR K).mul (Xp K) ((polyR K).mul (twoT K) (Tt K (n + 1))))
      ((polyR K).neg (Tt K n)) := by
  show emb K (addP K (K.zero :: mulC K (two K) (chT K (n + 1))) (mulC K (K.neg K.one) (chT K n))) = _
  rw [emb_add, emb_neg, emb_cons0, emb_mulC, emb_two]; rfl

theorem Ut_rec (n : Nat) :
    Ut K (n + 2) = (polyR K).add ((polyR K).mul (Xp K) ((polyR K).mul (twoT K) (Ut K (n + 1))))
      ((polyR K).neg (Ut K n)) := rel_U K n

/-- **T_m ∘ T_n = T_(m n) in Pt K.** -/
theorem Tt_comp (m n : Nat) : compT K (Tt K n) (Tt K m) = Tt K (m * n) := by
  show compT K (Tt K n) (emb K (chT K m)) = emb K (chT K (m * n))
  rw [compT_emb]
  exact emb_ext K _ _ (fun j => (LibCompBridge.compP_inner K _ _ (cf_trim K _) (chT K m) j).trans
    (cheb_comp K m n j))

/-- **T_(n+1)' = (n+1) U_n in Pt K.** -/
theorem Tt_der (n : Nat) : derT K (Tt K (n + 1)) = (polyR K).mul (Cp K (castN K (n + 1))) (Ut K n) := by
  show derT K (emb K (chT K (n + 1))) = _
  rw [derT_emb, emb_ext K _ _ (der_T K n), emb_mulC]; rfl

/-- **Product formula 2 T_a T_(a+d) = T_(2a+d) + T_d in Pt K.** -/
theorem Tt_prod (a d : Nat) :
    (polyR K).mul (twoT K) ((polyR K).mul (Tt K a) (Tt K (a + d))) = (polyR K).add (Tt K (a + a + d)) (Tt K d) := by
  have h := emb_ext K _ _ (prod_formula K a d)
  rw [emb_mulC, emb_mul, emb_add, emb_two] at h
  exact h

end LibPtCheb

#print axioms LibPtCheb.Tt_rec
#print axioms LibPtCheb.Ut_rec
#print axioms LibPtCheb.Tt_comp
#print axioms LibPtCheb.Tt_der
#print axioms LibPtCheb.Tt_prod

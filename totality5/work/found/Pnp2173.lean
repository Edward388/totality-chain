/-
  T330 piece 2173. found/Pnp2173 -- the instruction list of the outer cone body (route (a)-2, concrete
  checker H10 step (v), part (E6) F6d). OBAtL is the outer body OBAt (Pnp2144): the comparison of the
  number with the branch, the J test of the number, the any-scan, the J test of the scanned number and the
  predecessor test, one after another, with the cell labels of the predecessor test given by aF
  (Pnp2172). ob_of_code: a program holding OBAtL at o has OBAt at o. (The generated OBAt_of_code of
  Pnp2164 is not used: OBAt is an existential definition and the generator gave its children one label.)

  OBAtL, ob_of_code.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2172

namespace Found.Pnp2173

set_option autoImplicit false

open Found.Pnp774 (IIns)
open Found.Pnp1921 (CodeAt)
open Found.Pnp1929 (code_app code_eq)
open Found.Pnp2164 (AnyAtL AnyAtL_len AnyAt_of_code)
open Found.Pnp2171 (EqCpAtL EqCpAtL_len EqCpAt_of_code)
open Found.Pnp2172 (JTestAtL jtest_len jtest_of_code PrAtL pr_of_code aF)

def OBAtL (o k k2 Sw S G D Cc Z Pt Nj P T Jr X0 pp C H K Yes No : Nat) (Wps : Nat -> List Bool) : List IIns :=
  EqCpAtL o X0 Jr (G + 1) (G + 4) (G + 2) Yes (o + 72) ++
    (JTestAtL (o + 72) k Sw G D X0 Cc Z Pt Nj No (o + 238) ++
    (AnyAtL (o + 238) k2 pp C H (o + 298) Yes No ++
    (JTestAtL (o + 298) k Sw G D (H + 3) Cc Z Pt Nj (o + 238 + 53) (o + 464) ++
    PrAtL (o + 464) k S G (H + 3) X0 D P T Z K (o + 238 + 57) (o + 238 + 53) Wps)))

theorem ob_of_code (q : List IIns) (o k k2 Sw S G D Cc Z Pt Nj P T Jr X0 pp C H K Yes No : Nat) (Wps : Nat -> List Bool)
    (h : CodeAt q o (OBAtL o k k2 Sw S G D Cc Z Pt Nj P T Jr X0 pp C H K Yes No Wps)) :
    Found.Pnp2144.OBAt q o k k2 Sw S G D Cc Z Pt Nj P T Jr X0 pp C H K Yes No (aF (o + 464) K (o + 238 + 53) Wps) Wps := by
  obtain ⟨c1, r1⟩ := code_app q _ _ _ h
  rw [EqCpAtL_len] at r1
  obtain ⟨c2, r2⟩ := code_app q _ _ _ r1
  rw [jtest_len] at r2
  obtain ⟨c3, r3⟩ := code_app q _ _ _ (code_eq q _ (o + 238) _ rfl r2)
  rw [AnyAtL_len] at r3
  obtain ⟨c4, r4⟩ := code_app q _ _ _ (code_eq q _ (o + 298) _ rfl r3)
  rw [jtest_len] at r4
  have c5 := code_eq q _ (o + 464) _ rfl r4
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, EqCpAt_of_code q o X0 Jr (G + 1) (G + 4) (G + 2) Yes (o + 72) c1,
    jtest_of_code q _ k Sw G D X0 Cc Z Pt Nj No (o + 238) c2,
    AnyAt_of_code q _ k2 pp C H (o + 298) Yes No c3,
    jtest_of_code q _ k Sw G D (H + 3) Cc Z Pt Nj (o + 238 + 53) (o + 464) c4,
    pr_of_code q _ k S G (H + 3) X0 D P T Z K (o + 238 + 57) (o + 238 + 53) Wps c5⟩

end Found.Pnp2173

#print axioms Found.Pnp2173.OBAtL
#print axioms Found.Pnp2173.ob_of_code

/-
  T330 piece 3513. found/Pnp3513 -- H67 route (i), step 8f-4e: the decider's step bound as a polynomial expression.
  The bound dX of dec_runX (Pnp3503) is built from + and * with constants, so it is pe dXE for an explicit polynomial
  expression dXE (pe_dXE). So if every size the decider meets is at most pe eQ n for one polynomial expression eQ,
  the decider stops within pe (comp dXE eQ) n steps, again a polynomial in n (dec_runP).
    * t3E, cXE, cAXE, bXE, cBXE, hBXE, lBXE, oBXE, dXE, pe_dXE, dec_runP.
  CIC dependence: none.
-/
import found.Pnp3503
namespace Found.Pnp3513
set_option autoImplicit false
open Found.Pnp3 (PE pe comp pe_comp)
open Found.Pnp3503 (cX t3 cAX bX cBX hBX lBX oBX dX)

def t3E : PE := .add (.add (.mul (.c 3) .x) (.c 1)) (.add (.mul (.c 3) .x) (.c 1))
def cXE : PE := .add (.add (.mul (.c 8) .x) (.c 4))
  (.mul (.add (.add (.add .x (.c 1)) (.mul (.c 3) .x)) (.c 3)) (.add .x (.c 1)))
def cAXE : PE := .add (.add (.add (.add (.add t3E (.c 1)) .x) cXE) t3E) (.c 1)
def bXE : PE := .add (.add (.add (.add t3E (.c 1)) .x) cXE) t3E
def cBXE : PE := .add (.add (.add (.mul (.c 10) .x) (.c 3)) (.add (.mul (.add bXE (.c 2)) .x) (.c 1)))
  (.add (.add (.add (.add (.add t3E (.c 1)) .x) cXE) t3E) (.c 1))
def hBXE : PE := .add (.add (.add (.add (.add (.mul (.c 10) .x) (.c 3)) (.mul (.add .x (.c 1)) (.add (.mul (.c 5) .x) (.c 12))))
  (.add (.add (.mul (.c 10) .x) (.c 3)) (.add (.mul (.c 3) .x) (.c 1)))) cAXE) cAXE
def lBXE : PE := .add (.mul .x (.add cBXE (.c 2))) (.c 1)
def oBXE : PE := .add cAXE (.add (.mul (.c 3) .x) (.c 1))
/-- the decider's step bound as a polynomial expression. -/
def dXE : PE := .add (.add hBXE lBXE) oBXE

theorem pe_dXE (X : Nat) : pe dXE X = dX X := rfl

/-- **the decider stops within a polynomial number of steps.** -/
theorem dec_runP (eQ : PE) (n X : Nat) (hX : X <= pe eQ n) (NN : Nat) (hN : NN <= dX X) :
    NN <= pe (comp dXE eQ) n := by
  rw [pe_comp]
  exact Nat.le_trans hN (Found.Pnp3.pe_mono X (pe eQ n) hX dXE)

end Found.Pnp3513

#print axioms Found.Pnp3513.pe_dXE
#print axioms Found.Pnp3513.dec_runP

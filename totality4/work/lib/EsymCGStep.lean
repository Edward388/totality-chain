/-
  lib/EsymCGStep.lean — T46 shared library: the step of the Clebsch-Gordan induction on the first factor.
    rts_shift_be    rts i (j+1) = (rts i j) scaled by be                   (entry by entry)
    rts_succ_split  rts (k+1) 0 = al^(k+1) be^0 :: (rts k 0) scaled by be
    prod_rts_succ   prodList (rts (a+1) 0) M = M scaled by al^(a+1) be^0 ++ (prodList (rts a 0) M) scaled by be
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymPermCG

namespace LibEsymCGStep
open DetChain LibRing LibNewton LibEsymProdL LibTlatSymEsym LibEsymPermCG

section
variable {V : Type} (K : CRing V)
variable (al be : V)

theorem rts_shift_be : ∀ i j : Nat, rts K al be i (j + 1) = (rts K al be i j).map (K.mul be)
  | 0, j => by
    show [K.mul (LibTlatUpPow.pw K be j) be] = [K.mul be (LibTlatUpPow.pw K be j)]
    rw [show K.mul (LibTlatUpPow.pw K be j) be = K.mul be (LibTlatUpPow.pw K be j) from by lib_ring]
  | i + 1, j => by
    show K.mul (LibTlatUpPow.pw K al (i + 1)) (K.mul (LibTlatUpPow.pw K be j) be) :: rts K al be i (j + 1 + 1)
      = K.mul be (K.mul (LibTlatUpPow.pw K al (i + 1)) (LibTlatUpPow.pw K be j))
        :: (rts K al be i (j + 1)).map (K.mul be)
    rw [rts_shift_be i (j + 1), show K.mul (LibTlatUpPow.pw K al (i + 1)) (K.mul (LibTlatUpPow.pw K be j) be)
        = K.mul be (K.mul (LibTlatUpPow.pw K al (i + 1)) (LibTlatUpPow.pw K be j)) from by lib_ring]

theorem rts_succ_split (k : Nat) : rts K al be (k + 1) 0
    = K.mul (LibTlatUpPow.pw K al (k + 1)) (LibTlatUpPow.pw K be 0) :: (rts K al be k 0).map (K.mul be) := by
  show K.mul (LibTlatUpPow.pw K al (k + 1)) (LibTlatUpPow.pw K be 0) :: rts K al be k (0 + 1) = _
  rw [rts_shift_be K al be k 0]

/-- **Peeling the top root off the first factor.** -/
theorem prod_rts_succ (a : Nat) (M : List V) : prodList K (rts K al be (a + 1) 0) M
    = M.map (K.mul (K.mul (LibTlatUpPow.pw K al (a + 1)) (LibTlatUpPow.pw K be 0)))
      ++ (prodList K (rts K al be a 0) M).map (K.mul be) := by
  rw [rts_succ_split K al be a]
  show M.map _ ++ prodList K ((rts K al be a 0).map (K.mul be)) M = _
  rw [prod_map_left K be M]
end

end LibEsymCGStep

#print axioms LibEsymCGStep.rts_shift_be
#print axioms LibEsymCGStep.rts_succ_split
#print axioms LibEsymCGStep.prod_rts_succ

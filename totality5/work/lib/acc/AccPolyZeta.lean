/-
  lib/acc/AccPolyZeta.lean — T46 shared library, ACC0 groundwork (P vs NP step 3): a bit-mask polynomial with integer
  coefficients (lib/acc/AccMultilin) is evaluated at all 2^n inputs by one zeta table (lib/acc/AccZetaT), and a
  symmetric gate g on its value is read off the same table.
    coefF P T        the total coefficient of the mask T in P
    AllLtP B P       every mask of P is below B
    zeta_eval        zetaR n (coefF P) x = evalM n x P
    valsP n P g      [g (value at x) | x = 0 … 2^n − 1] from the one table
    valsP_spec       entry x of valsP is g (evalM n x P), for x < 2^n
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccZetaT

namespace LibAccPolyZeta
open LibMod LibInt LibAccMultilin LibAccZeta LibAccSymAnd LibAccZetaT

def coefF : PolM → Nat → Int
  | [], _ => 0
  | t :: P, T => t.2 * dl t.1 T + coefF P T

def AllLtP (B : Nat) : PolM → Prop
  | [] => True
  | t :: P => t.1 < B ∧ AllLtP B P

theorem zeta_sumP (n x : Nat) : ∀ P : PolM, AllLtP (p2 n) P →
    sumR (p2 n) (fun T => coefF P T * ind (subB n T x)) = evalM n x P
  | [], _ => by
    show sumR (p2 n) (fun T => 0 * ind (subB n T x)) = 0
    exact (sumR_mul 0 (fun T => ind (subB n T x)) (p2 n)).trans
      (by generalize sumR (p2 n) (fun T => ind (subB n T x)) = a; lib_int)
  | t :: P, h => by
    have e := sumR_congr (fun T => coefF (t :: P) T * ind (subB n T x))
      (fun T => t.2 * (dl t.1 T * ind (subB n T x)) + coefF P T * ind (subB n T x)) (fun T => by
        show (t.2 * dl t.1 T + coefF P T) * ind (subB n T x) = _
        generalize t.2 = a; generalize dl t.1 T = b; generalize coefF P T = c; generalize ind (subB n T x) = d; lib_int) (p2 n)
    rw [e, sumR_add, sumR_mul, sumR_delta t.1 _ (p2 n) h.1, zeta_sumP n x P h.2]; rfl

/-- **The zeta transform of the coefficients is the value.** -/
theorem zeta_eval (n x : Nat) (P : PolM) (h : AllLtP (p2 n) P) : zetaR n (coefF P) x = evalM n x P :=
  (zetaR_spec n (coefF P) x).trans (zeta_sumP n x P h)

/-- g of the value of P at x = 0 … 2^n − 1, from one table. -/
def valsP (n : Nat) (P : PolM) (g : Int → Bool) : List Bool := mapG g (zetaT n (coefF P))

theorem lenB_valsP (n : Nat) (P : PolM) (g : Int → Bool) : lenB (valsP n P g) = p2 n :=
  (lenB_mapG g _).trans (lenI_zetaT n _)

/-- **Entry x of valsP is g of the value of P at x.** -/
theorem valsP_spec (n : Nat) (P : PolM) (g : Int → Bool) (h : AllLtP (p2 n) P) (x : Nat) (hx : x < p2 n) :
    nthB (valsP n P g) x = g (evalM n x P) := by
  unfold valsP
  rw [nthB_mapG g _ x ((lenI_zetaT n _).symm ▸ hx), zetaT_spec n _ x hx, zeta_eval n x P h]

end LibAccPolyZeta

#print axioms LibAccPolyZeta.coefF
#print axioms LibAccPolyZeta.AllLtP
#print axioms LibAccPolyZeta.zeta_sumP
#print axioms LibAccPolyZeta.zeta_eval
#print axioms LibAccPolyZeta.valsP
#print axioms LibAccPolyZeta.lenB_valsP
#print axioms LibAccPolyZeta.valsP_spec

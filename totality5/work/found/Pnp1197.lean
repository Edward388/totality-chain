/-
  T330 piece 1197. found/Pnp1197 -- the simulator with the pre-check with all size parameters
  chosen (route (a)-2, PNP_MAP note 91 progress 15, step (s5): diag_pass of Pnp1196 with
  Pf = (T' + 1)(w + 2), cf = 6 Pf + 9, S0 = S0of P and cb = cbOf P w K S0 of Pnp1167,
  M = SB2 + (Z + T' + 1) and Sx the sum of the two lower bounds it must meet; the only hypotheses left
  are about the input strings, and the step bound TOT is a function of the program and of the
  budget T' + 1 alone: the input length enters only through the pre-check bound PB).

  PfT, cfT, MT, FuT, SxT, UT, diag_pass2.
    * PfT, cfT, MT, FuT, SxT, UT; diag_pass2.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1196
import found.Pnp1167

namespace Found.Pnp1197

open Found.Pnp760 (unA)
open Found.Pnp774 (IIns binV)
open Found.Pnp805 (nthS)
open Found.Pnp822 (encP)
open Found.Pnp957 (decL)
open Found.Pnp925 (RdAgree)
open Found.Pnp1095 (rgB)
open Found.Pnp1158 (fullP)
open Found.Pnp1159 (univP)
open Found.Pnp1174 (sumF)
open Found.Pnp1181 (sp)
open Found.Pnp1193 (nf SB2 PB)
open Found.Pnp1196 (CondC diag_pass)
open Found.Pnp1167 (S0of cbOf)

section
variable (w K a c : Nat) (P' : List IIns) (T' : Nat)

def PfT : Nat := (T' + 1) * (w + 2)
def cfT : Nat := 6 * PfT w T' + 9
def MT : Nat := SB2 w K a c (nf w K a c P') (T' + 1) + (((nf w K a c P').length + sumF (nf w K a c P') + 2) + (T' + 1))
def cbT : Nat := cbOf (nf w K a c P') w K (S0of (nf w K a c P'))
def FuT : Nat := fullP (nf w K a c P') T' w (cfT w T') (MT w K a c P' T') 0
def SxT : Nat := (T' + 1) * (cbT w K a c P' + 2) + 1 + (T' + 1) +
  (MT w K a c P' T' + FuT w K a c P' T' + rgB (MT w K a c P' T') (FuT w K a c P' T') K)
def UT : Nat := univP (nf w K a c P') T' w (cfT w T') 0 (MT w K a c P' T') K (cbT w K a c P') (SxT w K a c P' T')

end

theorem diag_pass2 (xs : List (List Bool)) (w K a c : Nat) (P' : List IIns) (T' : Nat) (rest : List Bool)
    (hk : nthS xs 0 = some (encP (nf w K a c P') (unA (T' + 1) rest)))
    (s : List Bool) (hs : nthS xs 3 = some s) (hPw : (nf w K a c P').length <= w)
    (xsim : List (List Bool)) (hRd : forall p1 ins p2, nf w K a c P' = p1 ++ ins :: p2 -> RdAgree xs xsim 0 1 2 5 ins)
    (e : Nat)
    (he : sp (T' + 1) ((nf w K a c P').length + sumF (nf w K a c P') + 2) 28 + e = (encP (nf w K a c P') (unA (T' + 1) rest)).length) :
    (CondC xs w s (nf w K a c P') K xsim T' -> Exists fun N => Exists fun y => N <= 1 + SB2 w K a c (nf w K a c P') (T' + 1) +
        PB (encP (nf w K a c P') (unA (T' + 1) rest)).length (sumF (nf w K a c P')) (nf w K a c P').length (T' + 1) 28 e +
        UT w K a c P' T' + (MT w K a c P' T' + UT w K a c P' T' + 3) /\
        Found.Pnp799.IRuns xs Found.Pnp1194.uq2 N 0 Found.Pnp778.emp 2860 y /\ Found.Owf4.outBit (y 16) = false) /\
    ((CondC xs w s (nf w K a c P') K xsim T' -> False) -> Exists fun N => Exists fun y => N <= 1 + SB2 w K a c (nf w K a c P') (T' + 1) +
        PB (encP (nf w K a c P') (unA (T' + 1) rest)).length (sumF (nf w K a c P')) (nf w K a c P').length (T' + 1) 28 e +
        UT w K a c P' T' + (MT w K a c P' T' + UT w K a c P' T' + 3) /\
        Found.Pnp799.IRuns xs Found.Pnp1194.uq2 N 0 Found.Pnp778.emp 2860 y /\ Found.Owf4.outBit (y 16) = true) :=
  diag_pass xs w K a c P' T' rest hk s hs hPw (PfT w T') (cfT w T')
    (fun l hl => Found.Pnp1036.inc_cost _ l (Nat.lt_trans hl (Found.Pnp310.lt_pow2 _))) (Nat.le_refl _)
    xsim hRd (MT w K a c P' T') (S0of (nf w K a c P')) (cbT w K a c P') (SxT w K a c P' T')
    (Found.Pnp1167.hE_of xs _ _ hk) (Nat.le_add_right _ _) (Found.Pnp1167.hcbK_of xs _ _ hk w K _ s _)
    (Nat.le_add_left _ _) (Nat.le_refl _) e he

end Found.Pnp1197

#print axioms Found.Pnp1197.diag_pass2

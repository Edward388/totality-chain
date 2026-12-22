/-
  T330 piece 2525. found/Pnp2525 -- how the two single-language forms (iii) and (iv) of H67 imply each other.
  (iii) speaks of Sig3Lang (Pnp2507.H67iii), (iv) of the fixed NP_RM language LA = Lall phi0 (Pnp2509.H67iv).
  Two reduction statements link them, written out exactly here as hypotheses, never as axioms:
    RedPP: Sig3Lang in InPpoly gives LA in InPpoly (the NP_RM language LA reduces non-uniformly to Sigma_3);
    RedAA: Sig3Lang in InAccD gives LA in InAccD (LA projects to Sig3Lang inside ACC0; compare the projection
           closure of lib_shared acc/AccProjClose).
  With RedPP, (iv) implies (iii) (iv_iii): if Sig3Lang had polynomial circuits then so would LA; by (iv), LA is not
  outside InAccD; the Sigma_3 collapse of Pnp2452 then puts Sig3Lang in InAccD, a contradiction (only a double
  negation is used, so no excluded middle). With RedAA, (iii) gives the conclusion of (iv) in the form that the
  chain uses (iii_s7): LA outside InAccD forces Sig3Lang outside InAccD, so by (iii) outside InPpoly, and the P/poly
  collapse of Pnp2522 gives S7. Both reductions follow the known route of Cook-Levin for Sigma_3; that route is the
  next cell (TODO), not used here.
    * sg, RedPP, RedAA, sg_L, L_sg, iv_iii, iii_s7, iii_iv_o.
  CIC dependence: none.
-/
import found.Pnp2509
import found.Pnp2522
namespace Found.Pnp2525
set_option autoImplicit false
open Found.Pnp2329 (S7 InAccD)
open Found.Pnp679 (InPpoly)
open Found.Pnp2507 (H67iii)
open Found.Pnp2509 (LA H67iv)
open LibAccSig3Bin (Sig3Lang)

/-- Sig3Lang as the Boolean language of Pnp2452 at phi0. -/
def sg : List Bool -> Bool := Found.Pnp2452.sig3 Found.Pnp2456.phi0

/-- LA reduces non-uniformly to Sig3Lang. -/
def RedPP : Prop := InPpoly sg -> InPpoly LA

/-- LA reduces to Sig3Lang inside ACC0. -/
def RedAA : Prop := InAccD sg -> InAccD LA

theorem sg_L (L : List Bool -> Bool) (hL : forall y, L y = true <-> Sig3Lang y) (y : List Bool) : sg y = L y :=
  Found.Pnp2452.bool_eq _ _ ((Found.Pnp2456.bridge y).trans (hL y).symm)

theorem L_sg (L : List Bool -> Bool) (hL : forall y, L y = true <-> Sig3Lang y) (y : List Bool) : L y = sg y :=
  (sg_L L hL y).symm

/-- **With RedPP, form (iv) implies form (iii).** -/
theorem iv_iii (hR : RedPP) (h : H67iv) : H67iii := fun L hL hn hp =>
  h (fun ha => hn (Found.Pnp2456.acc_ext _ _ (sg_L L hL) (Found.Pnp2452.collapse Found.Pnp2456.phi0 ha)))
    (hR (Found.Pnp2522.ppoly_congr _ _ (L_sg L hL) hp))

/-- **With RedAA, form (iii) gives S7 from LA outside InAccD (the conclusion (iv) is used for).** -/
theorem iii_s7 (hA : RedAA) (h : H67iii) (hla : Not (InAccD LA)) : S7 :=
  Found.Pnp2522.collapse_P sg Found.Pnp2456.bridge (h sg Found.Pnp2456.bridge (fun hs => hla (hA hs)))

/-- Under RedAA, (iii) also gives O0 from LA outside InAccD. -/
theorem iii_iv_o (hA : RedAA) (h : H67iii) (hla : Not (InAccD LA)) : Found.Pnp2329.O0 :=
  Found.Pnp2329.o0_of_s7 (iii_s7 hA h hla)

end Found.Pnp2525

#print axioms Found.Pnp2525.sg_L
#print axioms Found.Pnp2525.L_sg
#print axioms Found.Pnp2525.iv_iii
#print axioms Found.Pnp2525.iii_s7
#print axioms Found.Pnp2525.iii_iv_o

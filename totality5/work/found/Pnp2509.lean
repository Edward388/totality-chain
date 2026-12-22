/-
  T330 piece 2509. found/Pnp2509 -- a single-language form of H67 that needs no P/poly collapse.
  The Sigma_3 collapse of Pnp2452 already lands in one fixed NP_RM language: Lall phi0 (np_all, with
  phi0 = Pnp2456.phi0 and BF T phi0 from Pnp2463.bf_phi0). H67iv says that this one language, once outside InAccD, is
  outside InPpoly. Then Sig3Lang not in InAccD gives, through the collapse, Lall phi0 not in InAccD, then by H67iv
  Lall phi0 not in InPpoly, so S7 and O0 (h67iv_o: H67iv -> H67o). H67iv is implied by the class form H67ii of
  Pnp2507 (h67ii_iv); it speaks of one language only, so it is weaker than H67ii, and unlike H67iii it needs no
  collapse for circuits.
    * LA, np_LA, H67iv, h67ii_iv, s7_of_iv, h67iv_o, o0_of_sig3_iv.
  CIC dependence: none.
-/
import found.Pnp2507
namespace Found.Pnp2509
set_option autoImplicit false
open Found.Pnp2329 (S7 O0 InAccD o0_of_s7)
open Found.Pnp679 (InPpoly)
open Found.Pnp2505 (H67o)
open Found.Pnp2507 (H67ii)
open LibAccSig3Bin (Sig3Lang)

/-- The fixed NP_RM language of the Sigma_3 collapse. -/
def LA : List Bool -> Bool := Found.Pnp2452.Lall Found.Pnp2456.phi0

theorem np_LA : Found.Owf4.InNPrm LA := Found.Pnp2452.np_all Found.Pnp2456.phi0 Found.Pnp2463.bf_phi0

/-- Form (iv): for the one language LA, outside InAccD implies outside InPpoly. -/
def H67iv : Prop := Not (InAccD LA) -> Not (InPpoly LA)

theorem h67ii_iv (h : H67ii) : H67iv := fun ha hp => ha (h LA np_LA hp)

theorem s7_of_iv (h : H67iv) (ha : Not (InAccD LA)) : S7 := ⟨LA, np_LA, h ha⟩

/-- **H67iv gives the weakest form H67o.** -/
theorem h67iv_o (h : H67iv) : H67o := fun _ hL hn =>
  o0_of_s7 (s7_of_iv h (fun hA => hn (Found.Pnp2456.acc_ext _ _
    (fun y => Found.Pnp2452.bool_eq _ _ ((Found.Pnp2456.bridge y).trans (hL y).symm))
    (Found.Pnp2452.collapse Found.Pnp2456.phi0 hA))))

/-- **The whole chain with form (iv): Sig3Lang not in InAccD and H67iv give O0.** -/
theorem o0_of_sig3_iv (L : List Bool -> Bool) (hL : forall y, L y = true <-> Sig3Lang y) (hn : Not (InAccD L))
    (h : H67iv) : O0 := h67iv_o h L hL hn

end Found.Pnp2509

#print axioms Found.Pnp2509.np_LA
#print axioms Found.Pnp2509.h67ii_iv
#print axioms Found.Pnp2509.s7_of_iv
#print axioms Found.Pnp2509.h67iv_o
#print axioms Found.Pnp2509.o0_of_sig3_iv

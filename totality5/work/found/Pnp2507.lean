/-
  T330 piece 2507. found/Pnp2507 -- the weaker forms of H67 as Lean statements, and how they imply one another.
  H67 := S5 -> S7 (Pnp2505). Three sufficient forms, each a hypothesis only:
  (i) magnification form: for a problem P, MagThm P := (P has no near-linear circuits -> S7) together with the
      lower bound NoNearLin P. Near-linear means size N (lg N + 1)^c for some c at every input length N, in the
      general circuit model of Pnp679. For P = (alpha, beta)-MCSP[n^k] the implication MagThm P is Oliveira-Santhanam
      2018, Thm 20(ii) (original checked: ECCC TR18-139, Section 3); the concrete MCSP language is a later piece, so P
      is a parameter here. h67i_s7: (i) gives S7 outright, hence H67 (h67i_h67).
  (ii) class form: every NP language with polynomial circuits has polynomial ACC0 codes (H67ii); it gives H67
      (h67ii_h67).
  (iii) language form: Sig3Lang not in InAccD -> Sig3Lang not in InPpoly (H67iii), together with the P/poly
      collapse CollapseP (Sigma_3 not in P/poly -> NP not in P/poly, the P/poly analogue of Pnp2452.collapse; a
      known theorem, not yet in the chain); they give H67o (h67iii_o), the form the whole chain needs.
    * lgF, lg, SizeIn, NoNearLin, MagThm, H67i, H67ii, H67iii, CollapseP, h67_of_s7, h67i_s7, h67i_h67, h67ii_h67,
      h67iii_o.
  CIC dependence: none.
-/
import found.Pnp2505
namespace Found.Pnp2507
set_option autoImplicit false
open Found.Pnp2329 (S5 S7 O0 InAccD o0_of_s7)
open Found.Pnp679 (Circ sizeC evalC rdW InPpoly)
open Found.Pnp2505 (H67 H67o)
open LibAccSig3Bin (Sig3Lang)

/-- floor(log2 m) by halving, with fuel f. -/
def lgF : Nat -> Nat -> Nat
  | 0, _ => 0
  | f + 1, m => cond (Nat.ble m 1) 0 (lgF f (m / 2) + 1)

def lg (m : Nat) : Nat := lgF m m

/-- P has circuits of size at most b N at every input length N. -/
def SizeIn (P : List Bool -> Bool) (b : Nat -> Nat) : Prop :=
  forall N : Nat, Exists fun C : Circ => Exists fun o : Nat =>
    sizeC C <= b N /\ forall x : List Bool, x.length = N -> rdW (evalC (Found.Pnp191.asg x) C) o = P x

/-- P has no circuits of size N (lg N + 1)^c, for every c. -/
def NoNearLin (P : List Bool -> Bool) : Prop := forall c : Nat, Not (SizeIn P (fun N => N * (lg N + 1) ^ c))

/-- The magnification implication for P (Oliveira-Santhanam 2018 Thm 20(ii) shape). -/
def MagThm (P : List Bool -> Bool) : Prop := NoNearLin P -> S7

/-- Form (i). -/
def H67i (P : List Bool -> Bool) : Prop := MagThm P /\ NoNearLin P

/-- Form (ii): NP languages with polynomial circuits have polynomial ACC0 codes. -/
def H67ii : Prop := forall L : List Bool -> Bool, Found.Owf4.InNPrm L -> InPpoly L -> InAccD L

/-- Form (iii): the step for the one language Sig3Lang. -/
def H67iii : Prop :=
  forall L : List Bool -> Bool, (forall y, L y = true <-> Sig3Lang y) -> Not (InAccD L) -> Not (InPpoly L)

/-- The P/poly collapse for Sig3Lang. -/
def CollapseP : Prop :=
  forall L : List Bool -> Bool, (forall y, L y = true <-> Sig3Lang y) -> Not (InPpoly L) -> S7

theorem h67_of_s7 (h : S7) : H67 := fun _ => h

theorem h67i_s7 (P : List Bool -> Bool) (h : H67i P) : S7 := h.1 h.2

theorem h67i_h67 (P : List Bool -> Bool) (h : H67i P) : H67 := h67_of_s7 (h67i_s7 P h)

theorem h67ii_h67 (h : H67ii) : H67 := fun h5 =>
  match h5 with
  | ⟨L, hn, ha⟩ => ⟨L, hn, fun hp => ha (h L hn hp)⟩

theorem h67iii_o (h : H67iii) (hc : CollapseP) : H67o := fun L hL hn => o0_of_s7 (hc L hL (h L hL hn))

end Found.Pnp2507

#print axioms Found.Pnp2507.h67_of_s7
#print axioms Found.Pnp2507.h67i_s7
#print axioms Found.Pnp2507.h67i_h67
#print axioms Found.Pnp2507.h67ii_h67
#print axioms Found.Pnp2507.h67iii_o

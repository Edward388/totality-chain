/-
  T330 piece 2331. found/Pnp2331 -- Kannan's wall is a theorem: a proof that fixed-polynomial circuit lower bounds
  for NP give P != NP is already a proof of P != NP (chain 6-7).

  SmallE e L (Pnp1038): L has circuits whose description encD has length at most pe e n. Such circuits have size at
  most their description length (Pnp2329 size_sumG), so SmallE e L gives InPpoly L (smallE_pp). S7fE is the
  fixed-polynomial lower bound in this measure: for every polynomial e some NP_RM language is not SmallE e; S7 gives
  S7fE (s7_s7fE). kannan_wall: if NP_RM is contained in P_RM then S7fE -- the hard third-level language of
  Pnp1038.sig3_hard falls into P_RM by the collapse Pnp914.sigK_collapse and so into NP_RM (Pnp262.p_sub_np).
  wall_closed: every proof of S7fE -> O0 gives O0, with no hypothesis. So the Murray-Williams algorithmic form, whose
  conclusion is fixed-polynomial, can end the chain only if its last step carries all of O0.
    * smallE_pp, S7fE, s7_s7fE, kannan_wall, wall_closed.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2330
import found.Pnp1038
import found.Pnp262

namespace Found.Pnp2331

set_option autoImplicit false

open Found.Pnp3 (PE pe)
open Found.Pnp679 (InPpoly)
open Found.Owf4 (InPrm InNPrm)
open Found.Pnp1038 (SmallE sig3_hard)
open Found.Pnp2321 (lenD)
open Found.Pnp2329 (size_sumG O0 S7)

theorem smallE_pp (e : PE) (L : List Bool -> Bool) (h : SmallE e L) : InPpoly L :=
  ⟨e, fun n => match h n with
    | ⟨C, o, hl, hv⟩ => ⟨C, o, by
        refine Nat.le_trans (size_sumG C) (Nat.le_trans ?_ hl)
        rw [lenD]
        exact Nat.le_trans (Nat.le_add_right _ o) (Nat.le_add_right _ 2), hv⟩⟩

/-- Fixed-polynomial lower bounds for NP_RM, measured by the description length of the circuits. -/
def S7fE : Prop := forall e : PE, Exists fun L => InNPrm L /\ Not (SmallE e L)

theorem s7_s7fE (h : S7) : S7fE :=
  match h with
  | ⟨L, h1, h2⟩ => fun e => ⟨L, h1, fun h3 => h2 (smallE_pp e L h3)⟩

/-- Kannan's wall: if NP_RM is contained in P_RM, then NP_RM has fixed-polynomial lower bounds. -/
theorem kannan_wall (hall : forall L, InNPrm L -> InPrm L) : S7fE := fun e =>
  match sig3_hard e with
  | ⟨L, hs, hh⟩ => ⟨L, Found.Pnp262.p_sub_np L (Found.Pnp914.sigK_collapse hall 3 L hs), hh⟩

/-- A proof that fixed-polynomial lower bounds give O0 is a proof of O0. -/
theorem wall_closed (h : S7fE -> O0) : O0 :=
  fun hall => h (kannan_wall hall) hall

end Found.Pnp2331
#print axioms Found.Pnp2331.smallE_pp
#print axioms Found.Pnp2331.S7fE
#print axioms Found.Pnp2331.s7_s7fE
#print axioms Found.Pnp2331.kannan_wall
#print axioms Found.Pnp2331.wall_closed

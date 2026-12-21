/-
  T330 piece 2330. found/Pnp2330 -- the fixed-polynomial wall as exact statements (chain 6-7).

  InPpolyk k L: L has general circuits of size at most (n+1)^k at every length n (fixed polynomial). S7f: for every
  k some NP_RM language is outside InPpolyk k. S7 gives S7f (s7_s7f). The two converse steps FixedToPoly7 : S7f -> S7
  and FixedToPoly5 : S5f -> S5 are the wall that the Murray-Williams algorithmic form (whose conclusion is
  fixed-polynomial) does not cross. KannanWall is the statement "if NP_RM is contained in P_RM then S7f" (Kannan's
  fixed-polynomial bound for the second level, transported through the collapse); it is not proved here. wall_hard
  shows that with KannanWall any proof of S7f -> O0 already gives O0 (constructively: O0 is a negation), so a
  fixed-polynomial lower bound can be the last step to O0 only if that step carries the whole difficulty.
    * InPpolyk, S7f, ppk_pp, s7_s7f, FixedToPoly7, FixedToPoly5, KannanWall, wall_hard.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2329

namespace Found.Pnp2330

set_option autoImplicit false

open Found.Pnp679 (Circ sizeC rdW evalC InPpoly)
open Found.Pnp191 (asg)
open Found.Owf4 (InPrm InNPrm)
open Found.Pnp2329 (pk pe_pk O0 S7 S5 S5f)

/-- L has general circuits of size at most (n + 1)^k at every length n. -/
def InPpolyk (k : Nat) (L : List Bool -> Bool) : Prop :=
  forall n : Nat, Exists fun C : Circ => Exists fun o : Nat =>
    sizeC C <= (n + 1) ^ k /\ forall x : List Bool, x.length = n -> rdW (evalC (asg x) C) o = L x

/-- Fixed-polynomial circuit lower bounds for NP_RM. -/
def S7f : Prop := forall k : Nat, Exists fun L => InNPrm L /\ Not (InPpolyk k L)

theorem ppk_pp (k : Nat) (L : List Bool -> Bool) (h : InPpolyk k L) : InPpoly L :=
  ⟨pk k, fun n => match h n with
    | ⟨C, o, hs, hv⟩ => ⟨C, o, by rw [pe_pk]; exact hs, hv⟩⟩

theorem s7_s7f (h : S7) : S7f :=
  match h with
  | ⟨L, h1, h2⟩ => fun k => ⟨L, h1, fun h3 => h2 (ppk_pp k L h3)⟩

/-- The wall for general circuits: fixed-polynomial lower bounds give a polynomial lower bound. -/
def FixedToPoly7 : Prop := S7f -> S7

/-- The wall for ACC0 (code-length measure). -/
def FixedToPoly5 : Prop := S5f -> S5

/-- Kannan's fixed-polynomial bound, transported: if NP_RM is contained in P_RM then S7f. -/
def KannanWall : Prop := Not O0 -> S7f

/-- With KannanWall, a proof of S7f -> O0 already proves O0. -/
theorem wall_hard (hK : KannanWall) (h : S7f -> O0) : O0 :=
  fun hall => h (hK (fun ho => ho hall)) hall

end Found.Pnp2330
#print axioms Found.Pnp2330.InPpolyk
#print axioms Found.Pnp2330.S7f
#print axioms Found.Pnp2330.ppk_pp
#print axioms Found.Pnp2330.s7_s7f
#print axioms Found.Pnp2330.FixedToPoly7
#print axioms Found.Pnp2330.FixedToPoly5
#print axioms Found.Pnp2330.KannanWall
#print axioms Found.Pnp2330.wall_hard

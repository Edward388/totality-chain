/-
  T330 piece 2505. found/Pnp2505 -- chains 6 and 7 closed under one stated hypothesis H67.
  The missing step from chain 5 (NP not in ACC0, S5) to chain 7 (NP not in P/poly, S7) is written as the Lean
  proposition H67 := S5 -> S7. It is a hypothesis of the theorems below, never an axiom. With o0_of_s7 (Pnp2329)
  and s5_of_sig3lang (Pnp2463) the whole chain reads: Sig3Lang not in InAccD and H67 give O0 (o0_of_sig3_h67).
  Weaker forms, each implied by the one before (h67_w, h67w_o): H67w := S5 -> O0 (what chain 8 needs from S5) and
  H67o := (Sig3Lang not in InAccD) -> O0 (what the whole chain needs from chain 5's last input). The fixed-polynomial
  form H67f := S5 -> S7f is too weak: S7f -> O0 is as hard as O0 under KannanWall (Pnp2330.wall_hard), recorded as
  h67f_wall.
    * H67, H67w, H67o, H67f, o0_of_s5_h67, o0_of_sig3_h67, h67_w, h67w_o, h67_f, h67f_wall.
  CIC dependence: none.
-/
import found.Pnp2463
import found.Pnp2330
namespace Found.Pnp2505
set_option autoImplicit false
open Found.Pnp2329 (S5 S7 O0 InAccD o0_of_s7)
open Found.Pnp2330 (S7f s7_s7f KannanWall wall_hard)
open LibAccSig3Bin (Sig3Lang)

/-- The missing step of chains 6 and 7: NP not in ACC0 (by code length) gives NP not in P/poly. -/
def H67 : Prop := S5 -> S7

/-- The weaker form that chain 8 needs from S5. -/
def H67w : Prop := S5 -> O0

/-- The weakest form: what the whole chain needs from chain 5's last input. -/
def H67o : Prop := forall L : List Bool -> Bool, (forall y, L y = true <-> Sig3Lang y) -> Not (InAccD L) -> O0

/-- The fixed-polynomial form. -/
def H67f : Prop := S5 -> S7f

/-- **S5 and H67 give O0.** -/
theorem o0_of_s5_h67 (h5 : S5) (h : H67) : O0 := o0_of_s7 (h h5)

/-- **The whole chain: Sig3Lang not in InAccD and H67 give O0.** -/
theorem o0_of_sig3_h67 (L : List Bool -> Bool) (hL : forall y, L y = true <-> Sig3Lang y) (hn : Not (InAccD L))
    (h : H67) : O0 :=
  o0_of_s5_h67 (Found.Pnp2463.s5_of_sig3lang L hL hn) h

theorem h67_w (h : H67) : H67w := fun h5 => o0_of_s5_h67 h5 h

theorem h67w_o (h : H67w) : H67o := fun L hL hn => h (Found.Pnp2463.s5_of_sig3lang L hL hn)

theorem h67_f (h : H67) : H67f := fun h5 => s7_s7f (h h5)

/-- **Under KannanWall, turning H67f into O0 from S5 proves O0 outright: the fixed form cannot be the last step.** -/
theorem h67f_wall (hK : KannanWall) (h : S7f -> O0) : O0 := wall_hard hK h

end Found.Pnp2505

#print axioms Found.Pnp2505.o0_of_s5_h67
#print axioms Found.Pnp2505.o0_of_sig3_h67
#print axioms Found.Pnp2505.h67_w
#print axioms Found.Pnp2505.h67w_o
#print axioms Found.Pnp2505.h67_f
#print axioms Found.Pnp2505.h67f_wall

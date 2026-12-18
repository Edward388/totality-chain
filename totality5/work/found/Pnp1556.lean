/-
  T330 piece 1556. found/Pnp1556 -- c2_tail in the shape of the item run (route (a)-2, PNP_MAP note
  91 progress 189, check (C2)): the strict item run item_runS (Pnp1532) ends with one conjunction Q
  of facts about its end state, one of which is the window block WReady. c2_tailQ takes the run in
  that shape (run and Q, or reject) and a proof that Q gives WReady, and appends the skeleton entry
  check (c2_tail, Pnp1555) with Q kept on the end state of the item run.

  c2_tailQ.
    * c2_tailQ.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1555

namespace Found.Pnp1556

open Found.Pnp774 (IIns)
open Found.Pnp799 (IRuns)
open Found.Pnp1432 (WReady)
open Found.Pnp1543 (SkAllAt SkEq)

/-- The skeleton entry check after a run whose end facts give the window block. -/
theorem c2_tailQ (xs : List (List Bool)) (q : List IIns) (o0 o D k R Nn K s W : Nat)
    (ps0 ps1 ps2 ps3 : Nat -> List Bool) (jv : List Bool) (he : SkAllAt q o D k (R + 24) Nn K ps0 ps1 ps2 ps3)
    (x0 : Nat -> List Bool) (Q : (Nat -> List Bool) -> Prop) (hQ : forall y, Q y -> WReady R W s jv y)
    (h0 : Exists fun N => Exists fun y => (IRuns xs q N o0 x0 o y /\ Q y) \/ IRuns xs q N o0 x0 Nn y) :
    Exists fun N => Exists fun z =>
      (Exists fun y => Q y /\ IRuns xs q N o0 x0 (o + D * K) z /\
        (forall r, r < K -> SkEq xs k s W (ps0 r) (ps1 r) (ps2 r) (ps3 r) jv) /\
        WReady R W s jv z /\ forall i, i < R + 24 \/ R + 24 + 23 <= i -> z i = y i) \/
      IRuns xs q N o0 x0 Nn z := by
  obtain ⟨N0, y, h⟩ := h0
  refine Found.Pnp1555.c2_tail xs q o0 o D k R Nn K s W ps0 ps1 ps2 ps3 jv he x0 Q ⟨N0, y, ?_⟩
  cases h with
  | inl a => exact Or.inl ⟨a.1, a.2, hQ y a.2⟩
  | inr r => exact Or.inr r

end Found.Pnp1556

#print axioms Found.Pnp1556.c2_tailQ

/-
  T330 piece 1547. found/Pnp1547 -- the skeleton entry check after the window block (route (a)-2,
  PNP_MAP note 91 progress 180, step (c2-c)): K register checks SkAllAt (Pnp1543) on the base R + 24,
  run from a state with the window block WReady R W s jv (Pnp1432), either reject or reach o + D K with
  the entry equations SkEq of every register r < K at the node jv, the window block back, and every
  register outside R + 24 .. R + 46 as before (skall_run with ski_ready and ready_ski, Pnp1546).
  sk_win puts this after any run that ends at o with the window block: one run that either rejects or
  passes the check.

  sk_block, sk_win.
    * sk_block, sk_win.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1546

namespace Found.Pnp1547

open Found.Pnp774 (IIns)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp1432 (WReady)
open Found.Pnp1543 (SkAllAt SkEq)

/-- The entry check from a state with the window block. -/
theorem sk_block (xs : List (List Bool)) (q : List IIns) (o D k R Nn K s W : Nat) (ps0 ps1 ps2 ps3 : Nat -> List Bool)
    (jv : List Bool) (he : SkAllAt q o D k (R + 24) Nn K ps0 ps1 ps2 ps3) (x : Nat -> List Bool)
    (hx : WReady R W s jv x) :
    Exists fun N => Exists fun y =>
      (IRuns xs q N o x (o + D * K) y /\ (forall r, r < K -> SkEq xs k s W (ps0 r) (ps1 r) (ps2 r) (ps3 r) jv) /\
        WReady R W s jv y /\ forall i, i < R + 24 \/ R + 24 + 23 <= i -> y i = x i) \/
      IRuns xs q N o x Nn y := by
  obtain ⟨N, y, h⟩ := Found.Pnp1543.skall_run xs q o D k (R + 24) Nn K s W ps0 ps1 ps2 ps3 jv he x
    (Found.Pnp1546.ski_ready xs k R s W ps0 ps1 ps2 ps3 jv x hx)
  refine ⟨N, y, ?_⟩
  cases h with
  | inl a =>
    have b := Found.Pnp1546.ready_ski xs k R s W K ps0 ps1 ps2 ps3 jv x y hx a.2
    exact Or.inl ⟨a.1, a.2.1, b.1, b.2⟩
  | inr a => exact Or.inr a

/-- The entry check after a run that ends with the window block. -/
theorem sk_win (xs : List (List Bool)) (q : List IIns) (o0 N0 o D k R Nn K s W : Nat) (ps0 ps1 ps2 ps3 : Nat -> List Bool)
    (jv : List Bool) (he : SkAllAt q o D k (R + 24) Nn K ps0 ps1 ps2 ps3) (x0 x : Nat -> List Bool)
    (h0 : IRuns xs q N0 o0 x0 o x) (hx : WReady R W s jv x) :
    Exists fun N => Exists fun y =>
      (IRuns xs q N o0 x0 (o + D * K) y /\ (forall r, r < K -> SkEq xs k s W (ps0 r) (ps1 r) (ps2 r) (ps3 r) jv) /\
        WReady R W s jv y /\ forall i, i < R + 24 \/ R + 24 + 23 <= i -> y i = x i) \/
      IRuns xs q N o0 x0 Nn y := by
  obtain ⟨N, y, h⟩ := sk_block xs q o D k R Nn K s W ps0 ps1 ps2 ps3 jv he x hx
  refine ⟨N0 + N, y, ?_⟩
  cases h with
  | inl a => exact Or.inl ⟨iruns_seq xs q N0 N o0 o _ x0 x y h0 a.1, a.2⟩
  | inr a => exact Or.inr (iruns_seq xs q N0 N o0 o Nn x0 x y h0 a)

end Found.Pnp1547

#print axioms Found.Pnp1547.sk_block
#print axioms Found.Pnp1547.sk_win

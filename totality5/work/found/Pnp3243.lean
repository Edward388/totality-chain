/-
  T330 piece 3243. found/Pnp3243 -- chain 3, step C3-7 s4 (TLA9f-18s-2): value bounds for the all-zero test allZT
  (Pnp3126). A Boolean value has code length at most 8 (cvB_le), so every Boolean sub-term of allZT is bounded once
  8 <= V; the scanned entries x of the list need 6 x + 2 <= V.
    * bB, step_az, vb_allZT.
  CIC dependence: none.
-/
import found.Pnp3242
namespace Found.Pnp3243
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2999 (cvN_le cvB_le)
open Found.Pnp3001 (VB)
open Found.Pnp3004 (rec_inv)
open Found.Pnp3005 (allB)
open Found.Pnp3126 (allZT)

variable {G : List Ty}

theorem bB (V : Nat) (h8 : 8 <= V) (b : Bool) : (cV (vc .bool b)).length <= V := Nat.le_trans (cvB_le b) h8

/-- one step of the all-zero scan is bounded for any accumulator. -/
theorem step_az (M V : Nat) (h8 : 8 <= V) (hM : 6 * M + 2 <= V) (r : Env G) (s : Bool) (x : Nat) (tl : List Nat)
    (hx : x <= M) :
    VB V (G := .bool :: .nat :: .list .nat :: G) (.ite (.natcase (.var (.s .z)) .tt .ff) (.var .z) .ff)
      (.cons (t := .bool) s (.cons (t := .nat) x (.cons (t := .list .nat) tl r))) :=
  ⟨bB V h8 _, ⟨bB V h8 _, Nat.le_trans (cvN_le x M hx) hM, bB V h8 _, fun _ _ => bB V h8 _⟩, bB V h8 _, bB V h8 _⟩

/-- **the all-zero test has bounded values.** -/
theorem vb_allZT (M V : Nat) (h8 : 8 <= V) (hM : 6 * M + 2 <= V) (l : Tm G (.list .nat)) (r : Env G)
    (hl : VB V l r) (hB : allB M (den l r)) : VB V (allZT l) r :=
  ⟨bB V h8 _, hl, bB V h8 _,
    rec_inv _ (fun u => allB M u) (fun x tl hq => step_az M V h8 hM r _ x tl hq.1) (fun _ _ hq => hq.2) (den l r) hB⟩

end Found.Pnp3243

#print axioms Found.Pnp3243.bB
#print axioms Found.Pnp3243.step_az
#print axioms Found.Pnp3243.vb_allZT

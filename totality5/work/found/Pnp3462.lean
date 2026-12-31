/-
  T330 piece 3462. found/Pnp3462 -- chain 3, step 18t-11h-20x(c5d-5a): the wire hypothesis of the slot list.
  A wire inside n variables and k slots has index below n + k (wb_lt). The first part of the compiler term crT is the
  encoded slot list of compRF (den_crT), every wire of which points inside when all variables of f are below n
  (slots_wires, Pnp3380). Hence, if off + (n + #slots) <= M, every wire of every compiled slot shifted by off is at most
  M (hW_crT). This is the hypothesis hW of vb_toSlotsT (Pnp3460).
    * wb_lt, allW_mem, allS_mem, memE, hW_crT.
  CIC dependence: none.
-/
import found.Pnp3460
import found.Pnp3380
namespace Found.Pnp3462
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp3332 (WR SR compRF)
open Found.Pnp3334 (srTy encSR)
open Found.Pnp3338 (crT den_crT)
open Found.Pnp3380 (WB allW allS)
open Found.Pnp815 (AF)
open Found.Pnp821 (encA)
open LibAccPrimeList (ModsOK)
open LibAccToLC (VarsOK)

variable {G : List Ty}

theorem wb_lt (n k : Nat) (w : WR) (h : WB n k w) : w.1.1 < n + k := by
  cases hw : w.2 with
  | true =>
    have h' : w.1.1 < k := by
      unfold WB at h
      rw [hw] at h
      exact h
    exact Nat.lt_of_lt_of_le h' (Nat.le_add_left k n)
  | false =>
    have h' : w.1.1 < n := by
      unfold WB at h
      rw [hw] at h
      exact h
    exact Nat.lt_of_lt_of_le h' (Nat.le_add_right n k)

theorem allW_mem (n k : Nat) (w : WR) : forall ws : List WR, allW n k ws -> List.Mem w ws -> WB n k w
  | _ :: _, h, .head _ => h.1
  | _ :: ws, h, .tail _ hm => allW_mem n k w ws h.2 hm

theorem allS_mem (n k : Nat) (s : SR) : forall ss : List SR, allS n k ss -> List.Mem s ss -> allW n k s.2.2
  | _ :: _, h, .head _ => h.1
  | _ :: ss, h, .tail _ hm => allS_mem n k s ss h.2 hm

theorem memE (x : Ty.D srTy) : forall S : List SR, List.Mem x (LibAccFqRounds.mapL encSR S) ->
    Exists fun s => List.Mem s S /\ x = encSR s
  | [], h => nomatch h
  | s :: S, h => by
    have h' : List.Mem x (encSR s :: LibAccFqRounds.mapL encSR S) := h
    cases h' with
    | head => exact ⟨s, .head _, rfl⟩
    | tail _ hm =>
      match memE x S hm with
      | ⟨s', hs, e⟩ => exact ⟨s', .tail _ hs, e⟩

/-- **every compiled wire shifted by off is at most M.** -/
theorem hW_crT (R : Tm G .nat) (psL : Tm G (.list .nat)) (fac : Nat -> List (Nat × Nat)) (Mt : Nat)
    (bits : Tm G (.list .bool)) (r : Env G) (f : AF) (hb : den bits r = encA f []) (hm : ModsOK (fun m => m <= Mt) f)
    (n : Nat) (hv : VarsOK n f) (off M : Nat)
    (hM : off + (n + (compRF (den R r) (den psL r) fac f).1.length) <= M) :
    forall x, List.Mem x (den (Tm.fst (crT R psL fac Mt bits)) r) -> forall w, List.Mem w x.2.2 -> Nat.add off w.1.1 <= M := by
  intro x hx w hw
  have hx' : List.Mem x (LibAccFqRounds.mapL encSR (compRF (den R r) (den psL r) fac f).1) := by
    have e := den_crT R psL fac Mt bits r f hb hm
    have e1 : den (Tm.fst (crT R psL fac Mt bits)) r = (den (crT R psL fac Mt bits) r).1 := rfl
    rw [e1, e] at hx
    exact hx
  match memE x _ hx' with
  | ⟨s, hs, e⟩ =>
    have hw' : List.Mem w s.2.2 := by
      rw [e] at hw
      exact hw
    have hall := Found.Pnp3380.slots_wires (den R r) (den psL r) fac n f hv
    have hb' := wb_lt n _ w (allW_mem n _ w s.2.2 (allS_mem n _ s _ hall hs) hw')
    exact Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hb') off) hM

end Found.Pnp3462

#print axioms Found.Pnp3462.wb_lt
#print axioms Found.Pnp3462.allW_mem
#print axioms Found.Pnp3462.allS_mem
#print axioms Found.Pnp3462.memE
#print axioms Found.Pnp3462.hW_crT

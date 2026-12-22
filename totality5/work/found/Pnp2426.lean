/-
  T330 piece 2426. found/Pnp2426 -- the language of the diagonal decider is in NTs (k + 4) (cell 3, step (S0')).

  decE reads the pair (x, w) back from enc x w (dec_enc). LG k is the language of the diagonal decider: x is in LG k
  when some witness w of length at most bG k |x| = pw (aG k) (cG k) (k + 4) |x| makes vG k x w true (decided by the
  finite search Pnp977.exB). g_nts: LG k is in NTs (k + 4), with verifier V u = vG k (decE u).1 (decE u).2 and the
  diagonal decider gP k (Pnp2424.g_run within Pnp2425.g_time steps).
    * decE, dec_enc, bG, LG, VG, vg_enc, lg_iff, g_nts.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2425
import found.Pnp977
import lib.Semi

namespace Found.Pnp2426

set_option autoImplicit false

open Found.Pnp4 (enc)
open Found.Pnp2337 (pw)
open Found.Pnp2372 (InNPs NTs)
open Found.Pnp2421 (gP)
open Found.Pnp2424 (vG g_run)
open Found.Pnp2425 (aG cG g_time)

def decE : List Bool -> Prod (List Bool) (List Bool)
  | [] => ([], [])
  | false :: [] => ([], [])
  | false :: b :: l => (b :: (decE l).1, (decE l).2)
  | true :: [] => ([], [])
  | true :: false :: _ => ([], [])
  | true :: true :: w => ([], w)

theorem dec_enc (w : List Bool) : forall x : List Bool, decE (enc x w) = (x, w)
  | [] => rfl
  | b :: x => by
    show (b :: (decE (enc x w)).1, (decE (enc x w)).2) = (b :: x, w)
    rw [dec_enc w x]

def bG (k n : Nat) : Nat := pw (aG k) (cG k) (k + 4) n

def LG (k : Nat) (x : List Bool) : Bool := Found.Pnp977.exB (bG k x.length) (fun w => vG k x w)

def VG (k : Nat) (u : List Bool) : Bool := vG k (decE u).1 (decE u).2

theorem vg_enc (k : Nat) (x w : List Bool) : VG k (enc x w) = vG k x w := by
  show vG k (decE (enc x w)).1 (decE (enc x w)).2 = vG k x w
  rw [dec_enc]

theorem lg_iff (k : Nat) (x : List Bool) :
    LG k x = true <-> Exists fun w : List Bool => w.length <= bG k x.length /\ VG k (enc x w) = true := by
  refine (Found.Pnp977.exB_iff (bG k x.length) (fun w => vG k x w)).trans ⟨fun ⟨w, h1, h2⟩ => ?_, fun ⟨w, h1, h2⟩ => ?_⟩
  · refine ⟨w, h1, ?_⟩
    rw [vg_enc]
    exact h2
  · refine ⟨w, h1, ?_⟩
    rw [vg_enc] at h2
    exact h2

theorem g_nts (k : Nat) : NTs (k + 4) (LG k) := by
  refine ⟨aG k, cG k, VG k, gP k, fun x w _ => ?_, lg_iff k⟩
  obtain ⟨M, q, bM, r, hin, o⟩ := g_run k x w
  refine ⟨M, q, Nat.le_trans bM (g_time k x w), r, hin, ?_⟩
  rw [vg_enc]
  exact o

end Found.Pnp2426

#print axioms Found.Pnp2426.dec_enc
#print axioms Found.Pnp2426.vg_enc
#print axioms Found.Pnp2426.lg_iff
#print axioms Found.Pnp2426.g_nts

/-
  lib/acc/AccPnpBridge.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3): the bridge from window 5's ACC0
  model found/Pnp815 (AF, AFL, evA, cntM, wrapM) to the MOD gate convention modB of lib/acc (statement of window 5,
  REQUESTS 2026-12-19). The residue counter cntM, which wraps at m, is the true count cntT taken mod m (with the
  axiom-free remainder md of lib/ModN in place of %), and the MOD m gate of the model is modB m of the true count.
    cntT x l       number of true formulas in the list l
    md_succ_wrap   1 ≤ m  ⇒  md m (c + 1) = wrapM m (md m c + 1)
    cnt_md         1 ≤ m  ⇒  cntM x m l = md m (cntT x l)
    ev_modG        1 ≤ m  ⇒  evA x (.modG m l) = modB m (cntT x l)
  Lean 4 core only, proofs by hand, no axioms.
-/
import found.Pnp815
import lib.acc.AccFermatInd
import lib.acc.AccRSCount

namespace LibAccPnpBridge
open Found.Pnp815 LibMod LibAccFermatInd

/-- the number of true formulas in a list. -/
def cntT (x : Nat → Bool) : AFL → Nat
  | .nil => 0
  | .cons f l => (match evA x f with | true => 1 | false => 0) + cntT x l

theorem md_m_self {m : Nat} (hm : 0 < m) : md m m = 0 := by
  have h := md_add_mul hm 0 1
  rw [Nat.zero_add, Nat.mul_one] at h
  rw [h]; exact md_of_lt hm hm

theorem md_succ_wrap {m : Nat} (hm : 1 ≤ m) (c : Nat) : md m (c + 1) = wrapM m (md m c + 1) := by
  have hl : md m c + 1 ≤ m := md_lt hm c
  have e0 : md m (c + 1) = md m (md m c + 1) := (md_add_l hm c 1).symm
  rw [e0]
  show md m (md m c + 1) = (match Nat.beq (md m c + 1) m with | true => 0 | false => md m c + 1)
  cases hb : Nat.beq (md m c + 1) m with
  | true =>
    show md m (md m c + 1) = 0
    rw [beq_true hb]; exact md_m_self hm
  | false =>
    show md m (md m c + 1) = md m c + 1
    have hne : md m c + 1 ≠ m := fun e => by rw [e, beq_self] at hb; exact Bool.noConfusion hb
    exact md_of_lt hm (lt_of_le_ne hl hne)

/-- **The residue counter of the model is the true count mod m.** -/
theorem cnt_md (x : Nat → Bool) (m : Nat) (hm : 1 ≤ m) : ∀ l : AFL, cntM x m l = md m (cntT x l)
  | .nil => (md_of_lt hm hm).symm
  | .cons f l => by
    show (match evA x f with | true => wrapM m (cntM x m l + 1) | false => cntM x m l) =
      md m ((match evA x f with | true => 1 | false => 0) + cntT x l)
    rw [cnt_md x m hm l]
    cases evA x f with
    | true =>
      show wrapM m (md m (cntT x l) + 1) = md m (1 + cntT x l)
      rw [Nat.add_comm 1, md_succ_wrap hm]
    | false =>
      show md m (cntT x l) = md m (0 + cntT x l)
      rw [Nat.zero_add]

/-- **The MOD m gate of the model is modB m of the true count.** -/
theorem ev_modG (x : Nat → Bool) (m : Nat) (l : AFL) (hm : 1 ≤ m) : evA x (.modG m l) = modB m (cntT x l) := by
  show (match cntM x m l with | 0 => false | _ + 1 => true) = (match md m (cntT x l) with | 0 => false | _ + 1 => true)
  rw [cnt_md x m hm l]

end LibAccPnpBridge

#print axioms LibAccPnpBridge.md_m_self
#print axioms LibAccPnpBridge.md_succ_wrap
#print axioms LibAccPnpBridge.cnt_md
#print axioms LibAccPnpBridge.ev_modG

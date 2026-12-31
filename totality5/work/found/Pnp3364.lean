/-
  T330 piece 3364. found/Pnp3364 -- H67 route (i), near-linear decider, step (b4a): a guarded scan with bounded bodies.
  The scan of Pnp3358 asks for body runs on every register file with an exact step function and one end address. The
  body of the table scan (Pnp3362) runs only on register files with its invariant, gives its result only as an existing
  file, has only a step bound, and the two bodies (bit 0 at z, bit 1 at w) end at their own addresses ez, ew, each a jump
  back to the pop at o. Here the invariant I l x is indexed by the rest l of the counter register c; if every body for the
  bit b from a file with I (b :: l) reaches, within B steps, a file with I l and counter l, then from o the scan exits at ex
  within (B + 2) |l| + 1 steps in a file with I [] (loopG_run).
    * loopG_run.
  CIC dependence: none.
-/
import found.Pnp3358
import lib.Semi
namespace Found.Pnp3364
set_option autoImplicit false
open Found.Pnp20
open Found.Pnp21

/-- **the guarded scan.** -/
theorem loopG_run (c : Nat) (I : List Bool -> (Nat -> List Bool) -> Prop)
    (prog : List Ins) (o z w ez ew ex B : Nat)
    (hpop : nthI prog o = some (.pop c ex z w))
    (hjz : nthI prog ez = some (.jmp o)) (hjw : nthI prog ew = some (.jmp o))
    (hbody : forall (b : Bool) (l : List Bool) (x : Nat -> List Bool), I (b :: l) x -> x c = b :: l ->
      Exists fun n => Exists fun y => n <= B /\ Runs prog n (cond b w z) (upd x c l) (cond b ew ez) y /\ I l y /\ y c = l) :
    forall (l : List Bool) (x : Nat -> List Bool), I l x -> x c = l ->
      Exists fun n => Exists fun y => n <= (B + 2) * l.length + 1 /\ Runs prog n o x ex y /\ I [] y := by
  intro l
  induction l with
  | nil =>
    intro x hI hx
    refine Exists.intro 1 (Exists.intro x (And.intro (Nat.le_refl 1) (And.intro ?_ hI)))
    show (run prog 0 (exec (Cfg.mk o x) (nthI prog o))).pc = ex /\
      forall i, (run prog 0 (exec (Cfg.mk o x) (nthI prog o))).regs i = x i
    rw [hpop]
    show (popTo (Cfg.mk o x) c ex z w (x c)).pc = ex /\
      forall i, (popTo (Cfg.mk o x) c ex z w (x c)).regs i = x i
    rw [hx]
    exact And.intro rfl (fun _ => rfl)
  | cons b l ih =>
    intro x hI hx
    have ⟨n1, y1, hn1, r1, hI1, hc1⟩ := hbody b l x hI hx
    have ⟨n2, y2, hn2, r2, hI2⟩ := ih y1 hI1 hc1
    have h0 : Runs prog 1 o x (cond b w z) (upd x c l) := by
      show (run prog 0 (exec (Cfg.mk o x) (nthI prog o))).pc = cond b w z /\
        forall i, (run prog 0 (exec (Cfg.mk o x) (nthI prog o))).regs i = upd x c l i
      rw [hpop]
      show (popTo (Cfg.mk o x) c ex z w (x c)).pc = cond b w z /\
        forall i, (popTo (Cfg.mk o x) c ex z w (x c)).regs i = upd x c l i
      rw [hx]
      cases b with
      | false => exact And.intro rfl (fun _ => rfl)
      | true => exact And.intro rfl (fun _ => rfl)
    have hj : nthI prog (cond b ew ez) = some (.jmp o) := by
      cases b with
      | false => exact hjz
      | true => exact hjw
    have h3 : Runs prog 1 (cond b ew ez) y1 o y1 := by
      show (run prog 0 (exec (Cfg.mk (cond b ew ez) y1) (nthI prog (cond b ew ez)))).pc = o /\
        forall i, (run prog 0 (exec (Cfg.mk (cond b ew ez) y1) (nthI prog (cond b ew ez)))).regs i = y1 i
      rw [hj]
      exact And.intro rfl (fun _ => rfl)
    have rr := runs_seq prog _ _ o o ex x _ _
      (runs_seq prog _ _ o (cond b ew ez) o x _ _ (runs_seq prog _ _ o (cond b w z) (cond b ew ez) x _ _ h0 r1) h3) r2
    refine Exists.intro (((1 + n1) + 1) + n2) (Exists.intro y2 (And.intro ?_ (And.intro rr hI2)))
    have e1 : (B + 2) * (l.length + 1) + 1 = (B + 2) + ((B + 2) * l.length + 1) := by
      generalize l.length = L
      lib_nat
    show ((1 + n1) + 1) + n2 <= (B + 2) * (l.length + 1) + 1
    rw [e1]
    refine Nat.add_le_add ?_ hn2
    rw [Nat.add_comm 1 n1, Nat.add_assoc]
    exact Nat.add_le_add_right hn1 2

end Found.Pnp3364

#print axioms Found.Pnp3364.loopG_run

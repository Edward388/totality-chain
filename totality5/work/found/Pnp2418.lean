/-
  T330 piece 2418. found/Pnp2418 -- the end-case scan stays inside its program (cell 3, step (S0')).

  sc_closed: every jump of scP k (Pnp2414) lands inside the program, assembled piece by piece with closed_app from
  the concrete parts (closed at 299 by evaluation), the jumps to P2 k and ENDs k, the shifted power clock
  (Pnp2404.pow_closed) and the relocated universal verifier (reloc_closed, Pnp2404.u_closed). sc_ok: the run of
  sc_run (Pnp2417) can be taken with Inside (Pnp2367.runs_inside), which is what Pnp69.call_run needs to call the
  scan relocated.
    * cl_jmp, cl_push, ins_reloc, reloc_closed, sc_closed, sc_ok.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2417
import lib.Semi

namespace Found.Pnp2418

set_option autoImplicit false

open Found.Pnp20 (Ins Cfg)
open Found.Pnp21 (shift Runs)
open Found.Pnp68 (Inside)
open Found.Pnp2367 (insB closedB)
open Found.Pnp2404 (le_ble closed_app closed_mono closed_shift pow_closed u_closed)
open Found.Pnp4 (enc)
open Found.Pnp59 (inpR)
open Found.Pnp67 (relocP relocI)
open Found.Pnp77 (clrAll)
open Found.Pnp2343 (mvallP)
open Found.Pnp2360 (dupP)
open Found.Pnp2391 (powP)
open Found.Pnp2400 (uP)
open Found.Pnp2410 (incP)
open Found.Pnp2412 (scHead Z0)
open Found.Pnp2414 (ltP P2 ENDs scA scP sc_len)
open Found.Pnp2416 (scanB)
open Found.Pnp2417 (Ef Bv scB sc_run)

theorem cl_jmp (n l : Nat) (h : l <= n) (P : List Ins) (hP : closedB n P = true) :
    closedB n (Ins.jmp l :: P) = true := by
  show (Nat.ble l n && closedB n P) = true
  rw [le_ble l n h, hP]
  rfl

theorem cl_push (n r : Nat) (b : Bool) (P : List Ins) (hP : closedB n P = true) :
    closedB n (Ins.push r b :: P) = true := by
  show (true && closedB n P) = true
  rw [hP]
  rfl

theorem ins_reloc (n m : Nat) : forall i : Ins, insB n (relocI m i) = insB n i
  | .push _ _ => rfl
  | .pop _ _ _ _ => rfl
  | .jmp _ => rfl

theorem reloc_closed (n m : Nat) : forall D : List Ins, closedB n D = true -> closedB n (relocP m D) = true
  | [], _ => rfl
  | i :: D, h => by
    show (insB n (relocI m i) && closedB n (relocP m D)) = true
    have h1 : insB n i = true := Found.Pnp2367.and_l (insB n i) (closedB n D) h
    have h2 : closedB n D = true := Found.Pnp2367.and_r (insB n i) (closedB n D) h
    rw [ins_reloc n m i, reloc_closed n m D h2, h1]
    rfl

set_option maxRecDepth 20000 in
theorem sc_closed (k : Nat) : closedB (scP k).length (scP k) = true := by
  rw [sc_len]
  have hP2 : P2 k <= ENDs k := Nat.le_trans (Nat.le_add_right (P2 k) (uP k).length) (Nat.le_succ _)
  have h299 : 299 <= ENDs k := Nat.le_trans (Nat.le_trans (Nat.le_succ 299) (Nat.le_add_right 300 (26 * (k + 1)))) hP2
  have h125 : 125 <= ENDs k := Nat.le_trans (Found.Pnp2367.ble_le 125 299 rfl) h299
  have hE : ENDs k <= ENDs k := Nat.le_refl _
  have hpow : 299 + 26 * (k + 1) <= ENDs k := Nat.le_trans (Nat.add_le_add_right (Nat.le_succ 299) _) hP2
  have hU : P2 k + (uP k).length <= ENDs k := Nat.le_succ _
  have t13 : closedB (ENDs k) [Ins.jmp 125, Ins.push 16 true, Ins.jmp (ENDs k), Ins.push 16 false, Ins.jmp (ENDs k),
      Ins.push 16 false, Ins.jmp (ENDs k)] = true :=
    cl_jmp _ _ h125 _ (cl_push _ _ _ _ (cl_jmp _ _ hE _ (cl_push _ _ _ _ (cl_jmp _ _ hE _ (cl_push _ _ _ _
      (cl_jmp _ _ hE _ rfl))))))
  have t12 := closed_app (ENDs k) _ t13 (incP.map (shift 283)) (closed_mono 299 _ h299 _ rfl)
  have t11 := closed_app (ENDs k) _ t12 ((clrAll 100 80).map (shift 203)) (closed_mono 299 _ h299 _ rfl)
  have t10 := closed_app (ENDs k) _ t11 [Ins.jmp (P2 k), Ins.pop 116 203 203 293]
    (cl_jmp _ _ hP2 _ (closed_mono 299 _ h299 _ rfl))
  have t9 := closed_app (ENDs k) _ t10 ((dupP 91 113 94 95).map (shift 184)) (closed_mono 299 _ h299 _ rfl)
  have t8 := closed_app (ENDs k) _ t9 ((mvallP 96 113).map (shift 179)) (closed_mono 299 _ h299 _ rfl)
  have t7 := closed_app (ENDs k) _ t8 ((dupP 90 96 94 95).map (shift 162)) (closed_mono 299 _ h299 _ rfl)
  have t6 := closed_app (ENDs k) _ t7 ((ltP 136).map (shift 159)) (closed_mono 299 _ h299 _ rfl)
  have t5 := closed_app (ENDs k) _ t6 ((dupP 90 96 94 95).map (shift 142)) (closed_mono 299 _ h299 _ rfl)
  have t4 := closed_app (ENDs k) _ t5 ((dupP 92 62 94 95).map (shift 125)) (closed_mono 299 _ h299 _ rfl)
  have t3 := closed_app (ENDs k) _ t4 ((mvallP 62 92).map (shift 120)) (closed_mono 299 _ h299 _ rfl)
  have t2 := closed_app (ENDs k) _ t3 ([Ins.jmp 299]) (closed_mono 299 _ h299 _ rfl)
  have t1 := closed_app (ENDs k) _ t2 (scHead 251) (closed_mono 299 _ h299 _ rfl)
  have r4 : closedB (ENDs k) [Ins.jmp 202] = true := closed_mono 299 _ h299 _ rfl
  have r3 := closed_app (ENDs k) _ r4 ((relocP 100 (uP k)).map (shift (P2 k)))
    (closed_mono _ _ hU _ (closed_shift _ (P2 k) _ (reloc_closed _ 100 (uP k) (u_closed k))))
  have r2 := closed_app (ENDs k) _ r3 [Ins.jmp 120] (closed_mono 299 _ h299 _ rfl)
  have r1 := closed_app (ENDs k) _ r2 ((powP (k + 1)).map (shift 299))
    (closed_mono _ _ hpow _ (closed_shift _ 299 _ (pow_closed (k + 1))))
  exact closed_app (ENDs k) _ r1 (scA k) t1

theorem sc_ok (k : Nat) (z w' c : List Bool) (hc : Found.Pnp2394.takeR z = some c) :
    Exists fun N => Exists fun y => N <= scB k z w' c /\ Runs (scP k) N 0 (inpR (enc z w')) (scP k).length y /\
      Inside (scP k) N (Cfg.mk 0 (inpR (enc z w'))) /\ y 16 = [scanB k (Z0 c) 0 (Ef (Bv k (Z0 c)))] := by
  obtain ⟨N, y, bN, rN, y16⟩ := sc_run k z w' c hc
  rw [← sc_len] at rN
  obtain ⟨N', hN', rN', hin⟩ := Found.Pnp2367.runs_inside (scP k) (sc_closed k) N _ y rN
  exact ⟨N', y, Nat.le_trans hN' bN, rN', hin, y16⟩

end Found.Pnp2418

#print axioms Found.Pnp2418.cl_jmp
#print axioms Found.Pnp2418.cl_push
#print axioms Found.Pnp2418.ins_reloc
#print axioms Found.Pnp2418.reloc_closed
#print axioms Found.Pnp2418.sc_closed
#print axioms Found.Pnp2418.sc_ok

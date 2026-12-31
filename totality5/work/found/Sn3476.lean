/-
  T330 generated piece Sn3476 (gen_seedless.py from found/Nc3476, seedless count of Pnp3613/Pnp3614). found/Sn3476 -- H67 route (i), near-linear decider, step (c4g-14c-8f-2e-3): the head block ends
  in the start state of the round loop.
  After head2_run (Pnp3474) register 7 holds the table T, registers 1 and 10 hold n ones and every other register is
  empty. Two calls follow (call_at, Pnp3403, with the work registers 2, 3, 4, 5 and the frame base 11): the first
  replaces register 10 by hK (false :: 1^n), the second replaces register 1 by hV (false :: 1^n), where hK and hV are
  computed by register programs FK, FV (CompRMD) within the clocks mK, mV. When hK gives the N round marks and hV the
  start state v0, the end state satisfies the phase condition QL of the loop at round 0 with the base state x0 taken
  to be the end state itself, and register 10 holds the N marks (head3_run): exactly the start hypotheses hq and hxK of
  loop_decP (Pnp3459). The step count is the head bound plus the two call bounds (cAB).
    * lt11, cAB, head3_run.
  CIC dependence: none.
-/
import found.Pnp3474
import found.Sn3424
import found.Pnp3403
import found.Sl3585
import found.Pnp3614
namespace Found.Sn3476
set_option autoImplicit false
open Found.Sl3585 (eB callAt call_at)
open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins)
open Found.Pnp21 (Frag Runs runs_seq)
open Found.Owf127 (maxR)
open Found.Owf129 (Sub)
open Found.Owf170 (callB)
open Found.Pnp3352 (CompRMD)

open Found.Sn3424 (QL)
open Found.Pnp2290 (lgF)
open Found.Pnp2343 (mvallP)
open Found.Pnp2360 (dupP)
open Found.Pnp3467 (lgP)
open Found.Pnp3474 (h2Out head2_run beq_cases)
open Found.Pnp59 (inpR)

theorem lt11 (a b : Nat) (h : a + 1 + b = 11) : a < 11 := h ▸ Nat.le_add_right (a + 1) b

/-- the step bound of one call on n ones (Pnp3403 call_at). -/
def cAB (v w : List Bool) (m : Nat) (F : List Ins) : Nat :=
  ((3 * v.length + 1) + (3 * v.length + 1) + 1 + m) + callB (false :: v).length m (maxR F + 17) +
    ((3 * w.length + 1) + (3 * w.length + 1)) + 1

/-- **the head block ends in the start state of the round loop.** -/
theorem head3_run (prog : List Ins) (o : Nat) (hf1 : Frag prog o (dupP 13 7 8 9))
    (hf2 : Frag prog (o + 17) (lgP 13 12 2)) (hf3 : Frag prog (o + 17 + 13) (dupP 12 1 8 9))
    (hf4 : Frag prog (o + 17 + 13 + 17) (mvallP 12 10))
    (PK : List Bool -> Prop) (FK : List Ins) (eK : PE) (hK : List Bool -> List Bool) (cK : CompRMD PK FK eK hK) (mK : Nat)
    (PV : List Bool -> Prop) (FV : List Ins) (eV : PE) (hV : List Bool -> List Bool) (cV : CompRMD PV FV eV hV) (mV : Nat)
    (hs1 : Sub prog (o + 17 + 13 + 17 + 5) (callAt (o + 17 + 13 + 17 + 5) 11 10 2 3 4 5 mK FK))
    (hs2 : Sub prog (eB (o + 17 + 13 + 17 + 5) mK 11 FK + 11)
      (callAt (eB (o + 17 + 13 + 17 + 5) mK 11 FK + 11) 11 1 2 3 4 5 mV FV))
    (T : List Bool) (hPK : PK (false :: List.replicate (lgF T.length T.length) true))
    (hPV : PV (false :: List.replicate (lgF T.length T.length) true))
    (hmK : pe eK (false :: List.replicate (lgF T.length T.length) true).length <= mK)
    (hmV : pe eV (false :: List.replicate (lgF T.length T.length) true).length <= mV)
    (h h2 : List Bool -> List Bool) (v0 : List Bool) (N : Nat)
    (eK0 : hK (false :: List.replicate (lgF T.length T.length) true) = List.replicate N false)
    (eV0 : hV (false :: List.replicate (lgF T.length T.length) true) = v0) :
    Exists fun NN => Exists fun y : Nat -> List Bool =>
      NN <= 10 * T.length + 3 + (lgF T.length T.length + 1) * (5 * T.length + 12) +
        (10 * lgF T.length T.length + 3 + (3 * lgF T.length T.length + 1)) +
        cAB (List.replicate (lgF T.length T.length) true) (List.replicate N false) mK FK +
        cAB (List.replicate (lgF T.length T.length) true) v0 mV FV /\
      Runs prog NN o (inpR T) (eB (eB (o + 17 + 13 + 17 + 5) mK 11 FK + 11) mV 11 FV + 11) y /\
      QL 11 1 2 3 4 5 6 7 8 9 10 h h2 T v0 y 0 y /\ y 10 = List.replicate N false := by
  match head2_run prog o hf1 hf2 hf3 hf4 T with
  | ⟨N0, y0, hN0, hR0, a7, a1, a10, ao⟩ =>
    have z2 : y0 2 = [] := ao 2 rfl rfl rfl
    have z3 : y0 3 = [] := ao 3 rfl rfl rfl
    have z4 : y0 4 = [] := ao 4 rfl rfl rfl
    have z5 : y0 5 = [] := ao 5 rfl rfl rfl
    have zs : forall d, y0 (d + 11) = [] := fun d => ao (d + 11) rfl rfl rfl
    match call_at PK FK eK hK cK prog (o + 17 + 13 + 17 + 5) 11 10 2 3 4 5 mK hs1 (Nat.le_refl 11) (lt11 2 8 rfl)
      (lt11 3 7 rfl) (lt11 4 6 rfl) (lt11 5 5 rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (List.replicate (lgF T.length T.length) true) hPK hmK y0 a10 z2 z3 z4 z5 zs with
    | ⟨N1, y1, hN1, hR1, b10, b2, b3, b4, b5, bs, bo⟩ =>
      have c1 : y1 1 = List.replicate (lgF T.length T.length) true := (bo 1 (lt11 1 9 rfl) rfl rfl rfl rfl rfl).trans a1
      match call_at PV FV eV hV cV prog (eB (o + 17 + 13 + 17 + 5) mK 11 FK + 11) 11 1 2 3 4 5 mV hs2 (lt11 1 9 rfl)
        (lt11 2 8 rfl) (lt11 3 7 rfl) (lt11 4 6 rfl) (lt11 5 5 rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (List.replicate (lgF T.length T.length) true) hPV hmV y1 c1 b2 b3 b4 b5 bs with
      | ⟨N2, y, hN2, hR2, d1, d2, d3, d4, d5, ds, dO⟩ =>
        have k10 : y 10 = List.replicate N false := by
          rw [dO 10 (Nat.le_refl 11) rfl rfl rfl rfl rfl, b10, eK0]
        have k7 : y 7 = T := by
          rw [dO 7 (lt11 7 3 rfl) rfl rfl rfl rfl rfl, bo 7 (lt11 7 3 rfl) rfl rfl rfl rfl rfl]; exact a7
        have kk : forall i, i < 11 -> Nat.beq i 1 = false -> Nat.beq i 7 = false -> Nat.beq i 10 = false -> y i = [] :=
          fun i hi h1 h7 h10 => by
            refine beq_cases i 2 (fun j => y j = []) d2 (fun g2 => ?_)
            refine beq_cases i 3 (fun j => y j = []) d3 (fun g3 => ?_)
            refine beq_cases i 4 (fun j => y j = []) d4 (fun g4 => ?_)
            refine beq_cases i 5 (fun j => y j = []) d5 (fun g5 => ?_)
            rw [dO i hi h1 g2 g3 g4 g5, bo i hi h10 g2 g3 g4 g5]
            exact ao i h7 h1 h10
        refine ⟨N0 + N1 + N2, y, ?_, runs_seq prog _ _ _ _ _ _ _ _ (runs_seq prog _ _ _ _ _ _ _ _ hR0 hR1) hR2, ?_, k10⟩
        · rw [eK0] at hN1
          rw [eV0] at hN2
          exact Nat.add_le_add (Nat.add_le_add hN0 hN1) hN2
        · refine ⟨d1.trans eV0, k7, kk 6 (lt11 6 4 rfl) rfl rfl rfl, kk 8 (lt11 8 2 rfl) rfl rfl rfl,
            kk 9 (lt11 9 1 rfl) rfl rfl rfl, d2, d3, d4, d5, ds, fun _ _ _ => rfl⟩

end Found.Sn3476

#print axioms Found.Sn3476.lt11
#print axioms Found.Sn3476.head3_run

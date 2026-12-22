/-
  T330 piece 2391. found/Pnp2391 -- the unary power clock (cell 3, step (S0')).

  powStep (26 instructions) = MVALL 62 -> 60, mulP (Pnp2390), then clear 60: it turns T = 62 = 1^r into 1^(r n) when
  61 = 1^n. powP k is k copies of powStep. pow_run: started with 60, 63, 64 empty, 61 = 1^n and 62 = 1^r, powP k
  reaches o + 26k with 62 = 1^(r n^k) and the other registers as before, within powB k r n steps
  (powB counts r(7n + 12) + 4 for each round).
    * powStep, pstep_run, powP, powB, pow_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2390
import lib.Semi

namespace Found.Pnp2391

set_option autoImplicit false

open Found.Pnp20 (Ins upd revApp upd_same upd_other)
open Found.Pnp21 (shift Frag Runs)
open Found.Pnp23 (tr revApp_tr tr_len)
open Found.Pnp77 (clr)
open Found.Pnp2342 (frag_mid)
open Found.Pnp2343 (mvallP)
open Found.Pnp2346 (memN memN_false)
open Found.Pnp2347 (frag_pre)
open Found.Pnp2360 (app_nil2)
open Found.Pnp2377 (mv_step)
open Found.Pnp2389 (zadd)
open Found.Pnp2390 (mulP mul_run)

def powStep : List Ins := mvallP 62 60 ++ (mulP.map (shift 5) ++ (clr 60).map (shift 25))

theorem pstep_run (prog : List Ins) (o : Nat) (hf : Frag prog o powStep) (n r N o0 : Nat) (x0 y : Nat -> List Bool)
    (h : Runs prog N o0 x0 o y) (y60 : y 60 = []) (y61 : y 61 = tr n) (y62 : y 62 = tr r) (y63 : y 63 = [])
    (y64 : y 64 = []) :
    Exists fun M => Exists fun z => M <= N + (r * (7 * n + 12) + 4) /\ Runs prog M o0 x0 (o + 26) z /\
      z 60 = [] /\ z 61 = tr n /\ z 62 = tr (r * n) /\ z 63 = [] /\ z 64 = [] /\
      (forall j, memN j [60, 61, 62, 63, 64] = false -> z j = y j) := by
  have fm : Frag prog o (mvallP 62 60) := frag_pre prog o (mvallP 62 60) _ hf
  have fu : Frag prog (o + 5) mulP := frag_mid prog o (mvallP 62 60) mulP _ hf
  have fc : Frag prog (o + 25) (clr 60) := frag_mid prog o (mvallP 62 60 ++ mulP.map (shift 5)) (clr 60) [] hf
  obtain ⟨y1, r1, a62, a60, f1⟩ := mv_step prog N o0 x0 o y h 62 60 fm rfl
  rw [y62, tr_len] at r1
  rw [y62, y60, revApp_tr, app_nil2] at a60
  obtain ⟨M, y2, b2, r2, c60, c61, c62, c63, c64, f2⟩ := mul_run prog (o + 5) fu r n 0 _ o0 x0 y1 r1 a60
    (by rw [f1 61 rfl rfl, y61]) a62 (by rw [f1 63 rfl rfl, y63]) (by rw [f1 64 rfl rfl, y64])
  have r3 := Found.Pnp2349.clr_after prog M o0 x0 _ y2 r2 60 fc
  rw [c60, tr_len] at r3
  refine Exists.intro _ (Exists.intro _ (And.intro ?_ (And.intro r3 (And.intro (upd_same _ _ _) (And.intro ?_
    (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))))))
  · have e : N + (r * (7 * n + 12) + 4) = N + (3 * r + 1) + r * (7 * n + 5) + 3 * r + 2 + (r + 1) := by lib_nat
    rw [e]
    exact Nat.add_le_add_right b2 _
  · rw [upd_other _ 60 61 _ rfl, c61]
  · rw [upd_other _ 60 62 _ rfl, c62, zadd]
  · rw [upd_other _ 60 63 _ rfl, c63]
  · rw [upd_other _ 60 64 _ rfl, c64]
  · intro j hj
    have q0 := memN_false j 60 _ hj
    have q2 := memN_false j 62 _ (memN_false j 61 _ q0.2).2
    rw [upd_other _ 60 j _ q0.1, f2 j hj, f1 j q2.1 q0.1]

def powP : Nat -> List Ins
  | 0 => []
  | k + 1 => powStep ++ ((powP k).map (shift 26) ++ [])

def powB : Nat -> Nat -> Nat -> Nat
  | 0, _, _ => 0
  | k + 1, r, n => r * (7 * n + 12) + 4 + powB k (r * n) n

theorem pow_run (n o0 : Nat) (x0 : Nat -> List Bool) (prog : List Ins) :
    forall (k o : Nat), Frag prog o (powP k) -> forall (r N : Nat) (y : Nat -> List Bool), Runs prog N o0 x0 o y ->
    y 60 = [] -> y 61 = tr n -> y 62 = tr r -> y 63 = [] -> y 64 = [] ->
    Exists fun M => Exists fun z => M <= N + powB k r n /\ Runs prog M o0 x0 (o + 26 * k) z /\
      z 60 = [] /\ z 61 = tr n /\ z 62 = tr (r * n ^ k) /\ z 63 = [] /\ z 64 = [] /\
      (forall j, memN j [60, 61, 62, 63, 64] = false -> z j = y j)
  | 0, o, _, r, N, y, h, y60, y61, y62, y63, y64 => by
    refine Exists.intro N (Exists.intro y (And.intro (Nat.le_refl _) (And.intro h (And.intro y60 (And.intro y61
      (And.intro ?_ (And.intro y63 (And.intro y64 (fun _ _ => rfl)))))))))
    rw [y62]
    show tr r = tr (r * 1)
    rw [Nat.mul_one]
  | k + 1, o, hf, r, N, y, h, y60, y61, y62, y63, y64 => by
    have fs : Frag prog o powStep := frag_pre prog o powStep _ hf
    have fk : Frag prog (o + 26) (powP k) := frag_mid prog o powStep (powP k) [] hf
    obtain ⟨M, y1, b1, r1, a60, a61, a62, a63, a64, f1⟩ := pstep_run prog o fs n r N o0 x0 y h y60 y61 y62 y63 y64
    obtain ⟨M2, z, b2, r2, c60, c61, c62, c63, c64, f2⟩ :=
      pow_run n o0 x0 prog k (o + 26) fk (r * n) M y1 r1 a60 a61 a62 a63 a64
    have eo : o + 26 + 26 * k = o + 26 * (k + 1) := by lib_nat
    rw [eo] at r2
    refine Exists.intro M2 (Exists.intro z (And.intro ?_ (And.intro r2 (And.intro c60 (And.intro c61
      (And.intro ?_ (And.intro c63 (And.intro c64 ?_))))))))
    · have e : N + powB (k + 1) r n = N + (r * (7 * n + 12) + 4) + powB k (r * n) n := by
        show N + (r * (7 * n + 12) + 4 + powB k (r * n) n) = _
        lib_nat
      rw [e]
      exact Nat.le_trans b2 (Nat.add_le_add_right b1 _)
    · rw [c62]
      have e : r * n * n ^ k = r * n ^ (k + 1) := by
        show r * n * n ^ k = r * (n ^ k * n)
        lib_nat
      rw [e]
    · intro j hj
      rw [f2 j hj, f1 j hj]

end Found.Pnp2391

#print axioms Found.Pnp2391.pstep_run
#print axioms Found.Pnp2391.pow_run

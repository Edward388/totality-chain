/-
  T330 piece 2390. found/Pnp2390 -- unary multiplication as a register program (cell 3, step (S0')).

  mulP (20 instructions) works on registers 60 (A), 61 (B), 62 (T), 63, 64 (scratch): for every 1 popped from A it
  saves the 1 in 64, adds a copy of B to T (COPY 61 -> 62, 63 and MVALL 63 -> 61), and at the end moves 64 back to A.
  mul_loop: started with A = 1^i, B = 1^b, T = 1^t, 63 empty and 64 = 1^s, it reaches o + 20 with A = 1^(s + i),
  B = 1^b, T = 1^(t + i b), 63, 64 empty and every other register unchanged, within i (7b + 5) + 3(s + i) + 2 steps.
  mul_run is the case s = 0.
    * tr_add, rtr, copy_step, pop_step, mulP, mul_loop, mul_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2389
import lib.Semi

namespace Found.Pnp2390

set_option autoImplicit false

open Found.Pnp20 (Ins upd revApp upd_same upd_other nthI)
open Found.Pnp21 (shift Frag Runs runs_seq)
open Found.Pnp23 (tr revApp_tr)
open Found.Pnp78 (copyP)
open Found.Pnp2342 (frag_mid)
open Found.Pnp2343 (mvallP)
open Found.Pnp2346 (memN memN_false)
open Found.Pnp2360 (app_nil2)
open Found.Pnp2377 (mv_step push_step)
open Found.Pnp2389 (zadd)

theorem tr_add : forall n m : Nat, tr n ++ tr m = tr (n + m)
  | 0, m => by
    show tr m = tr (0 + m)
    rw [zadd]
  | n + 1, m => by
    show true :: (tr n ++ tr m) = tr (n + 1 + m)
    rw [tr_add n m]
    have e : n + 1 + m = n + m + 1 := by lib_nat
    rw [e]
    rfl

theorem rtr (a b : Nat) : revApp (tr a) (tr b) = tr (a + b) := by
  rw [revApp_tr, tr_add]

theorem copy_step (prog : List Ins) (N o0 : Nat) (x0 : Nat -> List Bool) (pc : Nat) (y : Nat -> List Bool)
    (h : Runs prog N o0 x0 pc y) (A Q T : Nat) (hf : Frag prog pc (copyP A Q T)) (hAQ : Nat.beq A Q = false)
    (hAT : Nat.beq A T = false) (hQT : Nat.beq Q T = false) :
    Exists fun y' => Runs prog (N + (4 * (y A).length + 1)) o0 x0 (pc + 7) y' /\ y' A = [] /\
      y' Q = revApp (y A) (y Q) /\ y' T = revApp (y A) (y T) /\
      (forall i, Nat.beq i A = false -> Nat.beq i Q = false -> Nat.beq i T = false -> y' i = y i) := by
  refine Exists.intro _ (And.intro (Found.Pnp2349.copy_after prog N o0 x0 pc y h A Q T hf hAQ hAT hQT)
    (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
  · rw [upd_other _ T A _ hAT, upd_other _ Q A _ hAQ, upd_same]
  · rw [upd_other _ T Q _ hQT, upd_same]
  · rw [upd_same]
  · intro i a q t
    rw [upd_other _ T i _ t, upd_other _ Q i _ q, upd_other _ A i _ a]

def mulP : List Ins :=
  [.pop 60 15 1 1, .push 64 true] ++ ((copyP 61 62 63).map (shift 2) ++ ((mvallP 63 61).map (shift 9) ++
  ([Ins.jmp 0] ++ (mvallP 64 60).map (shift 15))))

theorem mul_loop (prog : List Ins) (o : Nat) (hf : Frag prog o mulP) (b o0 : Nat) (x0 x : Nat -> List Bool) :
    forall (i s t N : Nat) (y : Nat -> List Bool), Runs prog N o0 x0 o y -> y 60 = tr i -> y 61 = tr b ->
    y 62 = tr t -> y 63 = [] -> y 64 = tr s -> (forall j, memN j [60, 61, 62, 63, 64] = false -> y j = x j) ->
    Exists fun M => Exists fun z => M <= N + i * (7 * b + 5) + 3 * (s + i) + 2 /\ Runs prog M o0 x0 (o + 20) z /\
      z 60 = tr (s + i) /\ z 61 = tr b /\ z 62 = tr (t + i * b) /\ z 63 = [] /\ z 64 = [] /\
      (forall j, memN j [60, 61, 62, 63, 64] = false -> z j = x j)
  | 0, s, t, N, y, h, y60, y61, y62, y63, y64, fr => by
    have f15 : Frag prog (o + 15) (mvallP 64 60) :=
      frag_mid prog o ([Ins.pop 60 15 1 1, Ins.push 64 true] ++ ((copyP 61 62 63).map (shift 2) ++
        ((mvallP 63 61).map (shift 9) ++ [Ins.jmp 0]))) (mvallP 64 60) [] hf
    have r1 := runs_seq _ _ _ _ _ _ _ _ _ h
      (Found.Pnp70.run1_pop_nil prog o 60 (o + 15) (o + 1) (o + 1) (hf 0 _ rfl) y y60)
    obtain ⟨z, rz, z64, z60, fz⟩ := mv_step prog (N + 1) o0 x0 (o + 15) y r1 64 60 f15 rfl
    rw [y64, Found.Pnp23.tr_len] at rz
    refine Exists.intro _ (Exists.intro z (And.intro ?_ (And.intro rz (And.intro ?_ (And.intro ?_
      (And.intro ?_ (And.intro ?_ (And.intro z64 ?_))))))))
    · have e : N + 0 * (7 * b + 5) + 3 * (s + 0) + 2 = N + 1 + (3 * s + 1) := by lib_nat
      rw [e]
      exact Nat.le_refl _
    · rw [z60, y64, y60, revApp_tr]
      exact app_nil2 (tr s)
    · rw [fz 61 rfl rfl, y61]
    · rw [fz 62 rfl rfl, y62]
      have e : t + 0 * b = t := by lib_nat
      rw [e]
    · rw [fz 63 rfl rfl, y63]
    · intro j hj
      have q0 := memN_false j 60 _ hj
      have q4 := memN_false j 64 _ (memN_false j 63 _ (memN_false j 62 _ (memN_false j 61 _ q0.2).2).2).2
      rw [fz j q4.1 q0.1, fr j hj]
  | i + 1, s, t, N, y, h, y60, y61, y62, y63, y64, fr => by
    have f2 : Frag prog (o + 2) (copyP 61 62 63) :=
      frag_mid prog o [Ins.pop 60 15 1 1, Ins.push 64 true] (copyP 61 62 63) _ hf
    have f9 : Frag prog (o + 9) (mvallP 63 61) :=
      frag_mid prog o ([Ins.pop 60 15 1 1, Ins.push 64 true] ++ (copyP 61 62 63).map (shift 2)) (mvallP 63 61) _ hf
    have r1 := Found.Pnp2345.pop_after prog N o0 x0 o y h 60 (o + 15) (o + 1) (o + 1) (hf 0 _ rfl) true (tr i) y60
    obtain ⟨y2, r2, a64, f2'⟩ := push_step prog (N + 1) o0 x0 (o + 1) _ r1 64 true (hf 1 _ rfl)
    obtain ⟨y3, r3, b61, b62, b63, f3⟩ := copy_step prog _ o0 x0 (o + 2) y2 r2 61 62 63 f2 rfl rfl rfl
    obtain ⟨y4, r4, c63, c61, f4⟩ := mv_step prog _ o0 x0 (o + 9) y3 r3 63 61 f9 rfl
    have r5 := Found.Pnp2345.jmp_after prog _ o0 x0 _ y4 r4 (o + 0) (hf 14 _ rfl)
    have e61 : y2 61 = tr b := by rw [f2' 61 rfl, upd_other _ 60 61 _ rfl, y61]
    have e62 : y2 62 = tr t := by rw [f2' 62 rfl, upd_other _ 60 62 _ rfl, y62]
    have e63 : y2 63 = [] := by rw [f2' 63 rfl, upd_other _ 60 63 _ rfl, y63]
    have g60 : y4 60 = tr i := by rw [f4 60 rfl rfl, f3 60 rfl rfl rfl, f2' 60 rfl, upd_same]
    have g61 : y4 61 = tr b := by
      rw [c61, b63, b61, e61, e63, revApp_tr, app_nil2, revApp_tr, app_nil2]
    have g62 : y4 62 = tr (b + t) := by rw [f4 62 rfl rfl, b62, e61, e62, rtr]
    have g63 : y4 63 = [] := c63
    have g64 : y4 64 = tr (s + 1) := by
      rw [f4 64 rfl rfl, f3 64 rfl rfl rfl, a64, upd_other _ 60 64 _ rfl, y64]
      rfl
    have g : forall j, memN j [60, 61, 62, 63, 64] = false -> y4 j = x j := by
      intro j hj
      have q0 := memN_false j 60 _ hj
      have q1 := memN_false j 61 _ q0.2
      have q2 := memN_false j 62 _ q1.2
      have q3 := memN_false j 63 _ q2.2
      have q4 := memN_false j 64 _ q3.2
      rw [f4 j q3.1 q1.1, f3 j q1.1 q2.1 q3.1, f2' j q4.1, upd_other _ 60 j _ q0.1, fr j hj]
    obtain ⟨M, z, bz, rz, z60, z61, z62, z63, z64, fz⟩ :=
      mul_loop prog o hf b o0 x0 x i (s + 1) (b + t) _ y4 r5 g60 g61 g62 g63 g64 g
    refine Exists.intro M (Exists.intro z (And.intro ?_ (And.intro rz (And.intro ?_ (And.intro z61
      (And.intro ?_ (And.intro z63 (And.intro z64 fz))))))))
    · rw [b63] at bz
      rw [e61, e63, revApp_tr, app_nil2, Found.Pnp23.tr_len] at bz
      have e : N + 1 + 1 + (4 * b + 1) + (3 * b + 1) + 1 + i * (7 * b + 5) +
          3 * (s + 1 + i) + 2 = N + (i + 1) * (7 * b + 5) + 3 * (s + (i + 1)) + 2 := by
        lib_nat
      rw [← e]
      exact bz
    · rw [z60]
      have e : s + 1 + i = s + (i + 1) := by lib_nat
      rw [e]
    · rw [z62]
      have e : b + t + i * b = t + (i + 1) * b := by lib_nat
      rw [e]

theorem mul_run (prog : List Ins) (o : Nat) (hf : Frag prog o mulP) (a b t N o0 : Nat) (x0 x : Nat -> List Bool)
    (h : Runs prog N o0 x0 o x) (x60 : x 60 = tr a) (x61 : x 61 = tr b) (x62 : x 62 = tr t) (x63 : x 63 = [])
    (x64 : x 64 = []) :
    Exists fun M => Exists fun z => M <= N + a * (7 * b + 5) + 3 * a + 2 /\ Runs prog M o0 x0 (o + 20) z /\
      z 60 = tr a /\ z 61 = tr b /\ z 62 = tr (t + a * b) /\ z 63 = [] /\ z 64 = [] /\
      (forall j, memN j [60, 61, 62, 63, 64] = false -> z j = x j) := by
  obtain ⟨M, z, bz, rz, z60, z61, z62, z63, z64, fz⟩ :=
    mul_loop prog o hf b o0 x0 x a 0 t N x h x60 x61 x62 x63 x64 (fun _ _ => rfl)
  rw [zadd] at z60 bz
  exact Exists.intro M (Exists.intro z (And.intro bz (And.intro rz (And.intro z60 (And.intro z61 (And.intro z62
    (And.intro z63 (And.intro z64 fz))))))))

end Found.Pnp2390

#print axioms Found.Pnp2390.tr_add
#print axioms Found.Pnp2390.rtr
#print axioms Found.Pnp2390.copy_step
#print axioms Found.Pnp2390.mul_loop
#print axioms Found.Pnp2390.mul_run

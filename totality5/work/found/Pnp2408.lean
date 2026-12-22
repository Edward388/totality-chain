/-
  T330 piece 2408. found/Pnp2408 -- the halving test of the end case (cell 3, step (S0')).

  half v = floor(v / 2), halfIt R v = v halved R times. hlP (15 instructions): a loop that pops the counter 82 and,
  for each bit, halves the unary value 81 (pairs of bits of 81 become one bit of 83, then 83 moves back to 81); when
  the counter is empty it pushes Nat.ble 1 (halfIt R v) onto 16. pass_run, hl_loop: started with 82 = 1^R,
  81 = 1^v, 83 empty, the run ends at o + 15 with 16 = Nat.ble 1 (halfIt R v) :: (old 16), within 7v + 5R + 3 steps,
  the registers other than 16, 81, 82, 83 unchanged. dcP (5 instructions) and dc_run: 61 := 1^(2|l| + 1 + b) from
  46 = l and 61 = 1^b, within 4|l| + 2 steps. two_half, pow_half: 2 half v <= v, and 2^R <= v exactly when
  1 <= halfIt R v (the end condition 2^R <= |z| of the lazy diagonal).
    * half, halfIt, two_half, half_mono, pow_half, hlP, pass_run, hl_loop, dcP, dc_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2407
import lib.Semi

namespace Found.Pnp2408

set_option autoImplicit false

open Found.Pnp20 (Ins upd revApp upd_same upd_other)
open Found.Pnp21 (shift Frag Runs runs_seq)
open Found.Pnp23 (tr tr_len revApp_tr)
open Found.Pnp2342 (frag_mid)
open Found.Pnp2343 (mvallP)
open Found.Pnp2346 (memN memN_false)
open Found.Pnp2347 (frag_pre)
open Found.Pnp2377 (mv_step)
open Found.Pnp2386 (nb)

def half : Nat -> Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => half n + 1

def halfIt : Nat -> Nat -> Nat
  | 0, v => v
  | R + 1, v => halfIt R (half v)

theorem two_half : forall n : Nat, 2 * half n <= n
  | 0 => Nat.le_refl 0
  | 1 => Nat.zero_le 1
  | n + 2 => by
    show 2 * (half n + 1) <= n + 2
    have e : 2 * (half n + 1) = 2 * half n + 2 := by lib_nat
    rw [e]
    exact Nat.add_le_add_right (two_half n) 2

theorem half_two : forall n : Nat, half (2 * n) = n
  | 0 => rfl
  | n + 1 => by
    have e : 2 * (n + 1) = 2 * n + 2 := by lib_nat
    rw [e]
    show half (2 * n) + 1 = n + 1
    rw [half_two n]

theorem half_mono : forall (a b : Nat), a <= b -> half a <= half b
  | 0, _, _ => Nat.zero_le _
  | 1, _, _ => Nat.zero_le _
  | _ + 2, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ + 2, 1, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero _)
  | a + 2, b + 2, h => Nat.succ_le_succ (half_mono a b (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)))

theorem half_ge (m : Nat) : forall n : Nat, 2 * m <= n -> m <= half n
  | n, h => by
    have a := half_mono (2 * m) n h
    rw [half_two m] at a
    exact a

theorem pow_half : forall (R v : Nat), (2 ^ R <= v -> 1 <= halfIt R v) /\ (1 <= halfIt R v -> 2 ^ R <= v)
  | 0, _ => And.intro id id
  | R + 1, v => by
    have ih := pow_half R (half v)
    have e : 2 ^ (R + 1) = 2 * 2 ^ R := by
      show 2 ^ R * 2 = 2 * 2 ^ R
      exact Nat.mul_comm _ _
    refine And.intro (fun h => ih.1 (half_ge (2 ^ R) v (by rw [← e]; exact h))) (fun h => ?_)
    have a := ih.2 h
    rw [e]
    exact Nat.le_trans (Nat.mul_le_mul_left 2 a) (two_half v)

def hlP : List Ins :=
  [Ins.pop 82 11 1 1, Ins.pop 81 5 2 2, Ins.pop 81 5 3 3, Ins.push 83 true, Ins.jmp 1] ++
  ((mvallP 83 81).map (shift 5) ++ [Ins.jmp 0, Ins.pop 81 14 12 12, Ins.push 16 true, Ins.jmp 15,
    Ins.push 16 false])

theorem pass_run (prog : List Ins) (o : Nat) (hf : Frag prog o hlP) (o0 : Nat) (x0 : Nat -> List Bool) :
    forall (v u N : Nat) (y : Nat -> List Bool), Runs prog N o0 x0 (o + 1) y -> y 81 = tr v -> y 83 = tr u ->
    Exists fun M => Exists fun z => M <= N + 2 * v + 2 /\ Runs prog M o0 x0 (o + 5) z /\ z 81 = [] /\
      z 83 = tr (u + half v) /\ (forall j, Nat.beq j 81 = false -> Nat.beq j 83 = false -> z j = y j)
  | 0, u, N, y, h, y81, y83 => by
    have r := runs_seq _ _ _ _ _ _ _ _ _ h
      (Found.Pnp70.run1_pop_nil prog (o + 1) 81 (o + 5) (o + 2) (o + 2) (hf 1 _ rfl) y y81)
    refine Exists.intro _ (Exists.intro _ (And.intro ?_ (And.intro r (And.intro y81 (And.intro y83
      (fun _ _ _ => rfl))))))
    have e : N + 2 * 0 + 2 = N + 1 + 1 := by lib_nat
    rw [e]
    exact Nat.le_succ _
  | 1, u, N, y, h, y81, y83 => by
    have r1 := Found.Pnp2345.pop_after prog N o0 x0 (o + 1) y h 81 (o + 5) (o + 2) (o + 2) (hf 1 _ rfl) true [] y81
    have r2 := runs_seq _ _ _ _ _ _ _ _ _ r1
      (Found.Pnp70.run1_pop_nil prog (o + 2) 81 (o + 5) (o + 3) (o + 3) (hf 2 _ rfl) _ (upd_same _ _ _))
    refine Exists.intro _ (Exists.intro _ (And.intro ?_ (And.intro r2 (And.intro (upd_same _ _ _)
      (And.intro (by rw [upd_other _ 81 83 _ rfl, y83]; rfl) (fun j a _ => by rw [upd_other _ 81 j _ a]))))))
    have e : N + 2 * 1 + 2 = N + 1 + 1 + 2 := by lib_nat
    rw [e]
    exact Nat.le_add_right _ _
  | v + 2, u, N, y, h, y81, y83 => by
    have r1 := Found.Pnp2345.pop_after prog N o0 x0 (o + 1) y h 81 (o + 5) (o + 2) (o + 2) (hf 1 _ rfl) true
      (tr (v + 1)) y81
    have r2 := Found.Pnp2345.pop_after prog _ o0 x0 (o + 2) _ r1 81 (o + 5) (o + 3) (o + 3) (hf 2 _ rfl) true
      (tr v) (upd_same _ _ _)
    have r3 := Found.Pnp2345.push_after prog _ o0 x0 (o + 3) _ r2 83 true (hf 3 _ rfl)
    have r4 := Found.Pnp2345.jmp_after prog _ o0 x0 (o + 3 + 1) _ r3 (o + 1) (hf 4 _ rfl)
    have z81 : upd (upd (upd y 81 (tr (v + 1))) 81 (tr v)) 83 (true :: upd (upd y 81 (tr (v + 1))) 81 (tr v) 83) 81
        = tr v := by rw [upd_other _ 83 81 _ rfl, upd_same]
    have z83 : upd (upd (upd y 81 (tr (v + 1))) 81 (tr v)) 83 (true :: upd (upd y 81 (tr (v + 1))) 81 (tr v) 83) 83
        = tr (u + 1) := by
      rw [upd_same, upd_other _ 81 83 _ rfl, upd_other _ 81 83 _ rfl, y83]
      rfl
    obtain ⟨M, z, bz, rz, z81', z83', fz⟩ := pass_run prog o hf o0 x0 v (u + 1) _ _ r4 z81 z83
    refine Exists.intro M (Exists.intro z (And.intro ?_ (And.intro rz (And.intro z81' (And.intro ?_ ?_)))))
    · have e : N + 1 + 1 + 1 + 1 + 2 * v + 2 = N + 2 * (v + 2) + 2 := by lib_nat
      rw [← e]
      exact bz
    · rw [z83']
      show tr (u + 1 + half v) = tr (u + (half v + 1))
      have e : u + 1 + half v = u + (half v + 1) := by lib_nat
      rw [e]
    · intro j a b
      rw [fz j a b, upd_other _ 83 j _ b, upd_other _ 81 j _ a, upd_other _ 81 j _ a]

theorem hl_loop (prog : List Ins) (o : Nat) (hf : Frag prog o hlP) (o0 : Nat) (x0 : Nat -> List Bool) :
    forall (R v N : Nat) (y : Nat -> List Bool), Runs prog N o0 x0 o y -> y 82 = tr R -> y 81 = tr v ->
    y 83 = [] ->
    Exists fun M => Exists fun z => M <= N + (7 * v + 5 * R + 3) /\ Runs prog M o0 x0 (o + 15) z /\
      z 16 = Nat.ble 1 (halfIt R v) :: y 16 /\
      (forall j, memN j [16, 81, 82, 83] = false -> z j = y j)
  | 0, v, N, y, h, y82, y81, y83 => by
    have r1 := runs_seq _ _ _ _ _ _ _ _ _ h
      (Found.Pnp70.run1_pop_nil prog o 82 (o + 11) (o + 1) (o + 1) (hf 0 _ rfl) y y82)
    cases v with
    | zero =>
      have r2 := runs_seq _ _ _ _ _ _ _ _ _ r1
        (Found.Pnp70.run1_pop_nil prog (o + 11) 81 (o + 14) (o + 12) (o + 12) (hf 11 _ rfl) y y81)
      have r3 := Found.Pnp2345.push_after prog _ o0 x0 (o + 14) _ r2 16 false (hf 14 _ rfl)
      refine Exists.intro _ (Exists.intro _ (And.intro ?_ (And.intro r3 (And.intro (upd_same _ _ _) ?_))))
      · show N + 1 + 1 + 1 <= N + (7 * 0 + 5 * 0 + 3)
        exact Nat.le_refl _
      · intro j hj
        rw [upd_other _ 16 j _ (memN_false j 16 _ hj).1]
    | succ v' =>
      have r2 := Found.Pnp2345.pop_after prog _ o0 x0 (o + 11) y r1 81 (o + 14) (o + 12) (o + 12) (hf 11 _ rfl)
        true (tr v') y81
      have r3 := Found.Pnp2345.push_after prog _ o0 x0 (o + 12) _ r2 16 true (hf 12 _ rfl)
      have r4 := Found.Pnp2345.jmp_after prog _ o0 x0 (o + 12 + 1) _ r3 (o + 15) (hf 13 _ rfl)
      refine Exists.intro _ (Exists.intro _ (And.intro ?_ (And.intro r4 (And.intro ?_ ?_))))
      · have e : N + (7 * (v' + 1) + 5 * 0 + 3) = N + 1 + 1 + 1 + 1 + (7 * v' + 6) := by lib_nat
        rw [e]
        exact Nat.le_add_right _ _
      · rw [upd_same, upd_other _ 81 16 _ rfl]
        rfl
      · intro j hj
        have q := memN_false j 16 _ hj
        have q1 := memN_false j 81 _ q.2
        rw [upd_other _ 16 j _ q.1, upd_other _ 81 j _ q1.1]
  | R + 1, v, N, y, h, y82, y81, y83 => by
    have r1 := Found.Pnp2345.pop_after prog N o0 x0 o y h 82 (o + 11) (o + 1) (o + 1) (hf 0 _ rfl) true (tr R) y82
    obtain ⟨M2, y2, b2, r2, a81, a83, f2⟩ := pass_run prog o hf o0 x0 v 0 _ _ r1
      (by rw [upd_other _ 82 81 _ rfl, y81]) (by rw [upd_other _ 82 83 _ rfl, y83]; rfl)
    have fm : Frag prog (o + 5) (mvallP 83 81) :=
      frag_mid prog o [Ins.pop 82 11 1 1, Ins.pop 81 5 2 2, Ins.pop 81 5 3 3, Ins.push 83 true, Ins.jmp 1]
        (mvallP 83 81) _ hf
    obtain ⟨y3, r3, a383, a381, f3⟩ := mv_step prog _ o0 x0 (o + 5) y2 r2 83 81 fm rfl
    have r4 := Found.Pnp2345.jmp_after prog _ o0 x0 (o + 5 + 5) _ r3 o (hf 10 _ rfl)
    have e81 : y3 81 = tr (half v) := by
      rw [a381, a81, a83, Nat.zero_add, revApp_tr]
      exact Found.Pnp2360.app_nil2 _
    have e82 : y3 82 = tr R := by rw [f3 82 rfl rfl, f2 82 rfl rfl, upd_same]
    rw [a83, tr_len, Nat.zero_add] at r4
    obtain ⟨M, z, bz, rz, z16, fz⟩ := hl_loop prog o hf o0 x0 R (half v) _ y3 r4 e82 e81 a383
    have y316 : y3 16 = y 16 := by rw [f3 16 rfl rfl, f2 16 rfl rfl, upd_other _ 82 16 _ rfl]
    refine Exists.intro M (Exists.intro z (And.intro ?_ (And.intro rz (And.intro ?_ ?_))))
    · have hb := Nat.le_trans bz (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right b2 _) _) _)
      have t2 := two_half v
      have e1 : N + 1 + 2 * v + 2 + (3 * half v + 1) + 1 + (7 * half v + 5 * R + 3) + 0 =
          (N + 2 * v + 10 * half v + 5 * R + 8) := by lib_nat
      have e2 : N + (7 * v + 5 * (R + 1) + 3) = N + 2 * v + 5 * v + 5 * R + 8 := by lib_nat
      have k1 : 10 * half v <= 5 * v := by
        have e3 : 10 * half v = 5 * (2 * half v) := by lib_nat
        rw [e3]
        exact Nat.mul_le_mul_left 5 t2
      rw [e2]
      have hb' : M <= N + 2 * v + 10 * half v + 5 * R + 8 := by
        rw [← e1]
        exact hb
      exact Nat.le_trans hb' (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left k1 _) _) _)
    · rw [z16, y316]
      rfl
    · intro j hj
      have q := memN_false j 16 _ hj
      have q1 := memN_false j 81 _ q.2
      have q2 := memN_false j 82 _ q1.2
      have q3 := memN_false j 83 _ q2.2
      rw [fz j hj, f3 j q3.1 q1.1, f2 j q1.1 q3.1, upd_other _ 82 j _ q2.1]

def dcP : List Ins := [Ins.pop 46 4 1 1, Ins.push 61 true, Ins.push 61 true, Ins.jmp 0, Ins.push 61 true]

theorem dc_run (prog : List Ins) (o : Nat) (hf : Frag prog o dcP) (o0 : Nat) (x0 : Nat -> List Bool) :
    forall (l : List Bool) (b N : Nat) (y : Nat -> List Bool), Runs prog N o0 x0 o y -> y 46 = l -> y 61 = tr b ->
    Exists fun M => Exists fun z => M <= N + (4 * l.length + 2) /\ Runs prog M o0 x0 (o + 5) z /\ z 46 = [] /\
      z 61 = tr (2 * l.length + 1 + b) /\ (forall j, Nat.beq j 46 = false -> Nat.beq j 61 = false -> z j = y j)
  | [], b, N, y, h, y46, y61 => by
    have r1 := runs_seq _ _ _ _ _ _ _ _ _ h
      (Found.Pnp70.run1_pop_nil prog o 46 (o + 4) (o + 1) (o + 1) (hf 0 _ rfl) y y46)
    have r2 := Found.Pnp2345.push_after prog _ o0 x0 (o + 4) _ r1 61 true (hf 4 _ rfl)
    refine Exists.intro _ (Exists.intro _ (And.intro (Nat.le_refl _) (And.intro r2 (And.intro ?_ (And.intro ?_ ?_)))))
    · rw [upd_other _ 61 46 _ rfl, y46]
    · rw [upd_same, y61]
      show tr (b + 1) = tr (2 * 0 + 1 + b)
      have e : 2 * 0 + 1 + b = b + 1 := by lib_nat
      rw [e]
    · intro j _ a
      rw [upd_other _ 61 j _ a]
  | c :: l, b, N, y, h, y46, y61 => by
    have r1 := Found.Pnp2345.pop_after prog N o0 x0 o y h 46 (o + 4) (o + 1) (o + 1) (hf 0 _ rfl) c l y46
    have e1 : Found.Pnp70.bsel c (o + 1) (o + 1) = o + 1 := by cases c <;> rfl
    rw [e1] at r1
    have r2 := Found.Pnp2345.push_after prog _ o0 x0 (o + 1) _ r1 61 true (hf 1 _ rfl)
    have r3 := Found.Pnp2345.push_after prog _ o0 x0 (o + 1 + 1) _ r2 61 true (hf 2 _ rfl)
    have r4 := Found.Pnp2345.jmp_after prog _ o0 x0 (o + 1 + 1 + 1) _ r3 o (hf 3 _ rfl)
    obtain ⟨M, z, bz, rz, z46, z61, fz⟩ := dc_run prog o hf o0 x0 l (b + 2) _ _ r4
      (by rw [upd_other _ 61 46 _ rfl, upd_other _ 61 46 _ rfl, upd_same])
      (by rw [upd_same, upd_same, upd_other _ 46 61 _ rfl, y61]; rfl)
    refine Exists.intro M (Exists.intro z (And.intro ?_ (And.intro rz (And.intro z46 (And.intro ?_ ?_)))))
    · have e : N + 1 + 1 + 1 + 1 + (4 * l.length + 2) = N + (4 * (c :: l).length + 2) := by
        show N + 1 + 1 + 1 + 1 + (4 * l.length + 2) = N + (4 * (l.length + 1) + 2)
        lib_nat
      rw [← e]
      exact bz
    · rw [z61]
      show tr (2 * l.length + 1 + (b + 2)) = tr (2 * (l.length + 1) + 1 + b)
      have e : 2 * l.length + 1 + (b + 2) = 2 * (l.length + 1) + 1 + b := by lib_nat
      rw [e]
    · intro j a c'
      rw [fz j a c', upd_other _ 61 j _ c', upd_other _ 61 j _ c', upd_other _ 46 j _ a]

end Found.Pnp2408

#print axioms Found.Pnp2408.two_half
#print axioms Found.Pnp2408.half_two
#print axioms Found.Pnp2408.half_mono
#print axioms Found.Pnp2408.half_ge
#print axioms Found.Pnp2408.pow_half
#print axioms Found.Pnp2408.pass_run
#print axioms Found.Pnp2408.hl_loop
#print axioms Found.Pnp2408.dc_run

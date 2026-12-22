/-
  T330 piece 2397. found/Pnp2397 -- reading z only, and putting the input back (cell 3, step (S0')).

  unenc_z: on enc z w' = dbl z ++ (1 :: 1 :: w') the UNENC fragment unencP 13 40 (Pnp71) reads only the z part: it
  ends at o + 7 with 13 = w' and 40 = revApp z q within 4|z| + 2 steps. reP (9 instructions) puts the input back:
  it pushes the separator 1 1 onto 13 and then, for each bit b popped from 40, pushes b and 0. rd_dbl: the result
  is revDbl, and revDbl (revApp z []) (1 :: 1 :: w') = enc z w'. re_run: from 40 = revApp z [] and 13 = w', the run
  ends at o + 9 with 13 = enc z w' and 40 empty within 4|z| + 3 steps.
    * unenc_z, revDbl, rd_dbl, reP, re_loop, re_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2396
import lib.Semi

namespace Found.Pnp2397

set_option autoImplicit false

open Found.Pnp20 (Ins upd revApp upd_same upd_other)
open Found.Pnp21 (shift Frag Runs runs_seq)
open Found.Pnp4 (dbl enc)
open Found.Pnp71 (unencP)
open Found.Pnp2345 (pop_after jmp_after)
open Found.Pnp2377 (push_step)

theorem unenc_z (prog : List Ins) (o : Nat) (hf : Frag prog o (unencP 13 40)) (w' : List Bool) (o0 : Nat)
    (x0 : Nat -> List Bool) : forall (z q : List Bool) (N : Nat) (y : Nat -> List Bool), Runs prog N o0 x0 o y ->
    y 13 = dbl z ++ (true :: true :: w') -> y 40 = q ->
    Exists fun M => Exists fun y' => M <= N + 4 * z.length + 2 /\ Runs prog M o0 x0 (o + 7) y' /\ y' 13 = w' /\
      y' 40 = revApp z q /\ (forall j, Nat.beq j 13 = false -> Nat.beq j 40 = false -> y' j = y j)
  | [], q, N, y, h, y13, y40 => by
    have r1 := pop_after prog N o0 x0 o y h 13 (o + 7) (o + 1) (o + 6) (hf 0 _ rfl) true (true :: w') y13
    have r2 := pop_after prog _ o0 x0 (o + 6) _ r1 13 (o + 7) (o + 7) (o + 7) (hf 6 _ rfl) true w'
      (upd_same _ _ _)
    refine Exists.intro _ (Exists.intro _ (And.intro (Nat.le_refl _) (And.intro r2 (And.intro ?_ (And.intro ?_ ?_)))))
    · rw [upd_same]
    · rw [upd_other _ 13 40 _ rfl, upd_other _ 13 40 _ rfl, y40]
      rfl
    · intro j p _
      rw [upd_other _ 13 j _ p, upd_other _ 13 j _ p]
  | b :: z, q, N, y, h, y13, y40 => by
    have r1 := pop_after prog N o0 x0 o y h 13 (o + 7) (o + 1) (o + 6) (hf 0 _ rfl) false
      (b :: (dbl z ++ (true :: true :: w'))) y13
    have r2 := pop_after prog _ o0 x0 (o + 1) _ r1 13 (o + 7) (o + 2) (o + 4) (hf 1 _ rfl) b
      (dbl z ++ (true :: true :: w')) (upd_same _ _ _)
    have hstep : Exists fun y2 => Runs prog (N + 1 + 1 + 1 + 1) o0 x0 o y2 /\ y2 13 = dbl z ++ (true :: true :: w') /\
        y2 40 = b :: q /\ (forall j, Nat.beq j 13 = false -> Nat.beq j 40 = false -> y2 j = y j) := by
      cases b with
      | false =>
        obtain ⟨y2, r3, a40, f3⟩ := push_step prog _ o0 x0 (o + 2) _ r2 40 false (hf 2 _ rfl)
        have r4 := jmp_after prog _ o0 x0 _ y2 r3 (o + 0) (hf 3 _ rfl)
        refine Exists.intro y2 (And.intro r4 (And.intro ?_ (And.intro ?_ ?_)))
        · rw [f3 13 rfl, upd_same]
        · rw [a40, upd_other _ 13 40 _ rfl, upd_other _ 13 40 _ rfl, y40]
        · intro j p q'
          rw [f3 j q', upd_other _ 13 j _ p, upd_other _ 13 j _ p]
      | true =>
        obtain ⟨y2, r3, a40, f3⟩ := push_step prog _ o0 x0 (o + 4) _ r2 40 true (hf 4 _ rfl)
        have r4 := jmp_after prog _ o0 x0 _ y2 r3 (o + 0) (hf 5 _ rfl)
        refine Exists.intro y2 (And.intro r4 (And.intro ?_ (And.intro ?_ ?_)))
        · rw [f3 13 rfl, upd_same]
        · rw [a40, upd_other _ 13 40 _ rfl, upd_other _ 13 40 _ rfl, y40]
        · intro j p q'
          rw [f3 j q', upd_other _ 13 j _ p, upd_other _ 13 j _ p]
    obtain ⟨y2, r4, b13, b40, f2⟩ := hstep
    obtain ⟨M, y', bM, rM, c13, c40, fz⟩ := unenc_z prog o hf w' o0 x0 z (b :: q) _ y2 r4 b13 b40
    refine Exists.intro M (Exists.intro y' (And.intro ?_ (And.intro rM (And.intro c13 (And.intro c40 ?_)))))
    · have e : N + 4 * (z.length + 1) + 2 = N + 1 + 1 + 1 + 1 + 4 * z.length + 2 := by lib_nat
      show M <= N + 4 * (z.length + 1) + 2
      rw [e]
      exact bM
    · intro j p q'
      rw [fz j p q', f2 j p q']

def revDbl : List Bool -> List Bool -> List Bool
  | [], u => u
  | b :: l, u => revDbl l (false :: b :: u)

theorem rd_app : forall (z c u : List Bool), revDbl (revApp z c) u = revDbl c (dbl z ++ u)
  | [], _, _ => rfl
  | b :: z, c, u => rd_app z (b :: c) u

theorem rd_dbl (z w' : List Bool) : revDbl (revApp z []) (true :: true :: w') = enc z w' :=
  rd_app z [] (true :: true :: w')

def reP : List Ins :=
  [.push 13 true, .push 13 true, .pop 40 9 3 6, .push 13 false, .push 13 false, .jmp 2, .push 13 true,
    .push 13 false, .jmp 2]

theorem re_loop (prog : List Ins) (o : Nat) (hf : Frag prog o reP) (o0 : Nat) (x0 : Nat -> List Bool) :
    forall (l u : List Bool) (N : Nat) (y : Nat -> List Bool), Runs prog N o0 x0 (o + 2) y -> y 40 = l -> y 13 = u ->
    Exists fun M => Exists fun y' => M <= N + 4 * l.length + 1 /\ Runs prog M o0 x0 (o + 9) y' /\
      y' 13 = revDbl l u /\ y' 40 = [] /\ (forall j, Nat.beq j 13 = false -> Nat.beq j 40 = false -> y' j = y j)
  | [], u, N, y, h, y40, y13 =>
    Exists.intro (N + 1) (Exists.intro y (And.intro (Nat.le_refl _) (And.intro
      (runs_seq _ _ _ _ _ _ _ _ _ h (Found.Pnp70.run1_pop_nil prog (o + 2) 40 (o + 9) (o + 3) (o + 6) (hf 2 _ rfl) y y40))
      (And.intro y13 (And.intro y40 (fun _ _ _ => rfl))))))
  | b :: l, u, N, y, h, y40, y13 => by
    have r1 := pop_after prog N o0 x0 (o + 2) y h 40 (o + 9) (o + 3) (o + 6) (hf 2 _ rfl) b l y40
    have hstep : Exists fun y2 => Runs prog (N + 1 + 1 + 1 + 1) o0 x0 (o + 2) y2 /\ y2 40 = l /\
        y2 13 = false :: b :: u /\ (forall j, Nat.beq j 13 = false -> Nat.beq j 40 = false -> y2 j = y j) := by
      cases b with
      | false =>
        obtain ⟨y2, r2, a13, f2⟩ := push_step prog _ o0 x0 (o + 3) _ r1 13 false (hf 3 _ rfl)
        obtain ⟨y3, r3, b13, f3⟩ := push_step prog _ o0 x0 (o + 3 + 1) y2 r2 13 false (hf 4 _ rfl)
        have r4 := jmp_after prog _ o0 x0 _ y3 r3 (o + 2) (hf 5 _ rfl)
        refine Exists.intro y3 (And.intro r4 (And.intro ?_ (And.intro ?_ ?_)))
        · rw [f3 40 rfl, f2 40 rfl, upd_same]
        · rw [b13, a13, upd_other _ 40 13 _ rfl, y13]
        · intro j p q'
          rw [f3 j p, f2 j p, upd_other _ 40 j _ q']
      | true =>
        obtain ⟨y2, r2, a13, f2⟩ := push_step prog _ o0 x0 (o + 6) _ r1 13 true (hf 6 _ rfl)
        obtain ⟨y3, r3, b13, f3⟩ := push_step prog _ o0 x0 (o + 6 + 1) y2 r2 13 false (hf 7 _ rfl)
        have r4 := jmp_after prog _ o0 x0 _ y3 r3 (o + 2) (hf 8 _ rfl)
        refine Exists.intro y3 (And.intro r4 (And.intro ?_ (And.intro ?_ ?_)))
        · rw [f3 40 rfl, f2 40 rfl, upd_same]
        · rw [b13, a13, upd_other _ 40 13 _ rfl, y13]
        · intro j p q'
          rw [f3 j p, f2 j p, upd_other _ 40 j _ q']
    obtain ⟨y2, r4, b40, b13, f2⟩ := hstep
    obtain ⟨M, y', bM, rM, c13, c40, fz⟩ := re_loop prog o hf o0 x0 l (false :: b :: u) _ y2 r4 b40 b13
    refine Exists.intro M (Exists.intro y' (And.intro ?_ (And.intro rM (And.intro c13 (And.intro c40 ?_)))))
    · have e : N + 4 * (l.length + 1) + 1 = N + 1 + 1 + 1 + 1 + 4 * l.length + 1 := by lib_nat
      show M <= N + 4 * (l.length + 1) + 1
      rw [e]
      exact bM
    · intro j p q'
      rw [fz j p q', f2 j p q']

theorem re_run (prog : List Ins) (o : Nat) (hf : Frag prog o reP) (z w' : List Bool) (N o0 : Nat)
    (x0 y : Nat -> List Bool) (h : Runs prog N o0 x0 o y) (y40 : y 40 = revApp z []) (y13 : y 13 = w') :
    Exists fun M => Exists fun y' => M <= N + (4 * z.length + 3) /\ Runs prog M o0 x0 (o + 9) y' /\
      y' 13 = enc z w' /\ y' 40 = [] /\ (forall j, Nat.beq j 13 = false -> Nat.beq j 40 = false -> y' j = y j) := by
  obtain ⟨y1, r1, a13, f1⟩ := push_step prog N o0 x0 o y h 13 true (hf 0 _ rfl)
  obtain ⟨y2, r2, b13, f2⟩ := push_step prog _ o0 x0 (o + 1) y1 r1 13 true (hf 1 _ rfl)
  have c40 : y2 40 = revApp z [] := by rw [f2 40 rfl, f1 40 rfl, y40]
  have c13 : y2 13 = true :: true :: w' := by rw [b13, a13, y13]
  obtain ⟨M, y', bM, rM, d13, d40, fz⟩ := re_loop prog o hf o0 x0 (revApp z []) _ _ y2 r2 c40 c13
  refine Exists.intro M (Exists.intro y' (And.intro ?_ (And.intro rM (And.intro ?_ (And.intro d40 ?_)))))
  · have l : (revApp z []).length = z.length := by
      rw [Found.Pnp2389.len_rev]
      rfl
    rw [l] at bM
    have e : N + (4 * z.length + 3) = N + 1 + 1 + 4 * z.length + 1 := by lib_nat
    rw [e]
    exact bM
  · rw [d13, rd_dbl]
  · intro j p q'
    rw [fz j p q', f2 j p, f1 j p]

end Found.Pnp2397

#print axioms Found.Pnp2397.unenc_z
#print axioms Found.Pnp2397.rd_app
#print axioms Found.Pnp2397.rd_dbl
#print axioms Found.Pnp2397.re_loop
#print axioms Found.Pnp2397.re_run

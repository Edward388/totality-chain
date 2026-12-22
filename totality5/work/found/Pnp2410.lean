/-
  T330 piece 2410. found/Pnp2410 -- the binary increment of the end-case scan (cell 3, step (S0')).

  A word W is kept reversed (last bit on top). incR adds one to the reversed word: a top 0 becomes 1, a top 1
  becomes 0 with a carry, and an empty word (every bit was 1) becomes 0, so the all-ones word of length l steps to
  the all-zeros word of length l + 1. fz j x puts j zeros on x. incP (9 instructions): pop 90 while it is 1 and
  count the carries in 93, then set the first 0 (or a new 0 at overflow), then push one 0 for each carry.
  flush_run, carry_run, inc_run: started with 90 = l and 93 empty, incP ends at o + 9 with 90 = incR l and 93 empty
  within 6|l| + 6 steps, the other registers unchanged.
    * incR, fz, fz_succ, incP, flush_run, carry_run, inc_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2409
import lib.Semi

namespace Found.Pnp2410

set_option autoImplicit false

open Found.Pnp20 (Ins upd revApp upd_same upd_other)
open Found.Pnp21 (shift Frag Runs runs_seq)
open Found.Pnp23 (tr)

def incR : List Bool -> List Bool
  | [] => [false]
  | false :: t => true :: t
  | true :: t => false :: incR t

def fz : Nat -> List Bool -> List Bool
  | 0, x => x
  | j + 1, x => false :: fz j x

theorem fz_succ : forall (j : Nat) (x : List Bool), fz (j + 1) x = fz j (false :: x)
  | 0, _ => rfl
  | j + 1, x => by
    show false :: fz (j + 1) x = false :: fz j (false :: x)
    rw [fz_succ j x]

def incP : List Ins :=
  [Ins.pop 90 5 3 1, Ins.push 93 true, Ins.jmp 0, Ins.push 90 true, Ins.jmp 6, Ins.push 90 false,
    Ins.pop 93 9 7 7, Ins.push 90 false, Ins.jmp 6]

theorem flush_run (prog : List Ins) (o : Nat) (hf : Frag prog o incP) (o0 : Nat) (x0 : Nat -> List Bool) :
    forall (j N : Nat) (x : List Bool) (y : Nat -> List Bool), Runs prog N o0 x0 (o + 6) y -> y 93 = tr j ->
    y 90 = x ->
    Exists fun M => Exists fun z => M <= N + (3 * j + 1) /\ Runs prog M o0 x0 (o + 9) z /\ z 90 = fz j x /\
      z 93 = [] /\ (forall i, Nat.beq i 90 = false -> Nat.beq i 93 = false -> z i = y i)
  | 0, N, x, y, h, y93, y90 => by
    have r := runs_seq _ _ _ _ _ _ _ _ _ h
      (Found.Pnp70.run1_pop_nil prog (o + 6) 93 (o + 9) (o + 7) (o + 7) (hf 6 _ rfl) y y93)
    exact Exists.intro _ (Exists.intro y (And.intro (Nat.le_refl _) (And.intro r (And.intro y90
      (And.intro y93 (fun _ _ _ => rfl))))))
  | j + 1, N, x, y, h, y93, y90 => by
    have r1 := Found.Pnp2345.pop_after prog N o0 x0 (o + 6) y h 93 (o + 9) (o + 7) (o + 7) (hf 6 _ rfl) true (tr j) y93
    have r2 := Found.Pnp2345.push_after prog _ o0 x0 (o + 7) _ r1 90 false (hf 7 _ rfl)
    have r3 := Found.Pnp2345.jmp_after prog _ o0 x0 (o + 7 + 1) _ r2 (o + 6) (hf 8 _ rfl)
    obtain ⟨M, z, bz, rz, z90, z93, fz'⟩ := flush_run prog o hf o0 x0 j _ (false :: x) _ r3
      (by rw [upd_other _ 90 93 _ rfl, upd_same]) (by rw [upd_same, upd_other _ 93 90 _ rfl, y90])
    refine Exists.intro M (Exists.intro z (And.intro ?_ (And.intro rz (And.intro ?_ (And.intro z93 ?_)))))
    · have e : N + 1 + 1 + 1 + (3 * j + 1) = N + (3 * (j + 1) + 1) := by lib_nat
      rw [← e]
      exact bz
    · rw [z90, fz_succ]
    · intro i a b
      rw [fz' i a b, upd_other _ 90 i _ a, upd_other _ 93 i _ b]

theorem carry_run (prog : List Ins) (o : Nat) (hf : Frag prog o incP) (o0 : Nat) (x0 : Nat -> List Bool) :
    forall (l : List Bool) (j N : Nat) (y : Nat -> List Bool), Runs prog N o0 x0 o y -> y 90 = l -> y 93 = tr j ->
    Exists fun M => Exists fun z => M <= N + (6 * l.length + 3 * j + 4) /\ Runs prog M o0 x0 (o + 9) z /\
      z 90 = fz j (incR l) /\ z 93 = [] /\ (forall i, Nat.beq i 90 = false -> Nat.beq i 93 = false -> z i = y i)
  | [], j, N, y, h, y90, y93 => by
    have r1 := runs_seq _ _ _ _ _ _ _ _ _ h
      (Found.Pnp70.run1_pop_nil prog o 90 (o + 5) (o + 3) (o + 1) (hf 0 _ rfl) y y90)
    have r2 := Found.Pnp2345.push_after prog _ o0 x0 (o + 5) _ r1 90 false (hf 5 _ rfl)
    obtain ⟨M, z, bz, rz, z90, z93, fz'⟩ := flush_run prog o hf o0 x0 j _ [false] _ r2
      (by rw [upd_other _ 90 93 _ rfl, y93]) (by rw [upd_same, y90])
    refine Exists.intro M (Exists.intro z (And.intro ?_ (And.intro rz (And.intro z90 (And.intro z93 ?_)))))
    · show M <= N + (6 * 0 + 3 * j + 4)
      have e : N + (6 * 0 + 3 * j + 4) = N + 1 + 1 + (3 * j + 1) + 1 := by lib_nat
      rw [e]
      exact Nat.le_succ_of_le bz
    · intro i a b
      rw [fz' i a b, upd_other _ 90 i _ a]
  | false :: t, j, N, y, h, y90, y93 => by
    have r1 := Found.Pnp2345.pop_after prog N o0 x0 o y h 90 (o + 5) (o + 3) (o + 1) (hf 0 _ rfl) false t y90
    have r2 := Found.Pnp2345.push_after prog _ o0 x0 (o + 3) _ r1 90 true (hf 3 _ rfl)
    have r3 := Found.Pnp2345.jmp_after prog _ o0 x0 (o + 3 + 1) _ r2 (o + 6) (hf 4 _ rfl)
    obtain ⟨M, z, bz, rz, z90, z93, fz'⟩ := flush_run prog o hf o0 x0 j _ (true :: t) _ r3
      (by rw [upd_other _ 90 93 _ rfl, upd_other _ 90 93 _ rfl, y93]) (by rw [upd_same, upd_same])
    refine Exists.intro M (Exists.intro z (And.intro ?_ (And.intro rz (And.intro z90 (And.intro z93 ?_)))))
    · show M <= N + (6 * (t.length + 1) + 3 * j + 4)
      have e : N + (6 * (t.length + 1) + 3 * j + 4) = N + 1 + 1 + 1 + (3 * j + 1) + (6 * t.length + 6) := by lib_nat
      rw [e]
      exact Nat.le_trans bz (Nat.le_add_right _ _)
    · intro i a b
      rw [fz' i a b, upd_other _ 90 i _ a, upd_other _ 90 i _ a]
  | true :: t, j, N, y, h, y90, y93 => by
    have r1 := Found.Pnp2345.pop_after prog N o0 x0 o y h 90 (o + 5) (o + 3) (o + 1) (hf 0 _ rfl) true t y90
    have r2 := Found.Pnp2345.push_after prog _ o0 x0 (o + 1) _ r1 93 true (hf 1 _ rfl)
    have r3 := Found.Pnp2345.jmp_after prog _ o0 x0 (o + 1 + 1) _ r2 o (hf 2 _ rfl)
    obtain ⟨M, z, bz, rz, z90, z93, fz'⟩ := carry_run prog o hf o0 x0 t (j + 1) _ _ r3
      (by rw [upd_other _ 93 90 _ rfl, upd_same]) (by rw [upd_same, upd_other _ 90 93 _ rfl, y93]; rfl)
    refine Exists.intro M (Exists.intro z (And.intro ?_ (And.intro rz (And.intro ?_ (And.intro z93 ?_)))))
    · show M <= N + (6 * (t.length + 1) + 3 * j + 4)
      have e : N + (6 * (t.length + 1) + 3 * j + 4) = N + 1 + 1 + 1 + (6 * t.length + 3 * (j + 1) + 4) := by lib_nat
      rw [e]
      exact bz
    · rw [z90, fz_succ]
      rfl
    · intro i a b
      rw [fz' i a b, upd_other _ 93 i _ b, upd_other _ 90 i _ a]

theorem inc_run (prog : List Ins) (o : Nat) (hf : Frag prog o incP) (o0 : Nat) (x0 : Nat -> List Bool)
    (l : List Bool) (N : Nat) (y : Nat -> List Bool) (h : Runs prog N o0 x0 o y) (y90 : y 90 = l) (y93 : y 93 = []) :
    Exists fun M => Exists fun z => M <= N + (6 * l.length + 6) /\ Runs prog M o0 x0 (o + 9) z /\
      z 90 = incR l /\ z 93 = [] /\ (forall i, Nat.beq i 90 = false -> Nat.beq i 93 = false -> z i = y i) := by
  obtain ⟨M, z, bz, rz, z90, z93, fz'⟩ := carry_run prog o hf o0 x0 l 0 N y h y90 y93
  refine Exists.intro M (Exists.intro z (And.intro ?_ (And.intro rz (And.intro z90 (And.intro z93 fz')))))
  have e : N + (6 * l.length + 3 * 0 + 4) = N + (6 * l.length + 4) := by lib_nat
  rw [e] at bz
  exact Nat.le_trans bz (Nat.add_le_add_left (Nat.add_le_add_left (Nat.le_succ_of_le (Nat.le_succ 4)) _) _)

end Found.Pnp2410

#print axioms Found.Pnp2410.fz_succ
#print axioms Found.Pnp2410.flush_run
#print axioms Found.Pnp2410.carry_run
#print axioms Found.Pnp2410.inc_run

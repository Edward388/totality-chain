/-
  T330 piece 2388. found/Pnp2388 -- the header loop of the code stage (cell 3, step (S0')).

  hdP xB (5 instructions) reads the header 1^m 0 of a program code from register 46: for every 1 it pushes a 1 onto
  register 48 and onto the counter register 52; at the 0 it pushes one more 1 onto 52; on an empty register it goes
  to xB. hd_run: started with 46 = s and 48 = 52 = 1^a, it follows readU of Pnp2380 -- none goes to o + xB, and
  some (m, t) reaches o + 5 with 46 = t, 48 = 1^(a + m), 52 = 1^(a + m + 1) -- within 4|s| + 2 steps.
    * hdP, HdOut, hd_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2387
import lib.Semi

namespace Found.Pnp2388

set_option autoImplicit false

open Found.Pnp20 (Ins upd upd_same upd_other)
open Found.Pnp21 (Frag Runs runs_seq)
open Found.Pnp23 (tr)
open Found.Pnp70 (run1_pop_nil)
open Found.Pnp2345 (pop_after push_after jmp_after)
open Found.Pnp2380 (readU)

def hdP (xB : Nat) : List Ins := [.pop 46 xB 4 1, .push 48 true, .push 52 true, .jmp 0, .push 52 true]

/-- What the header loop does, by the result of readU. -/
def HdOut (prog : List Ins) (o0 : Nat) (x0 : Nat -> List Bool) (N o xB a L : Nat) (y : Nat -> List Bool) :
    Option (Prod Nat (List Bool)) -> Prop
  | none => Exists fun M => Exists fun y' => M <= N + 4 * L + 2 /\ Runs prog M o0 x0 (o + xB) y'
  | some (m, t) => Exists fun M => Exists fun y' => M <= N + 4 * L + 2 /\ Runs prog M o0 x0 (o + 5) y' /\
      y' 46 = t /\ y' 48 = tr (a + m) /\ y' 52 = tr (a + m + 1) /\
      (forall i, Nat.beq i 46 = false -> Nat.beq i 48 = false -> Nat.beq i 52 = false -> y' i = y i)

theorem hd_run (prog : List Ins) (o xB : Nat) (hf : Frag prog o (hdP xB)) :
    forall (s : List Bool) (a N o0 : Nat) (x0 y : Nat -> List Bool), Runs prog N o0 x0 o y -> y 46 = s ->
    y 48 = tr a -> y 52 = tr a -> HdOut prog o0 x0 N o xB a s.length y (readU s)
  | [], a, N, o0, x0, y, h, hs, _, _ =>
    Exists.intro (N + 1) (Exists.intro y (And.intro (by
      have e : N + 4 * 0 + 2 = N + 1 + 1 := by lib_nat
      show N + 1 <= N + 4 * 0 + 2
      rw [e]
      exact Nat.le_succ _)
      (runs_seq _ _ _ _ _ _ _ _ _ h (run1_pop_nil prog o 46 (o + xB) (o + 4) (o + 1) (hf 0 _ rfl) y hs))))
  | false :: t, a, N, o0, x0, y, h, hs, h48, h52 => by
    have s1 := pop_after prog N o0 x0 o y h 46 (o + xB) (o + 4) (o + 1) (hf 0 _ rfl) false t hs
    have s2 := push_after prog _ o0 x0 _ _ s1 52 true (hf 4 _ rfl)
    refine Exists.intro _ (Exists.intro _ (And.intro ?_ (And.intro s2 (And.intro ?_ (And.intro ?_
      (And.intro ?_ ?_))))))
    · have e : N + 4 * (t.length + 1) + 2 = N + 1 + 1 + (4 * t.length + 4) := by lib_nat
      show N + 1 + 1 <= N + 4 * (t.length + 1) + 2
      rw [e]
      exact Nat.le_add_right _ _
    · rw [upd_other _ 52 46 _ rfl, upd_same]
    · rw [upd_other _ 52 48 _ rfl, upd_other _ 46 48 _ rfl, h48]
      rfl
    · rw [upd_same, upd_other _ 46 52 _ rfl, h52]
      rfl
    · intro i a1 _ a3
      rw [upd_other _ 52 i _ a3, upd_other _ 46 i _ a1]
  | true :: t, a, N, o0, x0, y, h, hs, h48, h52 => by
    have s1 := pop_after prog N o0 x0 o y h 46 (o + xB) (o + 4) (o + 1) (hf 0 _ rfl) true t hs
    have s2 := push_after prog _ o0 x0 _ _ s1 48 true (hf 1 _ rfl)
    have s3 := push_after prog _ o0 x0 _ _ s2 52 true (hf 2 _ rfl)
    have s4 := jmp_after prog _ o0 x0 _ _ s3 (o + 0) (hf 3 _ rfl)
    have y46 : upd (upd (upd y 46 t) 48 (true :: upd y 46 t 48)) 52 (true :: upd (upd y 46 t) 48 (true :: upd y 46 t 48) 52) 46 = t := by
      rw [upd_other _ 52 46 _ rfl, upd_other _ 48 46 _ rfl, upd_same]
    have y48 : upd (upd (upd y 46 t) 48 (true :: upd y 46 t 48)) 52 (true :: upd (upd y 46 t) 48 (true :: upd y 46 t 48) 52) 48 = tr (a + 1) := by
      rw [upd_other _ 52 48 _ rfl, upd_same, upd_other _ 46 48 _ rfl, h48]
      rfl
    have y52 : upd (upd (upd y 46 t) 48 (true :: upd y 46 t 48)) 52 (true :: upd (upd y 46 t) 48 (true :: upd y 46 t 48) 52) 52 = tr (a + 1) := by
      rw [upd_same, upd_other _ 48 52 _ rfl, upd_other _ 46 52 _ rfl, h52]
      rfl
    have ih := hd_run prog o xB hf t (a + 1) _ o0 x0 _ s4 y46 y48 y52
    have bnd : forall M, M <= N + 1 + 1 + 1 + 1 + 4 * t.length + 2 -> M <= N + 4 * (t.length + 1) + 2 := by
      intro M hM
      have e : N + 4 * (t.length + 1) + 2 = N + 1 + 1 + 1 + 1 + 4 * t.length + 2 + 0 := by lib_nat
      rw [e]
      exact hM
    have fr : forall (z : Nat -> List Bool), (forall i, Nat.beq i 46 = false -> Nat.beq i 48 = false ->
        Nat.beq i 52 = false -> z i = upd (upd (upd y 46 t) 48 (true :: upd y 46 t 48)) 52
          (true :: upd (upd y 46 t) 48 (true :: upd y 46 t 48) 52) i) ->
        forall i, Nat.beq i 46 = false -> Nat.beq i 48 = false -> Nat.beq i 52 = false -> z i = y i := by
      intro z hz i a1 a2 a3
      rw [hz i a1 a2 a3, upd_other _ 52 i _ a3, upd_other _ 48 i _ a2, upd_other _ 46 i _ a1]
    show HdOut prog o0 x0 N o xB a (t.length + 1) y (match readU t with
      | none => none
      | some (k, s) => some (k + 1, s))
    cases hr : readU t with
    | none =>
      rw [hr] at ih
      obtain ⟨M, z, bz, rz⟩ := ih
      exact Exists.intro M (Exists.intro z (And.intro (bnd M bz) rz))
    | some v =>
      cases v with
      | mk k s' =>
      rw [hr] at ih
      obtain ⟨M, z, bz, rz, z46, z48, z52, fz⟩ := ih
      have e1 : a + 1 + k = a + (k + 1) := by lib_nat
      rw [e1] at z48 z52
      exact Exists.intro M (Exists.intro z (And.intro (bnd M bz) (And.intro rz (And.intro z46 (And.intro z48
        (And.intro z52 (fr z fz)))))))

end Found.Pnp2388

#print axioms Found.Pnp2388.hd_run

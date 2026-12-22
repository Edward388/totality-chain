/-
  T330 piece 2356. found/Pnp2356 -- one round of the replay verifier for every counter pc <= |p| (cell 3, step (S0')).

  nth_none: nthI p pc = none forces |p| <= pc. rb p r = 16 |encP p| + 8 r + 50 is the step bound of a round.
  round: for every counter pc <= |p| and record entry e, one round of rndP either reaches the next round with the
  invariant at nextPc, the rest of the record and the stack stkStep r (nthI p pc) s e, or reaches the reject jump
  exactly when stkStep refuses the entry (Res of Pnp2354), within rb p r steps. It joins round_push, round_pop
  (Pnp2353--2354) and round_jmp, round_end (Pnp2355).
    * nth_none, le_antisymm', rb, round.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2355

namespace Found.Pnp2356

set_option autoImplicit false

open Found.Pnp20 (Ins nthI)
open Found.Pnp21 (Frag)
open Found.Pnp238 (encP)
open Found.Pnp2300 (nextPc stkStep)
open Found.Pnp2338 (ent)
open Found.Pnp2353 (rndP Inv round_push)
open Found.Pnp2354 (Res round_pop)
open Found.Pnp2355 (round_jmp round_end)

theorem nth_none : forall (p : List Ins) (pc : Nat), nthI p pc = none -> p.length <= pc
  | [], pc, _ => Nat.zero_le pc
  | _ :: _, 0, h => by cases h
  | _ :: p, pc + 1, h => Nat.succ_le_succ (nth_none p pc h)

theorem le_antisymm' (a b : Nat) (h1 : a <= b) (h2 : b <= a) : a = b := Nat.le_antisymm h1 h2

def rb (p : List Ins) (r : Nat) : Nat := 16 * (encP p).length + 8 * r + 50

theorem round (prog : List Ins) (o xL xR : Nat) (hf : Frag prog o (rndP xL xR)) (p : List Ins) (pc r : Nat)
    (hpc : pc <= p.length) (e : Option Bool) (w s : List Bool) (x : Nat -> List Bool)
    (hI : Inv p pc (ent e ++ w) s r x) :
    Exists fun N => Exists fun y => N <= rb p r /\
      Res prog p (nextPc (nthI p pc) pc e) r w x N o xL xR y (stkStep r (nthI p pc) s e) := by
  cases hn : nthI p pc with
  | none =>
    have hq : pc = p.length := le_antisymm' pc p.length hpc (nth_none p pc hn)
    have t := round_end prog o xL xR hf p pc r hq e w s x hI
    rw [hn] at t
    exact t
  | some i =>
    cases i with
    | push r0 b0 =>
      cases round_push prog o xL xR hf p pc r r0 b0 hn e w s x hI with
      | intro N hN =>
      cases hN with
      | intro y hy =>
      have hs := hy.2.2.2.2
      rw [hn] at hs
      rw [hs]
      have hI2 := hy.2.2.1
      rw [hn] at hI2
      exact Exists.intro N (Exists.intro y (And.intro (Nat.le_trans hy.1 (Nat.add_le_add_left (Nat.le_add_right 40 10) _))
        (And.intro hy.2.1 (And.intro hI2 hy.2.2.2.1))))
    | pop r0 e0 z0 w0 =>
      have t := round_pop prog o xL xR hf p pc r r0 e0 z0 w0 hn e w s x hI
      rw [hn] at t
      exact t
    | jmp l =>
      have t := round_jmp prog o xL xR hf p pc r l hn e w s x hI
      rw [hn] at t
      exact t

end Found.Pnp2356
#print axioms Found.Pnp2356.nth_none
#print axioms Found.Pnp2356.le_antisymm'
#print axioms Found.Pnp2356.rb
#print axioms Found.Pnp2356.round

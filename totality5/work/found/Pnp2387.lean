/-
  T330 piece 2387. found/Pnp2387 -- the pure code stage: a header 1^m 0 and exactly m instructions (cell 3, (S0')).

  The universal verifier reads the program of the simulated decider as a code c = unC m ++ encP p ++ junk. codeR reads
  the header m, then reads instructions with every jump target at most m (chk m (m + 1) of Pnp2380), and accepts
  only when exactly m instructions were read. code_enc: codeR (unC |p| ++ (encP p ++ r)) = some (p, r) for every
  program p with WF p (every target at most |p|, Pnp2352). code_sound: codeR s = some (p, r) gives that split of s and
  WF p. So the program the verifier runs is always well formed, and every well formed program has a code.
    * codeR, beq_self, beq_eq, code_enc, code_sound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2386

namespace Found.Pnp2387

set_option autoImplicit false

open Found.Pnp20 (Ins)
open Found.Pnp238 (unC encP)
open Found.Pnp2352 (WF)
open Found.Pnp2380 (bindU chk chk_enc chk_sound bindU_un bindU_some)

def codeR (s : List Bool) : Option (Prod (List Ins) (List Bool)) :=
  bindU s (fun m t => match chk m (m + 1) t with
    | none => none
    | some (p, r) => match Nat.beq p.length m with
      | true => some (p, r)
      | false => none)

theorem beq_self : forall n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self n

theorem beq_eq : forall a b : Nat, Nat.beq a b = true -> a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by cases h
  | _ + 1, 0, h => by cases h
  | a + 1, b + 1, h => congrArg Nat.succ (beq_eq a b h)

theorem code_enc (p : List Ins) (r : List Bool) (hw : WF p) : codeR (unC p.length ++ (encP p ++ r)) = some (p, r) := by
  refine (bindU_un p.length (encP p ++ r) _).trans ?_
  show (match chk p.length (p.length + 1) (encP p ++ r) with
    | none => none
    | some (p', r') => match Nat.beq p'.length p.length with
      | true => some (p', r')
      | false => none) = some (p, r)
  rw [chk_enc p.length r p (p.length + 1) hw (Nat.lt_succ_self _)]
  show (match Nat.beq p.length p.length with
    | true => some (p, r)
    | false => none) = some (p, r)
  rw [beq_self]

theorem code_sound (s r : List Bool) (p : List Ins) (h : codeR s = some (p, r)) :
    s = unC p.length ++ (encP p ++ r) /\ WF p := by
  obtain ⟨m, t, hs, hf⟩ := bindU_some s _ _ h
  have hf' : (match chk m (m + 1) t with
    | none => none
    | some (p, r) => match Nat.beq p.length m with
      | true => some (p, r)
      | false => none) = some (p, r) := hf
  cases hc : chk m (m + 1) t with
  | none =>
    rw [hc] at hf'
    cases hf'
  | some v =>
    cases v with
    | mk p0 r0 =>
    rw [hc] at hf'
    have hf2 : (match Nat.beq p0.length m with
      | true => some (p0, r0)
      | false => none) = some (p, r) := hf'
    cases hb : Nat.beq p0.length m with
    | false =>
      rw [hb] at hf2
      cases hf2
    | true =>
      rw [hb] at hf2
      cases hf2
      have em := beq_eq _ _ hb
      have cs := chk_sound m (m + 1) t _ _ hc
      rw [← em] at cs
      rw [← em] at hs
      rw [hs, cs.1]
      exact And.intro rfl cs.2

end Found.Pnp2387

#print axioms Found.Pnp2387.beq_self
#print axioms Found.Pnp2387.beq_eq
#print axioms Found.Pnp2387.code_enc
#print axioms Found.Pnp2387.code_sound

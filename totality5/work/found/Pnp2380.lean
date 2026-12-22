/-
  T330 piece 2380. found/Pnp2380 -- reading a program code with a target bound (cell 3, step (S0')).

  The universal verifier reads the program of the simulated decider from its input. readU reads a unary field 1^k 0;
  bindU continues with the field and the rest. rdI m reads one instruction code (Pnp238 encI: tag 00 push, 01 pop,
  10 jmp) whose jump targets are at most m, or the end mark 11; chk m k reads at most k instructions up to the end
  mark. chk_enc: on encP p ++ r, with every target of p at most m and |p| < k, chk gives (p, r). chk_sound: whenever
  chk gives (p, r), the string is encP p ++ r and every target of p is at most m.
    * readU, bindU, chkU, rdI, chk, TgtB, readU_un, readU_sound, bindU_un, bindU_some, chkU_un, chkU_some,
      rdI_enc, RdOk, rdI_spec, chk_enc, chk_sound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2378
import found.Pnp2379

namespace Found.Pnp2380

set_option autoImplicit false

open Found.Pnp20 (Ins nthI)
open Found.Pnp238 (unC encI encP app_assoc')
open Found.Pnp2352 (tgt)

def readU : List Bool -> Option (Prod Nat (List Bool))
  | [] => none
  | false :: r => some (0, r)
  | true :: r => match readU r with
    | none => none
    | some (k, s) => some (k + 1, s)

def bindU {a : Type} (s : List Bool) (f : Nat -> List Bool -> Option a) : Option a :=
  match readU s with
  | none => none
  | some (k, t) => f k t

/-- A unary field that is at most m. -/
def chkU {a : Type} (m : Nat) (s : List Bool) (f : Nat -> List Bool -> Option a) : Option a :=
  bindU s (fun e t => match Nat.ble e m with
    | true => f e t
    | false => none)

def rdI (m : Nat) : List Bool -> Option (Prod (Option Ins) (List Bool))
  | [] => none
  | [_] => none
  | false :: false :: s => bindU s (fun r s1 => match s1 with
    | [] => none
    | b :: s2 => some (some (.push r b), s2))
  | false :: true :: s => bindU s (fun r s1 => chkU m s1 (fun e s2 => chkU m s2 (fun z s3 => chkU m s3 (fun o s4 =>
      some (some (.pop r e z o), s4)))))
  | true :: false :: s => chkU m s (fun l s1 => some (some (.jmp l), s1))
  | true :: true :: s => some (none, s)

def chk (m : Nat) : Nat -> List Bool -> Option (Prod (List Ins) (List Bool))
  | 0, _ => none
  | k + 1, s => match rdI m s with
    | none => none
    | some (none, r) => some ([], r)
    | some (some i, r) => match chk m k r with
      | none => none
      | some (p, r') => some (i :: p, r')

/-- Every target of every instruction of p is at most m. -/
def TgtB (m : Nat) (p : List Ins) : Prop := forall pc i, nthI p pc = some i -> tgt i m

theorem readU_un (s : List Bool) : forall k : Nat, readU (unC k ++ s) = some (k, s)
  | 0 => rfl
  | k + 1 => by
    show (match readU (unC k ++ s) with
      | none => none
      | some (k, s) => some (k + 1, s)) = some (k + 1, s)
    rw [readU_un s k]

theorem readU_sound : forall (s s' : List Bool) (k : Nat), readU s = some (k, s') -> s = unC k ++ s'
  | [], _, _, h => by cases h
  | false :: r, s', k, h => by
    cases h
    rfl
  | true :: r, s', k, h => by
    have h' : (match readU r with
      | none => none
      | some (k, s) => some (k + 1, s)) = some (k, s') := h
    cases hr : readU r with
    | none =>
      rw [hr] at h'
      cases h'
    | some v =>
      cases v with
      | mk k0 s0 =>
      rw [hr] at h'
      cases h'
      rw [readU_sound r _ _ hr]
      rfl

theorem bindU_un {a : Type} (k : Nat) (s : List Bool) (f : Nat -> List Bool -> Option a) :
    bindU (unC k ++ s) f = f k s := by
  show (match readU (unC k ++ s) with
    | none => none
    | some (k, t) => f k t) = f k s
  rw [readU_un]

theorem bindU_some {a : Type} (s : List Bool) (f : Nat -> List Bool -> Option a) (v : a) (h : bindU s f = some v) :
    Exists fun k => Exists fun t => s = unC k ++ t /\ f k t = some v := by
  have h' : (match readU s with
    | none => none
    | some (k, t) => f k t) = some v := h
  cases hr : readU s with
  | none =>
    rw [hr] at h'
    cases h'
  | some w =>
    cases w with
    | mk k t =>
    rw [hr] at h'
    exact Exists.intro k (Exists.intro t (And.intro (readU_sound s t k hr) h'))

theorem chkU_un {a : Type} (m e : Nat) (s : List Bool) (f : Nat -> List Bool -> Option a) (he : e <= m) :
    chkU m (unC e ++ s) f = f e s := by
  refine (bindU_un e s _).trans ?_
  show (match Nat.ble e m with
    | true => f e s
    | false => none) = f e s
  rw [Nat.ble_eq_true_of_le he]

theorem chkU_some {a : Type} (m : Nat) (s : List Bool) (f : Nat -> List Bool -> Option a) (v : a)
    (h : chkU m s f = some v) : Exists fun e => Exists fun t => s = unC e ++ t /\ e <= m /\ f e t = some v := by
  obtain ⟨e, t, hs, hf⟩ := bindU_some s _ v h
  have hf' : (match Nat.ble e m with
    | true => f e t
    | false => none) = some v := hf
  cases hb : Nat.ble e m with
  | false =>
    rw [hb] at hf'
    cases hf'
  | true =>
    rw [hb] at hf'
    exact Exists.intro e (Exists.intro t (And.intro hs (And.intro (Nat.le_of_ble_eq_true hb) hf')))

theorem rdI_enc (m : Nat) (s : List Bool) : forall i : Ins, tgt i m -> rdI m (encI i ++ s) = some (some i, s)
  | .push r b, _ => by
    show rdI m (false :: false :: ((unC r ++ [b]) ++ s)) = _
    rw [app_assoc']
    exact bindU_un r (b :: s) _
  | .pop r e z o, ht => by
    show rdI m (false :: true :: ((unC r ++ (unC e ++ (unC z ++ unC o))) ++ s)) = _
    rw [app_assoc', app_assoc', app_assoc']
    refine (bindU_un r _ _).trans ?_
    refine (chkU_un m e _ _ ht.1).trans ?_
    refine (chkU_un m z _ _ ht.2.1).trans ?_
    exact chkU_un m o _ _ ht.2.2
  | .jmp l, ht => by
    show rdI m (true :: false :: (unC l ++ s)) = _
    exact chkU_un m l s _ ht

/-- What one read gives. -/
def RdOk (m : Nat) (s s' : List Bool) : Option Ins -> Prop
  | none => s = true :: true :: s'
  | some i => s = encI i ++ s' /\ tgt i m

theorem rdI_spec (m : Nat) : forall (s s' : List Bool) (oi : Option Ins), rdI m s = some (oi, s') -> RdOk m s s' oi
  | [], _, _, h => by cases h
  | [_], _, _, h => by cases h
  | false :: false :: t, s', oi, h => by
    obtain ⟨k, u, hs, hf⟩ := bindU_some t _ _ h
    cases u with
    | nil => cases hf
    | cons b s2 =>
      cases hf
      refine And.intro ?_ True.intro
      rw [hs]
      show false :: false :: (unC k ++ (b :: s')) = false :: false :: ((unC k ++ [b]) ++ s')
      rw [app_assoc']
      rfl
  | false :: true :: t, s', oi, h => by
    obtain ⟨r, u1, hs1, hf1⟩ := bindU_some t _ _ h
    obtain ⟨e, u2, hs2, he, hf2⟩ := chkU_some m u1 _ _ hf1
    obtain ⟨z, u3, hs3, hz, hf3⟩ := chkU_some m u2 _ _ hf2
    obtain ⟨o, u4, hs4, ho, hf4⟩ := chkU_some m u3 _ _ hf3
    cases hf4
    refine And.intro ?_ (And.intro he (And.intro hz ho))
    rw [hs1, hs2, hs3, hs4]
    show false :: true :: (unC r ++ (unC e ++ (unC z ++ (unC o ++ s')))) =
      false :: true :: ((unC r ++ (unC e ++ (unC z ++ unC o))) ++ s')
    rw [app_assoc', app_assoc', app_assoc']
  | true :: false :: t, s', oi, h => by
    obtain ⟨l, u, hs, hl, hf⟩ := chkU_some m t _ _ h
    cases hf
    refine And.intro ?_ hl
    rw [hs]
    rfl
  | true :: true :: t, s', oi, h => by
    cases h
    rfl

theorem chk_enc (m : Nat) (r : List Bool) : forall (p : List Ins) (k : Nat), TgtB m p -> p.length < k ->
    chk m k (encP p ++ r) = some (p, r)
  | [], 0, _, hk => absurd hk (Nat.not_lt_zero 0)
  | [], _ + 1, _, _ => rfl
  | _ :: _, 0, _, hk => absurd hk (Nat.not_lt_zero _)
  | i :: p, k + 1, ht, hk => by
    show chk m (k + 1) ((encI i ++ encP p) ++ r) = _
    rw [app_assoc']
    show (match rdI m (encI i ++ (encP p ++ r)) with
      | none => none
      | some (none, r) => some ([], r)
      | some (some i, r) => match chk m k r with
        | none => none
        | some (p, r') => some (i :: p, r')) = _
    rw [rdI_enc m _ i (ht 0 i rfl)]
    show (match chk m k (encP p ++ r) with
      | none => none
      | some (p, r') => some (i :: p, r')) = _
    rw [chk_enc m r p k (fun pc j h => ht (pc + 1) j h) (Nat.lt_of_succ_lt_succ hk)]

theorem chk_sound (m : Nat) : forall (k : Nat) (s r : List Bool) (p : List Ins), chk m k s = some (p, r) ->
    s = encP p ++ r /\ TgtB m p
  | 0, _, _, _, h => by cases h
  | k + 1, s, r, p, h => by
    have h' : (match rdI m s with
      | none => none
      | some (none, r) => some ([], r)
      | some (some i, r) => match chk m k r with
        | none => none
        | some (p, r') => some (i :: p, r')) = some (p, r) := h
    cases hr : rdI m s with
    | none =>
      rw [hr] at h'
      cases h'
    | some v =>
      cases v with
      | mk oi r0 =>
      have sp := rdI_spec m s r0 oi hr
      cases oi with
      | none =>
        rw [hr] at h'
        cases h'
        exact And.intro sp (fun pc j hj => by cases hj)
      | some i =>
        rw [hr] at h'
        have h2 : (match chk m k r0 with
          | none => none
          | some (p, r') => some (i :: p, r')) = some (p, r) := h'
        cases hc : chk m k r0 with
        | none =>
          rw [hc] at h2
          cases h2
        | some w =>
          cases w with
          | mk p0 r1 =>
          rw [hc] at h2
          cases h2
          have ih := chk_sound m k r0 r p0 hc
          refine And.intro ?_ ?_
          · rw [sp.1, ih.1]
            show encI i ++ (encP p0 ++ r) = (encI i ++ encP p0) ++ r
            rw [app_assoc']
          · intro pc j hj
            cases pc with
            | zero =>
              cases hj
              exact sp.2
            | succ pc => exact ih.2 pc j hj

end Found.Pnp2380

#print axioms Found.Pnp2380.readU_un
#print axioms Found.Pnp2380.readU_sound
#print axioms Found.Pnp2380.bindU_un
#print axioms Found.Pnp2380.bindU_some
#print axioms Found.Pnp2380.chkU_un
#print axioms Found.Pnp2380.chkU_some
#print axioms Found.Pnp2380.rdI_enc
#print axioms Found.Pnp2380.rdI_spec
#print axioms Found.Pnp2380.chk_enc
#print axioms Found.Pnp2380.chk_sound

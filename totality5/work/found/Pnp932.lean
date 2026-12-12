/-
  T330 piece 932. found/Pnp932 -- the stack machine on bits (route (a)-3, CVP in P_RM, step 3: the
  state of Pnp926 written as four bit strings, and a next-state map nxt that works on those strings
  by bit patterns only, as a register-machine program can).

  mdB writes the mode in two bits, frB a frame in three bits, encK the frame stack, encT a state as
  (mode bits and value, code, frame bits, wire values). rdN, rtN, gpN are the read, return and
  gate-bit steps on bit strings; the input bits are a list xl read by rdW. Whenever the step of
  Pnp926 with inputs rdW xl goes from s to s', nxt maps encT s to encT s' (nxt_ok), and so the
  iterates agree (itN_ok).
    * mdB, frB, encK, encT, rdN, rtN, gpN, nxt, itN; rd_ok, rt_ok, gp_ok, nxt_ok, itN_ok.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp929

namespace Found.Pnp932

open Found.Pnp679 (rdW)
open Found.Pnp760 (decU)
open Found.Pnp926 (Fr Md St retF readF gapF stepF itS)

def mdB : Md -> List Bool
  | .rd => [false, false]
  | .rt => [false, true]
  | .gp => [true, false]
  | .dn => [true, true]

def frB : Fr -> List Bool
  | .ng => [false, false, false]
  | .a1 => [false, false, true]
  | .a2 b => [false, true, b]
  | .o1 => [true, false, false]
  | .o2 b => [true, true, b]
  | .gt => [true, false, true]

def encK : List Fr -> List Bool
  | [] => []
  | f :: k => frB f ++ encK k

abbrev T4 := Prod (List Bool) (Prod (List Bool) (Prod (List Bool) (List Bool)))

def encT (s : St) : T4 := (mdB s.md ++ [s.v], s.c, encK s.k, s.vs)

/-- The read step on bits; a malformed code leaves the state as it is. -/
def rdN (xl : List Bool) (v : Bool) (kb vs : List Bool) : List Bool -> T4
  | [] => ([false, false, v], [], kb, vs)
  | [a] => ([false, false, v], [a], kb, vs)
  | [a, b] => ([false, false, v], [a, b], kb, vs)
  | false :: false :: false :: r => match decU r with
    | none => ([false, false, v], false :: false :: false :: r, kb, vs)
    | some (i, r') => ([false, true, rdW xl i], r', kb, vs)
  | false :: false :: true :: r => match decU r with
    | none => ([false, false, v], false :: false :: true :: r, kb, vs)
    | some (w, r') => ([false, true, rdW vs w], r', kb, vs)
  | false :: true :: b :: r => ([false, true, b], r, kb, vs)
  | true :: false :: false :: r => ([false, false, v], r, [false, false, false] ++ kb, vs)
  | true :: false :: true :: r => ([false, false, v], r, [false, false, true] ++ kb, vs)
  | true :: true :: false :: r => ([false, false, v], r, [true, false, false] ++ kb, vs)
  | true :: true :: true :: r => ([false, false, v], true :: true :: true :: r, kb, vs)

/-- The return step on bits: the top three frame bits decide. -/
def rtN (v : Bool) (c vs : List Bool) : List Bool -> T4
  | [] => ([false, true, v], c, [], vs)
  | [a] => ([false, true, v], c, [a], vs)
  | [a, b] => ([false, true, v], c, [a, b], vs)
  | false :: false :: false :: k => ([false, true, !v], c, k, vs)
  | false :: false :: true :: k => ([false, false, v], c, [false, true, v] ++ k, vs)
  | false :: true :: b :: k => ([false, true, b && v], c, k, vs)
  | true :: false :: false :: k => ([false, false, v], c, [true, true, v] ++ k, vs)
  | true :: true :: b :: k => ([false, true, b || v], c, k, vs)
  | true :: false :: true :: k => ([true, false, v], c, k, vs ++ [v])

def gpN (v : Bool) (kb vs : List Bool) : List Bool -> T4
  | [] => ([true, false, v], [], kb, vs)
  | false :: r => ([true, true, v], r, kb, vs)
  | true :: r => ([false, false, v], r, [true, false, true] ++ kb, vs)

/-- The next state on bits. -/
def nxt (xl : List Bool) (t : T4) : T4 :=
  match t.1 with
  | [false, false, v] => rdN xl v t.2.2.1 t.2.2.2 t.2.1
  | [false, true, v] => rtN v t.2.1 t.2.2.2 t.2.2.1
  | [true, false, v] => gpN v t.2.2.1 t.2.2.2 t.2.1
  | [true, true, _] => t
  | [] => t
  | [_] => t
  | [_, _] => t
  | _ :: _ :: _ :: _ :: _ => t

def itN (xl : List Bool) : Nat -> T4 -> T4
  | 0, t => t
  | n + 1, t => itN xl n (nxt xl t)

theorem rd_ok (xl vs : List Bool) (v : Bool) (k : List Fr) : forall (c : List Bool) (s' : St),
    readF (rdW xl) vs v k c = some s' -> rdN xl v (encK k) vs c = encT s'
  | [], _, h => by cases h
  | [_], _, h => by cases h
  | [_, _], _, h => by cases h
  | false :: false :: false :: r, s', h => by
    have h' : (match decU r with
      | none => none
      | some (i, r') => some (St.mk .rt (rdW xl i) r' k vs)) = some s' := h
    show (match decU r with
      | none => ([false, false, v], false :: false :: false :: r, encK k, vs)
      | some (i, r') => ([false, true, rdW xl i], r', encK k, vs)) = _
    cases e : decU r with
    | none => rw [e] at h'; cases h'
    | some p =>
      rw [e] at h'
      cases h'
      rfl
  | false :: false :: true :: r, s', h => by
    have h' : (match decU r with
      | none => none
      | some (w, r') => some (St.mk .rt (rdW vs w) r' k vs)) = some s' := h
    show (match decU r with
      | none => ([false, false, v], false :: false :: true :: r, encK k, vs)
      | some (w, r') => ([false, true, rdW vs w], r', encK k, vs)) = _
    cases e : decU r with
    | none => rw [e] at h'; cases h'
    | some p =>
      rw [e] at h'
      cases h'
      rfl
  | false :: true :: false :: r, s', h => by
    have h' : some (St.mk .rt false r k vs) = some s' := h
    cases h'; rfl
  | false :: true :: true :: r, s', h => by
    have h' : some (St.mk .rt true r k vs) = some s' := h
    cases h'; rfl
  | true :: false :: false :: r, s', h => by
    have h' : some (St.mk .rd v r (.ng :: k) vs) = some s' := h
    cases h'; rfl
  | true :: false :: true :: r, s', h => by
    have h' : some (St.mk .rd v r (.a1 :: k) vs) = some s' := h
    cases h'; rfl
  | true :: true :: false :: r, s', h => by
    have h' : some (St.mk .rd v r (.o1 :: k) vs) = some s' := h
    cases h'; rfl
  | true :: true :: true :: _, _, h => by cases h

theorem rt_ok (v : Bool) (c vs : List Bool) : forall k : List Fr, rtN v c vs (encK k) = encT (retF v c vs k)
  | [] => rfl
  | .ng :: _ => rfl
  | .a1 :: _ => rfl
  | .a2 false :: _ => rfl
  | .a2 true :: _ => rfl
  | .o1 :: _ => rfl
  | .o2 false :: _ => rfl
  | .o2 true :: _ => rfl
  | .gt :: _ => rfl

theorem gp_ok (v : Bool) (vs : List Bool) (k : List Fr) : forall (c : List Bool) (s' : St),
    gapF v k vs c = some s' -> gpN v (encK k) vs c = encT s'
  | [], _, h => by cases h
  | false :: r, s', h => by
    have h' : some (St.mk .dn v r k vs) = some s' := h
    cases h'; rfl
  | true :: r, s', h => by
    have h' : some (St.mk .rd v r (.gt :: k) vs) = some s' := h
    cases h'; rfl

theorem nxt_ok (xl : List Bool) (s s' : St) (h : stepF (rdW xl) s = some s') : nxt xl (encT s) = encT s' := by
  cases s with
  | mk md v c k vs =>
    cases md with
    | rd =>
      cases v with
      | false => exact rd_ok xl vs false k c s' h
      | true => exact rd_ok xl vs true k c s' h
    | rt =>
      have h' : some (retF v c vs k) = some s' := h
      cases h'
      cases v with
      | false => exact rt_ok false c vs k
      | true => exact rt_ok true c vs k
    | gp =>
      cases v with
      | false => exact gp_ok false vs k c s' h
      | true => exact gp_ok true vs k c s' h
    | dn =>
      have h' : some (St.mk .dn v c k vs) = some s' := h
      cases h'
      cases v with
      | false => rfl
      | true => rfl

theorem itN_ok (xl : List Bool) : forall (n : Nat) (s s' : St), itS (rdW xl) n s = some s' -> itN xl n (encT s) = encT s'
  | 0, s, s', h => by cases h; rfl
  | n + 1, s, s', h => by
    have h' : (match stepF (rdW xl) s with
      | none => none
      | some s1 => itS (rdW xl) n s1) = some s' := h
    cases e : stepF (rdW xl) s with
    | none => rw [e] at h'; cases h'
    | some s1 =>
      rw [e] at h'
      show itN xl n (nxt xl (encT s)) = _
      rw [nxt_ok xl s s1 e]
      exact itN_ok xl n s1 s' h'

end Found.Pnp932

#print axioms Found.Pnp932.rd_ok
#print axioms Found.Pnp932.rt_ok
#print axioms Found.Pnp932.gp_ok
#print axioms Found.Pnp932.nxt_ok
#print axioms Found.Pnp932.itN_ok

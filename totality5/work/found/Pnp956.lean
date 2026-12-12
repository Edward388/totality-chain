/-
  T330 piece 956. found/Pnp956 -- the state of the circuit machine grows slowly (route (a)-3, CVP
  in P_RM, step 11: one step of nxt adds at most 4 bits to the four state strings, so after n steps
  the packed state is at most 8 n bits longer; this bounds the trajectory for the computed loop).

  szT t is the total length of the four strings. decU leaves a shorter rest (decU_len). One step of
  rdN, rtN, gpN and nxt adds at most 4 to szT (rd_sz, rt_sz, gp_sz, nxt_sz), and n steps add at most
  4 n (it_sz). The packed state has length 2 |xl| + 2 szT t + 10 (len_encZ).
    * szT; comb, decU_len, ar, ar1, rd_sz, rt_sz, gp_sz, nxt_sz, it_sz, len_encZ.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp953
import found.Pnp322

namespace Found.Pnp956

open Found.Pnp760 (decU)
open Found.Pnp932 (T4 rdN rtN gpN nxt itN)
open Found.Pnp938 (encZ)

def szT (t : T4) : Nat := t.1.length + t.2.1.length + t.2.2.1.length + t.2.2.2.length

theorem comb (m c k v : List Bool) (t' : T4) (h1 : t'.1.length <= m.length) (h2 : t'.2.1.length <= c.length)
    (h3 : t'.2.2.1.length <= k.length + 3) (h4 : t'.2.2.2.length <= v.length + 1) :
    szT t' <= szT (m, c, k, v) + 4 := by
  have s := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) h4
  have e : m.length + c.length + (k.length + 3) + (v.length + 1) = szT (m, c, k, v) + 4 := by
    show _ = m.length + c.length + k.length + v.length + 4
    lib_nat
  rw [e] at s; exact s

theorem decU_len : forall (r : List Bool) (i : Nat) (r' : List Bool), decU r = some (i, r') -> r'.length <= r.length
  | [], _, _, h => by cases h
  | false :: r, i, r', h => by
    have h' : some (0, r) = some (i, r') := h
    cases h'; exact Nat.le_succ _
  | true :: r, i, r', h => by
    have h' : (match decU r with
      | none => none
      | some (i, r') => some (i + 1, r')) = some (i, r') := h
    cases e : decU r with
    | none => rw [e] at h'; cases h'
    | some p =>
      obtain ⟨j, r''⟩ := p
      rw [e] at h'
      cases h'
      exact Nat.le_succ_of_le (decU_len r j _ e)

theorem ar (a : Nat) : a <= a + 3 := Nat.le_add_right a 3
theorem ar1 (a : Nat) : a <= a + 1 := Nat.le_add_right a 1

theorem rd_sz (xl : List Bool) (v : Bool) (kb vs : List Bool) : forall c : List Bool,
    szT (rdN xl v kb vs c) <= szT ([false, false, v], c, kb, vs) + 4
  | [] => comb _ _ _ _ _ (Nat.le_refl _) (Nat.le_refl _) (ar _) (ar1 _)
  | [_] => comb _ _ _ _ _ (Nat.le_refl _) (Nat.le_refl _) (ar _) (ar1 _)
  | [_, _] => comb _ _ _ _ _ (Nat.le_refl _) (Nat.le_refl _) (ar _) (ar1 _)
  | false :: false :: false :: r => by
    show szT (match decU r with
      | none => ([false, false, v], false :: false :: false :: r, kb, vs)
      | some (i, r') => ([false, true, Found.Pnp679.rdW xl i], r', kb, vs)) <= _
    cases e : decU r with
    | none => exact comb _ _ _ _ _ (Nat.le_refl _) (Nat.le_refl _) (ar _) (ar1 _)
    | some p =>
      obtain ⟨i, r'⟩ := p
      exact comb _ _ _ _ _ (Nat.le_refl _)
        (Nat.le_trans (decU_len r i r' e) (ar _)) (ar _) (ar1 _)
  | false :: false :: true :: r => by
    show szT (match decU r with
      | none => ([false, false, v], false :: false :: true :: r, kb, vs)
      | some (w, r') => ([false, true, Found.Pnp679.rdW vs w], r', kb, vs)) <= _
    cases e : decU r with
    | none => exact comb _ _ _ _ _ (Nat.le_refl _) (Nat.le_refl _) (ar _) (ar1 _)
    | some p =>
      obtain ⟨i, r'⟩ := p
      exact comb _ _ _ _ _ (Nat.le_refl _)
        (Nat.le_trans (decU_len r i r' e) (ar _)) (ar _) (ar1 _)
  | false :: true :: false :: r => comb _ _ _ _ _ (Nat.le_refl _) (ar r.length) (ar _) (ar1 _)
  | false :: true :: true :: r => comb _ _ _ _ _ (Nat.le_refl _) (ar r.length) (ar _) (ar1 _)
  | true :: false :: false :: r => comb _ _ _ _ _ (Nat.le_refl _) (ar r.length) (Nat.le_refl _) (ar1 _)
  | true :: false :: true :: r => comb _ _ _ _ _ (Nat.le_refl _) (ar r.length) (Nat.le_refl _) (ar1 _)
  | true :: true :: false :: r => comb _ _ _ _ _ (Nat.le_refl _) (ar r.length) (Nat.le_refl _) (ar1 _)
  | true :: true :: true :: _ => comb _ _ _ _ _ (Nat.le_refl _) (Nat.le_refl _) (ar _) (ar1 _)

theorem rt_sz (v : Bool) (c vs : List Bool) : forall kb : List Bool,
    szT (rtN v c vs kb) <= szT ([false, true, v], c, kb, vs) + 4
  | [] => comb _ _ _ _ _ (Nat.le_refl _) (Nat.le_refl _) (ar _) (ar1 _)
  | [_] => comb _ _ _ _ _ (Nat.le_refl _) (Nat.le_refl _) (ar _) (ar1 _)
  | [_, _] => comb _ _ _ _ _ (Nat.le_refl _) (Nat.le_refl _) (ar _) (ar1 _)
  | false :: false :: false :: k => comb _ _ _ _ _ (Nat.le_refl _) (Nat.le_refl _) (Nat.le_trans (ar k.length) (ar _)) (ar1 _)
  | false :: false :: true :: k => comb _ _ _ _ _ (Nat.le_refl _) (Nat.le_refl _) (ar _) (ar1 _)
  | false :: true :: false :: k => comb _ _ _ _ _ (Nat.le_refl _) (Nat.le_refl _) (Nat.le_trans (ar k.length) (ar _)) (ar1 _)
  | false :: true :: true :: k => comb _ _ _ _ _ (Nat.le_refl _) (Nat.le_refl _) (Nat.le_trans (ar k.length) (ar _)) (ar1 _)
  | true :: false :: false :: k => comb _ _ _ _ _ (Nat.le_refl _) (Nat.le_refl _) (ar _) (ar1 _)
  | true :: true :: false :: k => comb _ _ _ _ _ (Nat.le_refl _) (Nat.le_refl _) (Nat.le_trans (ar k.length) (ar _)) (ar1 _)
  | true :: true :: true :: k => comb _ _ _ _ _ (Nat.le_refl _) (Nat.le_refl _) (Nat.le_trans (ar k.length) (ar _)) (ar1 _)
  | true :: false :: true :: k => comb _ _ _ _ _ (Nat.le_refl _) (Nat.le_refl _) (Nat.le_trans (ar k.length) (ar _))
      (by show (vs ++ [v]).length <= vs.length + 1
          rw [Found.Pnp763.len_app']; exact Nat.le_refl _)

theorem gp_sz (v : Bool) (kb vs : List Bool) : forall c : List Bool,
    szT (gpN v kb vs c) <= szT ([true, false, v], c, kb, vs) + 4
  | [] => comb _ _ _ _ _ (Nat.le_refl _) (Nat.le_refl _) (ar _) (ar1 _)
  | false :: r => comb _ _ _ _ _ (Nat.le_refl _) (Nat.le_succ r.length) (ar _) (ar1 _)
  | true :: r => comb _ _ _ _ _ (Nat.le_refl _) (Nat.le_succ r.length) (Nat.le_refl _) (ar1 _)

theorem nxt_sz (xl : List Bool) (t : T4) : szT (nxt xl t) <= szT t + 4 := by
  obtain ⟨m, c, kb, vs⟩ := t
  cases m with
  | nil => exact Nat.le_add_right _ _
  | cons a m =>
    cases m with
    | nil => cases a <;> exact Nat.le_add_right _ _
    | cons b m =>
      cases m with
      | nil => cases a <;> cases b <;> exact Nat.le_add_right _ _
      | cons v m =>
        cases m with
        | nil =>
          cases a with
          | false =>
            cases b with
            | false => exact rd_sz xl v kb vs c
            | true => exact rt_sz v c vs kb
          | true =>
            cases b with
            | false => exact gp_sz v kb vs c
            | true => exact Nat.le_add_right _ _
        | cons d m => cases a <;> cases b <;> exact Nat.le_add_right _ _

theorem it_sz (xl : List Bool) : forall (n : Nat) (t : T4), szT (itN xl n t) <= szT t + 4 * n
  | 0, _ => Nat.le_refl _
  | n + 1, t => by
    show szT (itN xl n (nxt xl t)) <= szT t + 4 * (n + 1)
    have s := Nat.le_trans (it_sz xl n (nxt xl t)) (Nat.add_le_add_right (nxt_sz xl t) (4 * n))
    have e : szT t + 4 + 4 * n = szT t + 4 * (n + 1) := by lib_nat
    rw [e] at s; exact s

theorem len_encZ (xl : List Bool) (t : T4) : (encZ xl t).length = xl.length + xl.length + (2 * szT t + 10) := by
  obtain ⟨m, c, kb, vs⟩ := t
  show (Found.Pnp4.enc xl (Found.Pnp4.enc m (Found.Pnp4.enc c (Found.Pnp4.enc kb (Found.Pnp4.enc vs []))))).length = _
  rw [Found.Pnp322.len_enc, Found.Pnp322.len_enc, Found.Pnp322.len_enc, Found.Pnp322.len_enc, Found.Pnp322.len_enc]
  show _ = xl.length + xl.length + (2 * (m.length + c.length + kb.length + vs.length) + 10)
  show xl.length + xl.length + (m.length + m.length + (c.length + c.length + (kb.length + kb.length +
    (vs.length + vs.length + (0 + 2) + 2) + 2) + 2) + 2) = _
  lib_nat

end Found.Pnp956

#print axioms Found.Pnp956.comb
#print axioms Found.Pnp956.decU_len
#print axioms Found.Pnp956.ar
#print axioms Found.Pnp956.ar1
#print axioms Found.Pnp956.rd_sz
#print axioms Found.Pnp956.rt_sz
#print axioms Found.Pnp956.gp_sz
#print axioms Found.Pnp956.nxt_sz
#print axioms Found.Pnp956.it_sz
#print axioms Found.Pnp956.len_encZ

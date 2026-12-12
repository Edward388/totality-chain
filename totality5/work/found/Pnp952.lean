/-
  T330 piece 952. found/Pnp952 -- good records pass the record test (route (a)-2, route R1: when
  the format loop of Pnp951 finds every record good (RecG of Pnp948) and the string has exactly
  T (w + 2) bits, the string is the log string of its decoded log, by fmt_log of Pnp943).

  Lists of the same length with the same bits are equal (bit_ext); the bits of tk L (dp P s) are
  those of s from P on (bitAt_tk, bitAt_dp). A good record t of a string s with at least
  (t + 1)(w + 2) bits is the code encEv w of the record with pc n and output decO2 a b (rec_code),
  so its chunk passes chkC (rec_chk); a string of length T (w + 2) whose T records are good is
  encLog w lg T for its decoded log lg (fmt_good).
    * bit_ext, bitAt_tk, bitAt_dp, ltB_ge, len_chunk, rec_code, rec_chk, fmt_good.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp948
import found.Pnp943
import found.Pnp807
import found.Pnp240
import found.Owf243
import found.Pnp805
import found.Pnp808

namespace Found.Pnp952

open Found.Owf37 (tk dp)
open Found.Pnp774 (bitAt strAt)
open Found.Pnp786 (Ev)
open Found.Pnp795 (uW len_uW encO2 decO2 encEv encLog)
open Found.Pnp796 (bitAt_app_l bitAt_app_r)
open Found.Pnp805 (nthS strAt_nthS)
open Found.Pnp807 (ltB bitAt_uW)
open Found.Pnp808 (ltB_true)
open Found.Pnp943 (decEv chkC chunk chk_enc fmt_log)
open Found.Pnp946 (okP pair_code)
open Found.Pnp948 (RecG)

theorem bit_ext : forall (a b : List Bool), a.length = b.length -> (forall e, e < a.length -> bitAt a e = bitAt b e) ->
    a = b
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => Nat.noConfusion h
  | _ :: _, [], h, _ => Nat.noConfusion h
  | x :: a, y :: b, h, hb => by
    have h0 : some x = some y := hb 0 (Nat.zero_lt_succ _)
    cases h0
    have := bit_ext a b (Nat.succ.inj h) (fun e he => hb (e + 1) (Nat.succ_lt_succ he))
    rw [this]

theorem bitAt_tk : forall (L : Nat) (l : List Bool) (e : Nat), e < L -> bitAt (tk L l) e = bitAt l e
  | 0, _, e, h => absurd h (Nat.not_lt_zero e)
  | _ + 1, [], _, _ => rfl
  | _ + 1, _ :: _, 0, _ => rfl
  | L + 1, _ :: l, e + 1, h => bitAt_tk L l e (Nat.lt_of_succ_lt_succ h)

theorem bitAt_dp : forall (P : Nat) (l : List Bool) (e : Nat), bitAt (dp P l) e = bitAt l (P + e)
  | 0, l, e => by rw [Found.Pnp240.dp0, Nat.zero_add]
  | _ + 1, [], _ => rfl
  | P + 1, b :: l, e => by
    show bitAt (dp P l) e = bitAt (b :: l) (P + 1 + e)
    rw [bitAt_dp P l e, show P + 1 + e = (P + e) + 1 by rw [Nat.add_right_comm]]
    rfl

theorem ltB_ge : forall n e : Nat, ltB (n + e) n = false
  | 0, e => by cases e <;> rfl
  | n + 1, e => by
    rw [show n + 1 + e = (n + e) + 1 by rw [Nat.add_right_comm]]
    exact ltB_ge n e

theorem len_chunk (w t : Nat) (s : List Bool) (hl : (t + 1) * (w + 2) <= s.length) :
    (chunk w t s).length = w + 2 := by
  obtain ⟨r, hr⟩ := Found.Pnp765.le_ex _ _ hl
  have hd : (dp (t * (w + 2)) s).length = (w + 2) + r := by
    apply Found.Owf37.len_dp
    rw [hr, Nat.succ_mul, Nat.add_assoc]
  exact Found.Owf243.tk_len_ge (w + 2) _ (by rw [hd]; exact Nat.le_add_right _ _)

theorem rec_code (xs : List (List Bool)) (k w t : Nat) (s : List Bool) (hs : nthS xs k = some s)
    (hl : (t + 1) * (w + 2) <= s.length) (hG : RecG xs k w t) :
    Exists fun e : Ev => e.pc <= w /\ chunk w t s = encEv w e := by
  obtain ⟨⟨n, m, hnm, ho, hz⟩, ⟨a, b, ha, hb, hok⟩⟩ := hG
  have hn : n <= w := by rw [← hnm]; exact Nat.le_add_right n m
  refine ⟨Ev.mk n (decO2 a b), hn, ?_⟩
  have hE : encEv w (Ev.mk n (decO2 a b)) = uW w n ++ [a, b] := by
    show uW w n ++ encO2 (decO2 a b) = uW w n ++ [a, b]
    rw [pair_code a b hok]
  rw [hE]
  have lc := len_chunk w t s hl
  refine bit_ext _ _ (by rw [lc, Found.Pnp763.len_app', len_uW]; rfl) (fun e he => ?_)
  rw [lc] at he
  have hbit : bitAt (chunk w t s) e = strAt xs k (t * (w + 2) + e) := by
    show bitAt (tk (w + 2) (dp (t * (w + 2)) s)) e = _
    rw [bitAt_tk (w + 2) _ e he, bitAt_dp, strAt_nthS xs k s hs]
  rw [hbit]
  cases Nat.lt_or_ge e w with
  | inl lw =>
    rw [bitAt_app_l _ _ _ (by rw [len_uW]; exact lw), bitAt_uW w n e lw]
    cases Nat.lt_or_ge e n with
    | inl ln => rw [ho e ln, ltB_true e n ln]
    | inr gn =>
      obtain ⟨j, hj⟩ := Found.Pnp765.le_ex _ _ gn
      have jm : j < m := by
        apply Nat.lt_of_add_lt_add_left (n := n)
        rw [← hj, hnm]; exact lw
      rw [hj, ← Nat.add_assoc, hz j jm, ltB_ge]
  | inr gw =>
    obtain ⟨j, hj⟩ := Found.Pnp765.le_ex _ _ gw
    have j2 : j < 2 := by
      apply Nat.lt_of_add_lt_add_left (n := w)
      rw [← hj]; exact he
    have hr := bitAt_app_r (uW w n) [a, b] j
    rw [len_uW] at hr
    rw [hj, hr]
    cases j with
    | zero => exact ha
    | succ j =>
      cases j with
      | zero => rw [← Nat.add_assoc]; exact hb
      | succ j => exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ j2)) (Nat.not_lt_zero j)

theorem rec_chk (xs : List (List Bool)) (k w t : Nat) (s : List Bool) (hs : nthS xs k = some s)
    (hl : (t + 1) * (w + 2) <= s.length) (hG : RecG xs k w t) : chkC w (chunk w t s) = true := by
  obtain ⟨e, he, hc⟩ := rec_code xs k w t s hs hl hG
  rw [hc]; exact chk_enc w e he

theorem fmt_good (xs : List (List Bool)) (k w T : Nat) (s : List Bool) (hs : nthS xs k = some s)
    (hl : s.length = T * (w + 2)) (hG : forall t, t < T -> RecG xs k w t) :
    s = encLog w (fun t => decEv w (chunk w t s)) T :=
  fmt_log w T s hl (fun t ht => rec_chk xs k w t s hs
    (by rw [hl]; exact Nat.mul_le_mul_right _ ht) (hG t ht))

end Found.Pnp952

#print axioms Found.Pnp952.bit_ext
#print axioms Found.Pnp952.bitAt_tk
#print axioms Found.Pnp952.bitAt_dp
#print axioms Found.Pnp952.ltB_ge
#print axioms Found.Pnp952.len_chunk
#print axioms Found.Pnp952.rec_code
#print axioms Found.Pnp952.rec_chk
#print axioms Found.Pnp952.fmt_good

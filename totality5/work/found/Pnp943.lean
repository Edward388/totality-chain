/-
  T330 piece 943. found/Pnp943 -- a certificate string in record form is a log string (route
  (a)-2, route R1: before the record checks, the universal verifier tests that its certificate
  string is cut into T records of w + 2 bits, each the code of its own decoding; then the string is
  exactly encLog w lg T for the decoded log lg, and all later stages may assume the log form).

  decEv w c reads a record: the pc is the number of leading ones among the first w bits, the
  output is decoded from the two bits after them. chkC w c tests that c is the code of decEv w c.
  For a record e with pc at most w, decEv w (encEv w e) = e (dec_enc) and the test passes
  (chk_enc); a passing test gives c = encEv w (decEv w c) (chk_eq). A string of length T (w + 2)
  whose T chunks are codes of lg 0, ..., lg (T - 1) is encLog w lg T (log_of_chunks); so a string
  whose chunks pass the test is the log string of its decoded log (fmt_log).
    * dO, decEv, chkC, chunk; dO_enc, ev_eta, dec_enc, chk_enc, chk_eq, encLog_front, log_of_chunks,
      fmt_log.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp795
import found.Owf2
import found.Owf44
import found.Owf112
import found.Pnp785
import found.Owf140

namespace Found.Pnp943

open Found.Owf1 (beqL)
open Found.Owf2 (beqL_eq beqL_refl)
open Found.Owf37 (tk dp tk_dp)
open Found.Owf44 (tk_app' dp_app')
open Found.Owf112 (dp_dp)
open Found.Pnp763 (len_app')
open Found.Pnp786 (Ev)
open Found.Pnp795 (uW len_uW lead_uW encO2 decO2 encEv len_encEv encLog)

def dO : List Bool -> Option Bool
  | [] => none
  | [_] => none
  | a :: b :: _ => decO2 a b

def decEv (w : Nat) (c : List Bool) : Ev := Ev.mk (Found.Pnp779.lead (tk w c)) (dO (dp w c))

def chkC (w : Nat) (c : List Bool) : Bool := beqL c (encEv w (decEv w c))

def chunk (w t : Nat) (s : List Bool) : List Bool := tk (w + 2) (dp (t * (w + 2)) s)

theorem dO_enc : forall o : Option Bool, dO (encO2 o) = o
  | none => rfl
  | some false => rfl
  | some true => rfl

theorem ev_eta (e : Ev) : Ev.mk e.pc e.out = e := by
  cases e; rfl

theorem dec_enc (w : Nat) (e : Ev) (h : e.pc <= w) : decEv w (encEv w e) = e := by
  show Ev.mk (Found.Pnp779.lead (tk w (uW w e.pc ++ encO2 e.out))) (dO (dp w (uW w e.pc ++ encO2 e.out))) = e
  rw [tk_app' w _ _ (len_uW w e.pc), dp_app' w _ _ (len_uW w e.pc), lead_uW w e.pc h, dO_enc, ev_eta]

theorem chk_enc (w : Nat) (e : Ev) (h : e.pc <= w) : chkC w (encEv w e) = true := by
  show beqL (encEv w e) (encEv w (decEv w (encEv w e))) = true
  rw [dec_enc w e h]; exact beqL_refl _

theorem chk_eq (w : Nat) (c : List Bool) (h : chkC w c = true) : c = encEv w (decEv w c) := beqL_eq _ _ h

theorem encLog_front (w : Nat) : forall (T : Nat) (lg : Nat -> Ev),
    encLog w lg (T + 1) = encEv w (lg 0) ++ encLog w (fun t => lg (t + 1)) T
  | 0, lg => by
    show [] ++ encEv w (lg 0) = encEv w (lg 0) ++ []
    rw [Found.Pnp785.app_nil']; rfl
  | T + 1, lg => by
    show encLog w lg (T + 1) ++ encEv w (lg (T + 1)) =
      encEv w (lg 0) ++ (encLog w (fun t => lg (t + 1)) T ++ encEv w (lg (T + 1)))
    rw [encLog_front w T lg, Found.Owf140.app_assoc']

theorem log_of_chunks (w : Nat) : forall (T : Nat) (lg : Nat -> Ev) (s : List Bool), s.length = T * (w + 2) ->
    (forall t, t < T -> chunk w t s = encEv w (lg t)) -> s = encLog w lg T
  | 0, _, s, hl, _ => by
    cases s with
    | nil => rfl
    | cons a r =>
      have h' : r.length + 1 = 0 * (w + 2) := hl
      rw [Nat.zero_mul] at h'
      exact Nat.noConfusion h'
  | T + 1, lg, s, hl, hc => by
    have h0 : tk (w + 2) s = encEv w (lg 0) := by
      have := hc 0 (Nat.zero_lt_succ T)
      rw [← this]
      show tk (w + 2) s = tk (w + 2) (dp (0 * (w + 2)) s)
      rw [Nat.zero_mul]
      cases s with
      | nil => rfl
      | cons _ _ => rfl
    have hlen : s.length = (w + 2) + T * (w + 2) := by
      rw [hl, Nat.succ_mul, Nat.add_comm]
    have hd : (dp (w + 2) s).length = T * (w + 2) := Found.Owf37.len_dp (w + 2) _ s hlen
    have hr : dp (w + 2) s = encLog w (fun t => lg (t + 1)) T := by
      refine log_of_chunks w T (fun t => lg (t + 1)) (dp (w + 2) s) hd (fun t ht => ?_)
      have := hc (t + 1) (Nat.succ_lt_succ ht)
      rw [← this]
      show tk (w + 2) (dp (t * (w + 2)) (dp (w + 2) s)) = tk (w + 2) (dp ((t + 1) * (w + 2)) s)
      rw [← dp_dp, Nat.succ_mul, Nat.add_comm (t * (w + 2)) (w + 2)]
    rw [encLog_front, ← h0, ← hr, tk_dp]

theorem fmt_log (w T : Nat) (s : List Bool) (hl : s.length = T * (w + 2))
    (hc : forall t, t < T -> chkC w (chunk w t s) = true) :
    s = encLog w (fun t => decEv w (chunk w t s)) T :=
  log_of_chunks w T _ s hl (fun t ht => chk_eq w _ (hc t ht))

end Found.Pnp943

#print axioms Found.Pnp943.dO_enc
#print axioms Found.Pnp943.ev_eta
#print axioms Found.Pnp943.dec_enc
#print axioms Found.Pnp943.chk_enc
#print axioms Found.Pnp943.chk_eq
#print axioms Found.Pnp943.encLog_front
#print axioms Found.Pnp943.log_of_chunks
#print axioms Found.Pnp943.fmt_log

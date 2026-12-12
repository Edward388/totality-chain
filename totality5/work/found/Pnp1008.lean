/-
  T330 piece 1008. found/Pnp1008 -- the checked condition on a log string and soundness for strings
  (route (a)-2, route R1: univ_spec (Pnp1000) checks a condition UC on the string s in the log
  slot; it speaks of the decoded log decL w s; a string made by encLog decodes back to its log at
  every record whose pc is at most w).

  chunk_log: the t-th chunk of encLog w lg T is encEv w (lg t). decL_log: so decL w (encLog w lg T)
  agrees with lg below T where the pc is at most w. UC: the condition of univ_spec. uc_sound: UC
  on the string in the log slot puts the run of P at H after T' steps.
    * UC; chunk_log, decL_log, uc_sound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1006

namespace Found.Pnp1008

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns inthI irun)
open Found.Pnp786 (Ev)
open Found.Pnp793 (RegsLt)
open Found.Pnp795 (encEv encLog len_encEv len_encLog)
open Found.Pnp805 (nthS)
open Found.Pnp817 (wOf)
open Found.Pnp828 (passE)
open Found.Pnp885 (Valid)
open Found.Pnp943 (chunk dec_enc)
open Found.Pnp957 (decL)
open Found.Pnp961 (InP)
open Found.Pnp973 (FmtC)
open Found.Pnp1000 (efP)

theorem chunk_log (w : Nat) (lg : Nat -> Ev) (T t : Nat) (ht : t < T) : chunk w t (encLog w lg T) = encEv w (lg t) := by
  have hl : (t + 1) * (w + 2) <= (encLog w lg T).length := by
    rw [len_encLog]
    exact Nat.mul_le_mul_right _ ht
  refine Found.Pnp952.bit_ext _ _ (by rw [Found.Pnp952.len_chunk w t _ hl, len_encEv]) (fun e he => ?_)
  rw [Found.Pnp952.len_chunk w t _ hl] at he
  show Found.Pnp774.bitAt (Found.Owf37.tk (w + 2) (Found.Owf37.dp (t * (w + 2)) (encLog w lg T))) e = _
  rw [Found.Pnp952.bitAt_tk _ _ e he, Found.Pnp952.bitAt_dp, Found.Pnp796.bitAt_log w lg t e T ht he]

theorem decL_log (w : Nat) (lg : Nat -> Ev) (T t : Nat) (ht : t < T) (hp : (lg t).pc <= w) :
    decL w (encLog w lg T) t = lg t := by
  show Found.Pnp943.decEv w (chunk w t (encLog w lg T)) = lg t
  rw [chunk_log w lg T t ht, dec_enc w (lg t) hp]

def UC (xs xsim : List (List Bool)) (k w T' H K : Nat) (P : List IIns) (s : List Bool) : Prop :=
  (((FmtC xs k w (T' + 1) s /\ forall u, u < T' + 1 -> InP (decL w s) P w u) /\ (decL w s T').pc = H) /\
    ((decL w s 0).pc = 0 /\ Valid (decL w s) P w (T' + 1))) /\
    forall r, r < K -> (passE xsim (fun _ => []) (decL w s) (efP P (decL w s)) r (T' + 1)).2 = true

theorem uc_sound (xs xsim : List (List Bool)) (k w T' H K : Nat) (P : List IIns) (s : List Bool)
    (hH : inthI P H = some (.base (.jmp H))) (hK : RegsLt P K) (hw : w = wOf P (Cfg.mk 0 (fun _ => [])))
    (h : UC xs xsim k w T' H K P s) : (irun xsim P T' (Cfg.mk 0 (fun _ => []))).pc = H :=
  Found.Pnp1003.univ_sound xsim P H K hH hK w hw (decL w s) T' h.1.1.1.2 h.1.1.2 h.1.2.1 h.1.2.2 h.2

end Found.Pnp1008

#print axioms Found.Pnp1008.chunk_log
#print axioms Found.Pnp1008.decL_log
#print axioms Found.Pnp1008.uc_sound

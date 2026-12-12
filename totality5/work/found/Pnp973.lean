/-
  T330 piece 973. found/Pnp973 -- the format stage as a checking stage (route (a)-2, route R1: a
  log string encLog w lg T with every pc at most w has good records and length T (w + 2); with
  Pnp957 and Pnp972 the format stage reaches Fin exactly when the string has T good records, and
  Bad otherwise, which is the form StageSpec of Pnp970).

  log_recG: every record of encLog w lg T is good when the pcs are at most w. dec_pc_le: a
  decoded pc is at most w. FmtC s: the length is T (w + 2) and every record is good. fmt_spec: the
  format stage is a StageSpec from LInv x0 0 with T in K to LInv x0 T with condition FmtC.
    * FmtC; tk_le_n, lead_le', dec_pc_le, out_bit, log_recG, fmt_spec.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp972
import found.Pnp970

namespace Found.Pnp973

open Found.Owf37 (tk)
open Found.Pnp774 (IIns bitAt strAt)
open Found.Pnp786 (Ev)
open Found.Pnp795 (encLog encEv encO2 uW len_uW len_encLog)
open Found.Pnp799 (IRuns)
open Found.Pnp805 (nthS strAt_nthS)
open Found.Pnp808 (ltB_true)
open Found.Pnp810 (trs)
open Found.Pnp811 (strAt_log_pc)
open Found.Pnp946 (okP)
open Found.Pnp948 (RecG Dst)
open Found.Pnp951 (KDst LInv)
open Found.Pnp957 (FmtStageAt decL fmt_stage)
open Found.Pnp970 (StageSpec)

theorem tk_le_n : forall (n : Nat) (l : List Bool), (tk n l).length <= n
  | 0, [] => Nat.le_refl _
  | 0, _ :: _ => Nat.le_refl _
  | _ + 1, [] => Nat.zero_le _
  | n + 1, _ :: l => Nat.succ_le_succ (tk_le_n n l)

theorem lead_le' : forall l : List Bool, Found.Pnp779.lead l <= l.length
  | [] => Nat.le_refl _
  | false :: _ => Nat.zero_le _
  | true :: l => Nat.succ_le_succ (lead_le' l)

theorem dec_pc_le (w : Nat) (c : List Bool) : (Found.Pnp943.decEv w c).pc <= w :=
  Nat.le_trans (lead_le' (tk w c)) (tk_le_n w c)

theorem out_bit (w : Nat) (e : Ev) (j : Nat) : bitAt (encEv w e) (w + j) = bitAt (encO2 e.out) j := by
  have := Found.Pnp796.bitAt_app_r (uW w e.pc) (encO2 e.out) j
  rw [len_uW] at this
  exact this

theorem log_recG (xs : List (List Bool)) (k w : Nat) (lg : Nat -> Ev) (T : Nat) (hk : nthS xs k = some (encLog w lg T))
    (hp : forall t, t < T -> (lg t).pc <= w) : forall t, t < T -> RecG xs k w t := fun t ht => by
  obtain ⟨m, hm⟩ := Found.Pnp765.le_ex _ _ (hp t ht)
  refine ⟨⟨(lg t).pc, m, hm.symm, fun e he => ?_, fun e he => ?_⟩, ?_⟩
  · have hew : e < w := Nat.lt_of_lt_of_le he (hp t ht)
    rw [strAt_log_pc xs k w lg T t e hk ht hew, ltB_true e _ he]
  · have hew : (lg t).pc + e < w := by rw [hm]; exact Nat.add_lt_add_left he _
    rw [Nat.add_assoc, strAt_log_pc xs k w lg T t _ hk ht hew, Found.Pnp952.ltB_ge]
  · have b0 : strAt xs k (t * (w + 2) + w) = bitAt (encO2 (lg t).out) 0 := by
      rw [strAt_nthS xs k _ hk, Found.Pnp796.bitAt_log w lg t w T ht (Nat.lt_succ_of_lt (Nat.lt_succ_self w))]
      exact out_bit w (lg t) 0
    have b1 : strAt xs k (t * (w + 2) + w + 1) = bitAt (encO2 (lg t).out) 1 := by
      rw [Nat.add_assoc, strAt_nthS xs k _ hk, Found.Pnp796.bitAt_log w lg t (w + 1) T ht (Nat.lt_succ_self _)]
      exact out_bit w (lg t) 1
    cases eo : (lg t).out with
    | none =>
      rw [eo] at b0 b1
      exact ⟨false, false, b0, b1, rfl⟩
    | some b =>
      rw [eo] at b0 b1
      exact ⟨true, b, b0, b1, rfl⟩

def FmtC (xs : List (List Bool)) (k w T : Nat) (s : List Bool) : Prop :=
  s.length = T * (w + 2) /\ forall u, u < T -> RecG xs k w u

theorem fmt_spec (xs : List (List Bool)) (q : List IIns) (o K Done k i t W a c Bad Fin w T : Nat)
    (h : FmtStageAt q o K Done k i t W a c Bad Fin) (D : Dst i t W a c) (KD : KDst K i t W a c)
    (s : List Bool) (hs : nthS xs k = some s) (x0 : Nat -> List Bool) :
    StageSpec xs q o Fin Bad (fun x => LInv i t W a c K w x0 0 x /\ x K = trs T) (LInv i t W a c K w x0 T)
      (FmtC xs k w T s) := by
  refine ⟨fun x hx hc => Found.Pnp972.stage_ok xs q o K Done k i t W a c Bad Fin w T h D KD s hs hc.1 hc.2 x0 x hx.1 hx.2,
    fun x hx hn => ?_⟩
  obtain ⟨N, y, hr⟩ := fmt_stage xs q o K Done k i t W a c Bad Fin w T h D KD s hs x0 x hx.1 hx.2
  cases hr with
  | inr hb => exact ⟨N, y, hb⟩
  | inl hf =>
    obtain ⟨_, _, he⟩ := hf
    refine absurd ⟨?_, ?_⟩ hn
    · rw [he]; exact len_encLog w _ T
    · have hk' : nthS xs k = some (encLog w (decL w s) T) := by rw [← he]; exact hs
      exact log_recG xs k w (decL w s) T hk' (fun u _ => dec_pc_le w _)

end Found.Pnp973

#print axioms Found.Pnp973.tk_le_n
#print axioms Found.Pnp973.lead_le'
#print axioms Found.Pnp973.dec_pc_le
#print axioms Found.Pnp973.out_bit
#print axioms Found.Pnp973.log_recG
#print axioms Found.Pnp973.fmt_spec

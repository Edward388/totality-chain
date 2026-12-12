/-
  T330 piece 957. found/Pnp957 -- the format stage (route (a)-2, route R1: the format loop of
  Pnp955 followed by a read at the final position; past the end of the string goes to Fin, a further
  bit to Bad. On every certificate string the stage reaches Fin with the string equal to the log
  string of its decoded log, or it reaches Bad).

  bitAt l p is none exactly at and after the length of l (bitAt_len, bitAt_lt). EndChkAt: at Done
  a read whose past-the-end exit is Fin and whose bit exits are Bad. FmtStageAt: the format loop at o
  and the end check at Done. From LInv x0 0 x with K holding T ones, the stage reaches Fin with
  LInv x0 T and s = encLog w lg T for the decoded log lg (every pc at most w), or it reaches Bad
  (fmt_stage).
    * EndChkAt, FmtStageAt, decL; bitAt_len, bitAt_some, bitAt_lt, len_of_good, fmt_stage.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp955
import found.Pnp952

namespace Found.Pnp957

open Found.Pnp774 (IIns inthI binV strAt bitAt)
open Found.Pnp786 (Ev)
open Found.Pnp795 (encLog)
open Found.Pnp799 (IRuns iruns_seq irun1_rdx)
open Found.Pnp805 (nthS strAt_nthS)
open Found.Pnp810 (trs)
open Found.Pnp943 (decEv chunk)
open Found.Pnp948 (RecG FInv Dst)
open Found.Pnp951 (FmtLoopAt KDst LInv)
open Found.Pnp955 (fmt_any)
open Found.Pnp952 (fmt_good)

theorem bitAt_len : forall (l : List Bool) (e : Nat), bitAt l (l.length + e) = none
  | [], _ => rfl
  | b :: l, e => by
    show bitAt (b :: l) (l.length + 1 + e) = none
    rw [show l.length + 1 + e = (l.length + e) + 1 by rw [Nat.add_right_comm]]
    exact bitAt_len l e

theorem bitAt_some : forall (l : List Bool) (p : Nat) (b : Bool), bitAt l p = some b -> p < l.length
  | [], _, _, h => by cases h
  | _ :: _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: l, p + 1, b, h => Nat.succ_lt_succ (bitAt_some l p b h)

theorem bitAt_lt : forall (l : List Bool) (p : Nat), p < l.length -> Exists fun b => bitAt l p = some b
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | b :: _, 0, _ => ⟨b, rfl⟩
  | _ :: l, p + 1, h => bitAt_lt l p (Nat.lt_of_succ_lt_succ h)

structure EndChkAt (q : List IIns) (o k i Fin Bad : Nat) : Prop where
  rd : inthI q o = some (.rdx k i Fin Bad Bad)

structure FmtStageAt (q : List IIns) (o K Done k i t W a c Bad Fin : Nat) : Prop where
  lp : FmtLoopAt q o K Done k i t W a c Bad
  ec : EndChkAt q Done k i Fin Bad

def decL (w : Nat) (s : List Bool) (t : Nat) : Ev := decEv w (chunk w t s)

theorem len_of_good (xs : List (List Bool)) (k w : Nat) (s : List Bool) (hs : nthS xs k = some s) :
    forall T, (forall u, u < T -> RecG xs k w u) -> T * (w + 2) <= s.length
  | 0, _ => by rw [Nat.zero_mul]; exact Nat.zero_le _
  | T + 1, hG => by
    obtain ⟨_, ⟨_, b, _, hb, _⟩⟩ := hG T (Nat.lt_succ_self T)
    rw [strAt_nthS xs k s hs] at hb
    have := bitAt_some s _ b hb
    rw [Nat.succ_mul]
    exact this

theorem fmt_stage (xs : List (List Bool)) (q : List IIns) (o K Done k i t W a c Bad Fin w T : Nat)
    (h : FmtStageAt q o K Done k i t W a c Bad Fin) (D : Dst i t W a c) (KD : KDst K i t W a c)
    (s : List Bool) (hs : nthS xs k = some s) (x0 x : Nat -> List Bool) (hI : LInv i t W a c K w x0 0 x)
    (hK : x K = trs T) :
    Exists fun N => Exists fun y =>
      (IRuns xs q N o x Fin y /\ LInv i t W a c K w x0 T y /\ s = encLog w (decL w s) T) \/ IRuns xs q N o x Bad y := by
  obtain ⟨N1, y1, hr⟩ := fmt_any xs q o K Done k i t W a c Bad w T h.lp D KD x0 T 0 x (Nat.zero_add T) hI hK
  cases hr with
  | inr hb => exact ⟨N1, y1, Or.inr hb⟩
  | inl hd =>
    obtain ⟨R1, hI1, hG⟩ := hd
    have hG' : forall u, u < T -> RecG xs k w u := fun u hu => hG u (Nat.zero_le u) hu
    have hle := len_of_good xs k w s hs T hG'
    have r2 := irun1_rdx xs q Done k i Fin Bad Bad h.ec.rd y1
    rw [hI1.1.1, strAt_nthS xs k s hs] at r2
    cases Nat.lt_or_ge (T * (w + 2)) s.length with
    | inl lt =>
      obtain ⟨b, hb⟩ := bitAt_lt s _ lt
      rw [hb] at r2
      refine ⟨N1 + 1, y1, Or.inr ?_⟩
      cases b <;> exact iruns_seq xs q _ 1 _ _ _ x y1 y1 R1 r2
    | inr ge =>
      have heq : s.length = T * (w + 2) := Nat.le_antisymm ge hle
      have hn : bitAt s (T * (w + 2)) = none := by
        have := bitAt_len s 0
        rw [Nat.add_zero, heq] at this; exact this
      rw [hn] at r2
      exact ⟨N1 + 1, y1, Or.inl ⟨iruns_seq xs q _ 1 _ _ _ x y1 y1 R1 r2, hI1, fmt_good xs k w T s hs heq hG'⟩⟩

end Found.Pnp957

#print axioms Found.Pnp957.bitAt_len
#print axioms Found.Pnp957.bitAt_some
#print axioms Found.Pnp957.bitAt_lt
#print axioms Found.Pnp957.len_of_good
#print axioms Found.Pnp957.fmt_stage

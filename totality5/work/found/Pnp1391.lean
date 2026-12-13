/-
  T330 piece 1391. found/Pnp1391 -- comparing with 2^s on the tape (route (a)-2, step (viii), PNP_MAP
  note 91 progress 75; the conjuncts low + n1 + g = 2^s and n2 + g3 = 2^s of cntOk, Pnp1382, where s is
  the length of the low field): pwB l m holds when m is |l| zero bits followed by one bit
  (pwB_sound); PowAt q o l m Y Nn pops a bit of l and a false bit of m in turn, and when l is empty
  pops a true bit of m and checks that m is then empty. pow_run: from l holding ll and m holding lm
  it ends at bsel (pwB ll lm) Y Nn within 2 |ll| + 3 steps, keeping the registers other than l, m).

  pwB; pwB_sound, pwB_comp, PowAt, pow_run.
    * pwB; pwB_sound, pow_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1390

namespace Found.Pnp1391

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_pop_nil irun1_pop_cons)
open Found.Pnp70 (bsel)
open Found.Pnp1352 (zB)

def pwB : List Bool -> List Bool -> Bool
  | [], [] => false
  | [], false :: _ => false
  | [], true :: [] => true
  | [], true :: _ :: _ => false
  | _ :: _, [] => false
  | _ :: _, true :: _ => false
  | _ :: l, false :: m => pwB l m

theorem pwB_sound : forall (l m : List Bool), pwB l m = true -> m = zB l.length ++ [true]
  | [], [], h => nomatch h
  | [], false :: _, h => nomatch h
  | [], true :: [], _ => rfl
  | [], true :: _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | _ :: _, true :: _, h => nomatch h
  | _ :: l, false :: m, h => congrArg (List.cons false) (pwB_sound l m h)

theorem pwB_comp : forall (l : List Bool), pwB l (zB l.length ++ [true]) = true
  | [] => rfl
  | _ :: l => pwB_comp l

structure PowAt (q : List IIns) (o l m Y Nn : Nat) : Prop where
  i0 : inthI q o = some (.base (.pop l (o + 1) (o + 2) (o + 2)))
  i1 : inthI q (o + 1) = some (.base (.pop m Nn Nn (o + 3)))
  i2 : inthI q (o + 2) = some (.base (.pop m Nn o Nn))
  i3 : inthI q (o + 3) = some (.base (.pop m Y Nn Nn))

theorem pow_run (xs : List (List Bool)) (q : List IIns) (o l m Y Nn : Nat) (he : PowAt q o l m Y Nn)
    (hml : Nat.beq m l = false) :
    forall (ll lm : List Bool) (x : Nat -> List Bool), x l = ll -> x m = lm ->
      Exists fun N => Exists fun y => N <= 2 * ll.length + 3 /\ IRuns xs q N o x (bsel (pwB ll lm) Y Nn) y /\
        forall i, Nat.beq i l = false -> Nat.beq i m = false -> y i = x i
  | [], [], x, hl, hm => ⟨1 + 1, x, Nat.le_succ_of_le (Nat.le_refl 2),
      iruns_seq xs q 1 1 _ _ _ _ _ _ (irun1_pop_nil xs q o l _ _ _ he.i0 x hl) (irun1_pop_nil xs q (o + 1) m _ _ _ he.i1 x hm),
      fun _ _ _ => rfl⟩
  | [], false :: lm, x, hl, hm => ⟨1 + 1, upd x m lm, Nat.le_succ_of_le (Nat.le_refl 2),
      iruns_seq xs q 1 1 _ _ _ _ _ _ (irun1_pop_nil xs q o l _ _ _ he.i0 x hl)
        (irun1_pop_cons xs q (o + 1) m _ _ _ he.i1 x false lm hm), fun i _ hi => upd_other x m i lm hi⟩
  | [], true :: [], x, hl, hm => by
    have s1 := irun1_pop_cons xs q (o + 1) m _ _ _ he.i1 x true [] hm
    have s2 := irun1_pop_nil xs q (o + 3) m Y Nn Nn he.i3 (upd x m []) (upd_same x m [])
    exact ⟨1 + (1 + 1), upd x m [], Nat.le_refl 3,
      iruns_seq xs q 1 _ _ _ _ _ _ _ (irun1_pop_nil xs q o l _ _ _ he.i0 x hl) (iruns_seq xs q 1 1 _ _ _ _ _ _ s1 s2),
      fun i _ hi => upd_other x m i [] hi⟩
  | [], true :: c :: lm, x, hl, hm => by
    have s1 := irun1_pop_cons xs q (o + 1) m _ _ _ he.i1 x true (c :: lm) hm
    have s2 := irun1_pop_cons xs q (o + 3) m Y Nn Nn he.i3 (upd x m (c :: lm)) c lm (upd_same x m (c :: lm))
    have s2' : IRuns xs q 1 (o + 3) (upd x m (c :: lm)) Nn (upd (upd x m (c :: lm)) m lm) := by cases c <;> exact s2
    exact ⟨1 + (1 + 1), upd (upd x m (c :: lm)) m lm, Nat.le_refl 3,
      iruns_seq xs q 1 _ _ _ _ _ _ _ (irun1_pop_nil xs q o l _ _ _ he.i0 x hl) (iruns_seq xs q 1 1 _ _ _ _ _ _ s1 s2'),
      fun i _ hi => by rw [upd_other _ m i lm hi, upd_other x m i _ hi]⟩
  | b :: ll, [], x, hl, hm => by
    have s1 := irun1_pop_cons xs q o l (o + 1) (o + 2) (o + 2) he.i0 x b ll hl
    have s1' : IRuns xs q 1 o x (o + 2) (upd x l ll) := by cases b <;> exact s1
    have hm1 : upd x l ll m = [] := by rw [upd_other x l m ll hml]; exact hm
    have s2 := irun1_pop_nil xs q (o + 2) m Nn o Nn he.i2 (upd x l ll) hm1
    exact ⟨1 + 1, upd x l ll, Nat.le_trans (Nat.le_succ_of_le (Nat.le_refl 2)) (Nat.le_add_left 3 _), iruns_seq xs q 1 1 _ _ _ _ _ _ s1' s2,
      fun i hi _ => upd_other x l i ll hi⟩
  | b :: ll, true :: lm, x, hl, hm => by
    have s1 := irun1_pop_cons xs q o l (o + 1) (o + 2) (o + 2) he.i0 x b ll hl
    have s1' : IRuns xs q 1 o x (o + 2) (upd x l ll) := by cases b <;> exact s1
    have hm1 : upd x l ll m = true :: lm := by rw [upd_other x l m ll hml]; exact hm
    have s2 := irun1_pop_cons xs q (o + 2) m Nn o Nn he.i2 (upd x l ll) true lm hm1
    exact ⟨1 + 1, upd (upd x l ll) m lm, Nat.le_trans (Nat.le_succ_of_le (Nat.le_refl 2)) (Nat.le_add_left 3 _), iruns_seq xs q 1 1 _ _ _ _ _ _ s1' s2,
      fun i hi hj => by rw [upd_other _ m i lm hj, upd_other x l i ll hi]⟩
  | b :: ll, false :: lm, x, hl, hm => by
    have s1 := irun1_pop_cons xs q o l (o + 1) (o + 2) (o + 2) he.i0 x b ll hl
    have s1' : IRuns xs q 1 o x (o + 2) (upd x l ll) := by cases b <;> exact s1
    have hm1 : upd x l ll m = false :: lm := by rw [upd_other x l m ll hml]; exact hm
    have s2 := irun1_pop_cons xs q (o + 2) m Nn o Nn he.i2 (upd x l ll) false lm hm1
    have hl2 : upd (upd x l ll) m lm l = ll := by rw [upd_other _ m l lm (Found.Pnp1289.hcd' _ _ hml)]; exact upd_same x l ll
    obtain ⟨N, y, bN, R, k⟩ := pow_run xs q o l m Y Nn he hml ll lm _ hl2 (upd_same _ m lm)
    refine ⟨1 + 1 + N, y, ?_, iruns_seq xs q (1 + 1) N _ _ _ _ _ _ (iruns_seq xs q 1 1 _ _ _ _ _ _ s1' s2) R,
      fun i hi hj => by rw [k i hi hj, upd_other _ m i lm hj, upd_other x l i ll hi]⟩
    have e : 2 * (b :: ll).length + 3 = 1 + 1 + (2 * ll.length + 3) := by
      show 2 * (ll.length + 1) + 3 = _; lib_nat
    rw [e]; exact Nat.add_le_add_left bN _

end Found.Pnp1391

#print axioms Found.Pnp1391.pwB_sound
#print axioms Found.Pnp1391.pwB_comp
#print axioms Found.Pnp1391.pow_run

/-
  T330 piece 1397. found/Pnp1397 -- comparing with a list followed by one bit on the tape (route (a)-2,
  step (viii), PNP_MAP note 91 progress 77; the skip fields of skOk0 and skOk1, Pnp1380 - Pnp1381):
  endB dl m holds when m is the single head bit of dl; sufB l m dl when m is l followed by that bit
  (sufB_sound, sufB_comp) and zsB l m dl when m is |l| zero bits followed by it (zsB_sound,
  zsB_comp). SufAt pops l and m together and at the end pops the bit register and the last bit of m;
  ZsAt does the same reading only false bits of m. suf_run / zs_run: they end at bsel (sufB ...) /
  bsel (zsB ...) Y Nn within 2 |l| + 4 steps, keeping every register other than l, m and the bit
  register).

  bitEq, nilB, lastB2, endB, sufB, zsB, EndAt, SufAt, ZsAt; end_sound, sufB_sound, sufB_comp, zsB_sound, zsB_comp, end_run, suf_run, zs_run.
    * sufB, zsB, SufAt, ZsAt; sufB_sound, zsB_sound, suf_run, zs_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1396

namespace Found.Pnp1397

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_pop_nil irun1_pop_cons)
open Found.Pnp70 (bsel)
open Found.Pnp1352 (zB)

def bitEq : Bool -> Bool -> Bool
  | false, false => true
  | false, true => false
  | true, false => false
  | true, true => true

def nilB : List Bool -> Bool
  | [] => true
  | _ :: _ => false

def lastB2 (d : Bool) : List Bool -> Bool
  | [] => false
  | c :: t => bitEq d c && nilB t

def endB : List Bool -> List Bool -> Bool
  | [], _ => false
  | d :: _, m => lastB2 d m

def sufB : List Bool -> List Bool -> List Bool -> Bool
  | [], m, dl => endB dl m
  | false :: _, [], _ => false
  | false :: _, true :: _, _ => false
  | false :: l, false :: m, dl => sufB l m dl
  | true :: _, [], _ => false
  | true :: _, false :: _, _ => false
  | true :: l, true :: m, dl => sufB l m dl

def zsB : List Bool -> List Bool -> List Bool -> Bool
  | [], m, dl => endB dl m
  | _ :: _, [], _ => false
  | _ :: _, true :: _, _ => false
  | _ :: l, false :: m, dl => zsB l m dl

theorem end_sound : forall (d : Bool) (r m : List Bool), endB (d :: r) m = true -> m = [d]
  | _, _, [], h => nomatch h
  | false, _, false :: [], _ => rfl
  | false, _, false :: _ :: _, h => nomatch h
  | false, _, true :: _, h => nomatch h
  | true, _, true :: [], _ => rfl
  | true, _, true :: _ :: _, h => nomatch h
  | true, _, false :: _, h => nomatch h

theorem end_comp : forall (d : Bool) (r : List Bool), endB (d :: r) [d] = true
  | false, _ => rfl
  | true, _ => rfl

theorem sufB_sound (d : Bool) (r : List Bool) : forall (l m : List Bool), sufB l m (d :: r) = true -> m = l ++ [d]
  | [], m, h => end_sound d r m h
  | false :: _, [], h => nomatch h
  | false :: _, true :: _, h => nomatch h
  | false :: l, false :: m, h => congrArg (List.cons false) (sufB_sound d r l m h)
  | true :: _, [], h => nomatch h
  | true :: _, false :: _, h => nomatch h
  | true :: l, true :: m, h => congrArg (List.cons true) (sufB_sound d r l m h)

theorem sufB_comp (d : Bool) (r : List Bool) : forall (l : List Bool), sufB l (l ++ [d]) (d :: r) = true
  | [] => end_comp d r
  | false :: l => sufB_comp d r l
  | true :: l => sufB_comp d r l

theorem zsB_sound (d : Bool) (r : List Bool) : forall (l m : List Bool), zsB l m (d :: r) = true -> m = zB l.length ++ [d]
  | [], m, h => end_sound d r m h
  | _ :: _, [], h => nomatch h
  | _ :: _, true :: _, h => nomatch h
  | _ :: l, false :: m, h => congrArg (List.cons false) (zsB_sound d r l m h)

theorem zsB_comp (d : Bool) (r : List Bool) : forall (l : List Bool), zsB l (zB l.length ++ [d]) (d :: r) = true
  | [] => end_comp d r
  | _ :: l => zsB_comp d r l

/-- The end check: pop the bit register, then the last bit of m, then m must be empty. -/
structure EndAt (q : List IIns) (o c m Y Nn : Nat) : Prop where
  i0 : inthI q o = some (.base (.pop c Nn (o + 1) (o + 2)))
  i1 : inthI q (o + 1) = some (.base (.pop m Nn (o + 3) Nn))
  i2 : inthI q (o + 2) = some (.base (.pop m Nn Nn (o + 3)))
  i3 : inthI q (o + 3) = some (.base (.pop m Y Nn Nn))


theorem end_run (xs : List (List Bool)) (q : List IIns) (o c m Y Nn : Nat) (he : EndAt q o c m Y Nn)
    (hmc : Nat.beq m c = false) (dl lm : List Bool) (x : Nat -> List Bool) (hc : x c = dl) (hm : x m = lm) :
    Exists fun N => Exists fun y => N <= 3 /\ IRuns xs q N o x (bsel (endB dl lm) Y Nn) y /\
      forall i, Nat.beq i c = false -> Nat.beq i m = false -> y i = x i := by
  cases dl with
  | nil => exact ⟨1, x, Nat.le_succ_of_le (Nat.le_succ 1), irun1_pop_nil xs q o c _ _ _ he.i0 x hc, fun _ _ _ => rfl⟩
  | cons d r =>
    have hm1 : upd x c r m = lm := by rw [upd_other x c m r hmc]; exact hm
    have kc : forall i, Nat.beq i c = false -> upd x c r i = x i := fun i hi => upd_other x c i r hi
    cases d with
    | false =>
      have s0 := irun1_pop_cons xs q o c Nn (o + 1) (o + 2) he.i0 x false r hc
      cases lm with
      | nil => exact ⟨1 + 1, upd x c r, Nat.le_succ 2, iruns_seq xs q 1 1 _ _ _ _ _ _ s0
          (irun1_pop_nil xs q (o + 1) m _ _ _ he.i1 _ hm1), fun i hi _ => kc i hi⟩
      | cons b t =>
        cases b with
        | true =>
          have s1 := irun1_pop_cons xs q (o + 1) m Nn (o + 3) Nn he.i1 _ true t hm1
          exact ⟨1 + 1, upd (upd x c r) m t, Nat.le_succ 2, iruns_seq xs q 1 1 _ _ _ _ _ _ s0 s1,
            fun i hi hj => by rw [upd_other _ m i t hj, kc i hi]⟩
        | false =>
          have s1 := irun1_pop_cons xs q (o + 1) m Nn (o + 3) Nn he.i1 _ false t hm1
          cases t with
          | nil =>
            have s2 := irun1_pop_nil xs q (o + 3) m Y Nn Nn he.i3 _ (upd_same (upd x c r) m [])
            exact ⟨1 + (1 + 1), upd (upd x c r) m [], Nat.le_refl 3,
              iruns_seq xs q 1 _ _ _ _ _ _ _ s0 (iruns_seq xs q 1 1 _ _ _ _ _ _ s1 s2),
              fun i hi hj => by rw [upd_other _ m i [] hj, kc i hi]⟩
          | cons e t =>
            have s2 := irun1_pop_cons xs q (o + 3) m Y Nn Nn he.i3 _ e t (upd_same (upd x c r) m (e :: t))
            have s2' : IRuns xs q 1 (o + 3) (upd (upd x c r) m (e :: t)) Nn (upd (upd (upd x c r) m (e :: t)) m t) := by
              cases e <;> exact s2
            exact ⟨1 + (1 + 1), _, Nat.le_refl 3,
              iruns_seq xs q 1 _ _ _ _ _ _ _ s0 (iruns_seq xs q 1 1 _ _ _ _ _ _ s1 s2'),
              fun i hi hj => by rw [upd_other _ m i t hj, upd_other _ m i _ hj, kc i hi]⟩
    | true =>
      have s0 := irun1_pop_cons xs q o c Nn (o + 1) (o + 2) he.i0 x true r hc
      cases lm with
      | nil => exact ⟨1 + 1, upd x c r, Nat.le_succ 2, iruns_seq xs q 1 1 _ _ _ _ _ _ s0
          (irun1_pop_nil xs q (o + 2) m _ _ _ he.i2 _ hm1), fun i hi _ => kc i hi⟩
      | cons b t =>
        cases b with
        | false =>
          have s1 := irun1_pop_cons xs q (o + 2) m Nn Nn (o + 3) he.i2 _ false t hm1
          exact ⟨1 + 1, upd (upd x c r) m t, Nat.le_succ 2, iruns_seq xs q 1 1 _ _ _ _ _ _ s0 s1,
            fun i hi hj => by rw [upd_other _ m i t hj, kc i hi]⟩
        | true =>
          have s1 := irun1_pop_cons xs q (o + 2) m Nn Nn (o + 3) he.i2 _ true t hm1
          cases t with
          | nil =>
            have s2 := irun1_pop_nil xs q (o + 3) m Y Nn Nn he.i3 _ (upd_same (upd x c r) m [])
            exact ⟨1 + (1 + 1), upd (upd x c r) m [], Nat.le_refl 3,
              iruns_seq xs q 1 _ _ _ _ _ _ _ s0 (iruns_seq xs q 1 1 _ _ _ _ _ _ s1 s2),
              fun i hi hj => by rw [upd_other _ m i [] hj, kc i hi]⟩
          | cons e t =>
            have s2 := irun1_pop_cons xs q (o + 3) m Y Nn Nn he.i3 _ e t (upd_same (upd x c r) m (e :: t))
            have s2' : IRuns xs q 1 (o + 3) (upd (upd x c r) m (e :: t)) Nn (upd (upd (upd x c r) m (e :: t)) m t) := by
              cases e <;> exact s2
            exact ⟨1 + (1 + 1), _, Nat.le_refl 3,
              iruns_seq xs q 1 _ _ _ _ _ _ _ s0 (iruns_seq xs q 1 1 _ _ _ _ _ _ s1 s2'),
              fun i hi hj => by rw [upd_other _ m i t hj, upd_other _ m i _ hj, kc i hi]⟩

structure SufAt (q : List IIns) (o l m c Y Nn : Nat) : Prop where
  i0 : inthI q o = some (.base (.pop l (o + 3) (o + 1) (o + 2)))
  i1 : inthI q (o + 1) = some (.base (.pop m Nn o Nn))
  i2 : inthI q (o + 2) = some (.base (.pop m Nn Nn o))
  en : EndAt q (o + 3) c m Y Nn

structure ZsAt (q : List IIns) (o l m c Y Nn : Nat) : Prop where
  i0 : inthI q o = some (.base (.pop l (o + 2) (o + 1) (o + 1)))
  i1 : inthI q (o + 1) = some (.base (.pop m Nn o Nn))
  en : EndAt q (o + 2) c m Y Nn


theorem suf_run (xs : List (List Bool)) (q : List IIns) (o l m c Y Nn : Nat) (he : SufAt q o l m c Y Nn)
    (hml : Nat.beq m l = false) (hcl : Nat.beq c l = false) (hcm : Nat.beq c m = false) (dl : List Bool) :
    forall (ll lm : List Bool) (x : Nat -> List Bool), x l = ll -> x m = lm -> x c = dl ->
      Exists fun N => Exists fun y => N <= 2 * ll.length + 4 /\ IRuns xs q N o x (bsel (sufB ll lm dl) Y Nn) y /\
        forall i, Nat.beq i l = false -> Nat.beq i m = false -> Nat.beq i c = false -> y i = x i
  | [], lm, x, hl, hm, hc => by
    have s0 := irun1_pop_nil xs q o l (o + 3) (o + 1) (o + 2) he.i0 x hl
    obtain ⟨N, y, bN, R, k⟩ := end_run xs q (o + 3) c m Y Nn he.en (Found.Pnp1289.hcd' _ _ hcm) dl lm x hc hm
    exact ⟨1 + N, y, Nat.le_trans (Nat.add_le_add_left bN 1) (Nat.le_of_ble_eq_true rfl),
      iruns_seq xs q 1 N _ _ _ _ _ _ s0 R, fun i _ hj hk => k i hk hj⟩
  | b :: ll, lm, x, hl, hm, hc => by
    have hm1 : upd x l ll m = lm := by rw [upd_other x l m ll hml]; exact hm
    have hc1 : upd x l ll c = dl := by rw [upd_other x l c ll hcl]; exact hc
    have kl : forall i, Nat.beq i l = false -> upd x l ll i = x i := fun i hi => upd_other x l i ll hi
    have big : forall N, N <= 2 * ll.length + 4 -> 1 + 1 + N <= 2 * (b :: ll).length + 4 := fun N h => by
      have e : 2 * (b :: ll).length + 4 = 1 + 1 + (2 * ll.length + 4) := by show 2 * (ll.length + 1) + 4 = _; lib_nat
      rw [e]; exact Nat.add_le_add_left h _
    have small : 1 + 1 <= 2 * (b :: ll).length + 4 := Nat.le_trans (Nat.le_of_ble_eq_true rfl) (Nat.le_add_left 4 _)
    cases b with
    | false =>
      have s0 := irun1_pop_cons xs q o l (o + 3) (o + 1) (o + 2) he.i0 x false ll hl
      cases lm with
      | nil => exact ⟨1 + 1, upd x l ll, small, iruns_seq xs q 1 1 _ _ _ _ _ _ s0
          (irun1_pop_nil xs q (o + 1) m _ _ _ he.i1 _ hm1), fun i hi _ _ => kl i hi⟩
      | cons e t =>
        cases e with
        | true =>
          have s1 := irun1_pop_cons xs q (o + 1) m Nn o Nn he.i1 _ true t hm1
          exact ⟨1 + 1, _, small, iruns_seq xs q 1 1 _ _ _ _ _ _ s0 s1,
            fun i hi hj _ => by rw [upd_other _ m i t hj, kl i hi]⟩
        | false =>
          have s1 := irun1_pop_cons xs q (o + 1) m Nn o Nn he.i1 _ false t hm1
          have hl2 : upd (upd x l ll) m t l = ll := by rw [upd_other _ m l t (Found.Pnp1289.hcd' _ _ hml)]; exact upd_same x l ll
          have hc2 : upd (upd x l ll) m t c = dl := by rw [upd_other _ m c t hcm]; exact hc1
          obtain ⟨N, y, bN, R, k⟩ := suf_run xs q o l m c Y Nn he hml hcl hcm dl ll t _ hl2 (upd_same _ m t) hc2
          exact ⟨1 + 1 + N, y, big N bN, iruns_seq xs q (1 + 1) N _ _ _ _ _ _ (iruns_seq xs q 1 1 _ _ _ _ _ _ s0 s1) R,
            fun i hi hj hk => by rw [k i hi hj hk, upd_other _ m i t hj, kl i hi]⟩
    | true =>
      have s0 := irun1_pop_cons xs q o l (o + 3) (o + 1) (o + 2) he.i0 x true ll hl
      cases lm with
      | nil => exact ⟨1 + 1, upd x l ll, small, iruns_seq xs q 1 1 _ _ _ _ _ _ s0
          (irun1_pop_nil xs q (o + 2) m _ _ _ he.i2 _ hm1), fun i hi _ _ => kl i hi⟩
      | cons e t =>
        cases e with
        | false =>
          have s1 := irun1_pop_cons xs q (o + 2) m Nn Nn o he.i2 _ false t hm1
          exact ⟨1 + 1, _, small, iruns_seq xs q 1 1 _ _ _ _ _ _ s0 s1,
            fun i hi hj _ => by rw [upd_other _ m i t hj, kl i hi]⟩
        | true =>
          have s1 := irun1_pop_cons xs q (o + 2) m Nn Nn o he.i2 _ true t hm1
          have hl2 : upd (upd x l ll) m t l = ll := by rw [upd_other _ m l t (Found.Pnp1289.hcd' _ _ hml)]; exact upd_same x l ll
          have hc2 : upd (upd x l ll) m t c = dl := by rw [upd_other _ m c t hcm]; exact hc1
          obtain ⟨N, y, bN, R, k⟩ := suf_run xs q o l m c Y Nn he hml hcl hcm dl ll t _ hl2 (upd_same _ m t) hc2
          exact ⟨1 + 1 + N, y, big N bN, iruns_seq xs q (1 + 1) N _ _ _ _ _ _ (iruns_seq xs q 1 1 _ _ _ _ _ _ s0 s1) R,
            fun i hi hj hk => by rw [k i hi hj hk, upd_other _ m i t hj, kl i hi]⟩

theorem zs_run (xs : List (List Bool)) (q : List IIns) (o l m c Y Nn : Nat) (he : ZsAt q o l m c Y Nn)
    (hml : Nat.beq m l = false) (hcl : Nat.beq c l = false) (hcm : Nat.beq c m = false) (dl : List Bool) :
    forall (ll lm : List Bool) (x : Nat -> List Bool), x l = ll -> x m = lm -> x c = dl ->
      Exists fun N => Exists fun y => N <= 2 * ll.length + 4 /\ IRuns xs q N o x (bsel (zsB ll lm dl) Y Nn) y /\
        forall i, Nat.beq i l = false -> Nat.beq i m = false -> Nat.beq i c = false -> y i = x i
  | [], lm, x, hl, hm, hc => by
    have s0 := irun1_pop_nil xs q o l (o + 2) (o + 1) (o + 1) he.i0 x hl
    obtain ⟨N, y, bN, R, k⟩ := end_run xs q (o + 2) c m Y Nn he.en (Found.Pnp1289.hcd' _ _ hcm) dl lm x hc hm
    exact ⟨1 + N, y, Nat.le_trans (Nat.add_le_add_left bN 1) (Nat.le_of_ble_eq_true rfl),
      iruns_seq xs q 1 N _ _ _ _ _ _ s0 R, fun i _ hj hk => k i hk hj⟩
  | b :: ll, lm, x, hl, hm, hc => by
    have hm1 : upd x l ll m = lm := by rw [upd_other x l m ll hml]; exact hm
    have hc1 : upd x l ll c = dl := by rw [upd_other x l c ll hcl]; exact hc
    have kl : forall i, Nat.beq i l = false -> upd x l ll i = x i := fun i hi => upd_other x l i ll hi
    have big : forall N, N <= 2 * ll.length + 4 -> 1 + 1 + N <= 2 * (b :: ll).length + 4 := fun N h => by
      have e : 2 * (b :: ll).length + 4 = 1 + 1 + (2 * ll.length + 4) := by show 2 * (ll.length + 1) + 4 = _; lib_nat
      rw [e]; exact Nat.add_le_add_left h _
    have small : 1 + 1 <= 2 * (b :: ll).length + 4 := Nat.le_trans (Nat.le_of_ble_eq_true rfl) (Nat.le_add_left 4 _)
    have s0 := irun1_pop_cons xs q o l (o + 2) (o + 1) (o + 1) he.i0 x b ll hl
    have s0' : IRuns xs q 1 o x (o + 1) (upd x l ll) := by cases b <;> exact s0
    cases lm with
    | nil => exact ⟨1 + 1, upd x l ll, small, iruns_seq xs q 1 1 _ _ _ _ _ _ s0'
        (irun1_pop_nil xs q (o + 1) m _ _ _ he.i1 _ hm1), fun i hi _ _ => kl i hi⟩
    | cons e t =>
      cases e with
      | true =>
        have s1 := irun1_pop_cons xs q (o + 1) m Nn o Nn he.i1 _ true t hm1
        exact ⟨1 + 1, _, small, iruns_seq xs q 1 1 _ _ _ _ _ _ s0' s1,
          fun i hi hj _ => by rw [upd_other _ m i t hj, kl i hi]⟩
      | false =>
        have s1 := irun1_pop_cons xs q (o + 1) m Nn o Nn he.i1 _ false t hm1
        have hl2 : upd (upd x l ll) m t l = ll := by rw [upd_other _ m l t (Found.Pnp1289.hcd' _ _ hml)]; exact upd_same x l ll
        have hc2 : upd (upd x l ll) m t c = dl := by rw [upd_other _ m c t hcm]; exact hc1
        obtain ⟨N, y, bN, R, k⟩ := zs_run xs q o l m c Y Nn he hml hcl hcm dl ll t _ hl2 (upd_same _ m t) hc2
        exact ⟨1 + 1 + N, y, big N bN, iruns_seq xs q (1 + 1) N _ _ _ _ _ _ (iruns_seq xs q 1 1 _ _ _ _ _ _ s0' s1) R,
          fun i hi hj hk => by rw [k i hi hj hk, upd_other _ m i t hj, kl i hi]⟩

end Found.Pnp1397

#print axioms Found.Pnp1397.end_sound
#print axioms Found.Pnp1397.end_comp
#print axioms Found.Pnp1397.sufB_sound
#print axioms Found.Pnp1397.sufB_comp
#print axioms Found.Pnp1397.zsB_sound
#print axioms Found.Pnp1397.zsB_comp
#print axioms Found.Pnp1397.end_run
#print axioms Found.Pnp1397.suf_run
#print axioms Found.Pnp1397.zs_run

/-
  T330 piece 1403. found/Pnp1403 -- comparisons with zero bits allowed at the top (route (a)-2, step
  (viii), PNP_MAP note 91 progress 79): the versions of Pnp1397 and Pnp1391 for fields read in a fixed
  width. endzB dl m holds when m is the head bit of dl followed by zero bits; sufzB l m dl when m is l,
  that bit and zero bits; zszB l m dl when m is |l| zero bits, that bit and zero bits; pwzB l m when m
  is |l| zero bits, a one bit and zero bits. The soundness lemmas give the values (binV m =
  binV (l ++ [d]), binV (zB |l| ++ [d]), 2^|l|). EndZAt, SufZAt, ZsZAt, PowZAt are EndAt, SufAt, ZsAt,
  PowAt with the last test replaced by draining zero bits (zero_run, Pnp1354); endz_run, sufz_run,
  zsz_run, powz_run end at the yes label exactly when the comparison holds).

  lastZ, endzB, sufzB, zszB, pwzB, EndZAt, SufZAt, ZsZAt, PowZAt; andT', bit_eq, lastZ_sound, cons_val, sufz_sound, zsz_sound, pwz_sound, endz_run,
    sufz_run, zsz_run, powz_run.
    * sufzB, zszB, pwzB, SufZAt, ZsZAt, PowZAt; sufz_sound, zsz_sound, pwz_sound, sufz_run, zsz_run, powz_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1402

namespace Found.Pnp1403

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_pop_nil irun1_pop_cons)
open Found.Pnp70 (bsel)
open Found.Pnp1352 (zB)
open Found.Pnp1354 (allF zero_run)
open Found.Pnp1397 (bitEq)

def lastZ (d : Bool) : List Bool -> Bool
  | [] => false
  | c :: t => bitEq d c && allF t

def endzB : List Bool -> List Bool -> Bool
  | [], _ => false
  | d :: _, m => lastZ d m

def sufzB : List Bool -> List Bool -> List Bool -> Bool
  | [], m, dl => endzB dl m
  | false :: _, [], _ => false
  | false :: _, true :: _, _ => false
  | false :: l, false :: m, dl => sufzB l m dl
  | true :: _, [], _ => false
  | true :: _, false :: _, _ => false
  | true :: l, true :: m, dl => sufzB l m dl

def zszB : List Bool -> List Bool -> List Bool -> Bool
  | [], m, dl => endzB dl m
  | _ :: _, [], _ => false
  | _ :: _, true :: _, _ => false
  | _ :: l, false :: m, dl => zszB l m dl

def pwzB : List Bool -> List Bool -> Bool
  | [], m => lastZ true m
  | _ :: _, [] => false
  | _ :: _, true :: _ => false
  | _ :: l, false :: m => pwzB l m

theorem andT' : forall (a b : Bool), (a && b) = true -> a = true /\ b = true
  | true, true, _ => ⟨rfl, rfl⟩
  | true, false, h => nomatch h
  | false, _, h => nomatch h

theorem bit_eq : forall (d c : Bool), bitEq d c = true -> c = d
  | false, false, _ => rfl
  | true, true, _ => rfl
  | false, true, h => nomatch h
  | true, false, h => nomatch h

theorem lastZ_sound (d : Bool) : forall (m : List Bool), lastZ d m = true -> binV m = binV [d]
  | [], h => nomatch h
  | c :: t, h => by
    have a := andT' _ _ h
    rw [bit_eq d c a.1]
    cases d with
    | false => show 2 * binV t = 2 * 0; rw [Found.Pnp1356.allF_val t a.2]
    | true => show 2 * binV t + 1 = 2 * 0 + 1; rw [Found.Pnp1356.allF_val t a.2]

theorem cons_val (b : Bool) (l m : List Bool) (h : binV l = binV m) : binV (b :: l) = binV (b :: m) := by
  cases b with
  | false => show 2 * binV l = 2 * binV m; rw [h]
  | true => show 2 * binV l + 1 = 2 * binV m + 1; rw [h]

theorem sufz_sound (d : Bool) (r : List Bool) : forall (l m : List Bool), sufzB l m (d :: r) = true -> binV m = binV (l ++ [d])
  | [], m, h => lastZ_sound d m h
  | false :: _, [], h => nomatch h
  | false :: _, true :: _, h => nomatch h
  | false :: l, false :: m, h => cons_val false m (l ++ [d]) (sufz_sound d r l m h)
  | true :: _, [], h => nomatch h
  | true :: _, false :: _, h => nomatch h
  | true :: l, true :: m, h => cons_val true m (l ++ [d]) (sufz_sound d r l m h)

theorem zsz_sound (d : Bool) (r : List Bool) : forall (l m : List Bool), zszB l m (d :: r) = true ->
    binV m = binV (zB l.length ++ [d])
  | [], m, h => lastZ_sound d m h
  | _ :: _, [], h => nomatch h
  | _ :: _, true :: _, h => nomatch h
  | _ :: l, false :: m, h => cons_val false m _ (zsz_sound d r l m h)

theorem pwz_sound : forall (l m : List Bool), pwzB l m = true -> binV m = binV (zB l.length ++ [true])
  | [], m, h => lastZ_sound true m h
  | _ :: _, [], h => nomatch h
  | _ :: _, true :: _, h => nomatch h
  | _ :: l, false :: m, h => cons_val false m _ (pwz_sound l m h)

structure EndZAt (q : List IIns) (o c m Y Nn : Nat) : Prop where
  i0 : inthI q o = some (.base (.pop c Nn (o + 1) (o + 2)))
  i1 : inthI q (o + 1) = some (.base (.pop m Nn (o + 3) Nn))
  i2 : inthI q (o + 2) = some (.base (.pop m Nn Nn (o + 3)))
  i3 : inthI q (o + 3) = some (.base (.pop m Y (o + 3) Nn))

theorem endz_run (xs : List (List Bool)) (q : List IIns) (o c m Y Nn : Nat) (he : EndZAt q o c m Y Nn)
    (hmc : Nat.beq m c = false) (dl lm : List Bool) (x : Nat -> List Bool) (hc : x c = dl) (hm : x m = lm) :
    Exists fun N => Exists fun y => N <= lm.length + 3 /\ IRuns xs q N o x (bsel (endzB dl lm) Y Nn) y /\
      forall i, Nat.beq i c = false -> Nat.beq i m = false -> y i = x i := by
  have two : forall (A : Nat), 1 + 1 <= A + 3 := fun A => Nat.le_trans (Nat.le_of_ble_eq_true rfl) (Nat.le_add_left 3 A)
  cases dl with
  | nil => exact ⟨1, x, Nat.le_trans (Nat.le_of_ble_eq_true rfl) (Nat.le_add_left 3 _), irun1_pop_nil xs q o c _ _ _ he.i0 x hc, fun _ _ _ => rfl⟩
  | cons d r =>
    have hm1 : upd x c r m = lm := by rw [upd_other x c m r hmc]; exact hm
    have kc : forall i, Nat.beq i c = false -> upd x c r i = x i := fun i hi => upd_other x c i r hi
    have fin : forall (e : Bool) (t : List Bool) (s1 : IRuns xs q (1 + 1) o x (o + 3) (upd (upd x c r) m t)),
        bitEq d e = true -> Exists fun N => Exists fun y => N <= (e :: t).length + 3 /\
          IRuns xs q N o x (bsel (allF t) Y Nn) y /\ forall i, Nat.beq i c = false -> Nat.beq i m = false -> y i = x i :=
      fun e t s1 _ => by
        obtain ⟨N, y, bN, R, _, k⟩ := zero_run xs q (o + 3) m Y Nn he.i3 t _ (upd_same (upd x c r) m t)
        refine ⟨1 + 1 + N, y, ?_, iruns_seq xs q _ _ _ _ _ _ _ _ s1 R, fun i hi hj => by rw [k i hj, upd_other _ m i t hj, kc i hi]⟩
        show 1 + 1 + N <= t.length + 1 + 3
        have e' : t.length + 1 + 3 = 1 + 1 + (t.length + 1) + 1 := by lib_nat
        rw [e']; exact Nat.le_trans (Nat.add_le_add_left bN _) (Nat.le_add_right _ 1)
    cases d with
    | false =>
      have s0 := irun1_pop_cons xs q o c Nn (o + 1) (o + 2) he.i0 x false r hc
      cases lm with
      | nil => exact ⟨1 + 1, upd x c r, two _, iruns_seq xs q 1 1 _ _ _ _ _ _ s0
          (irun1_pop_nil xs q (o + 1) m _ _ _ he.i1 _ hm1), fun i hi _ => kc i hi⟩
      | cons b t =>
        cases b with
        | true =>
          have s1 := irun1_pop_cons xs q (o + 1) m Nn (o + 3) Nn he.i1 _ true t hm1
          exact ⟨1 + 1, upd (upd x c r) m t, two _, iruns_seq xs q 1 1 _ _ _ _ _ _ s0 s1,
            fun i hi hj => by rw [upd_other _ m i t hj, kc i hi]⟩
        | false =>
          exact fin false t (iruns_seq xs q 1 1 _ _ _ _ _ _ s0 (irun1_pop_cons xs q (o + 1) m Nn (o + 3) Nn he.i1 _ false t hm1)) rfl
    | true =>
      have s0 := irun1_pop_cons xs q o c Nn (o + 1) (o + 2) he.i0 x true r hc
      cases lm with
      | nil => exact ⟨1 + 1, upd x c r, two _, iruns_seq xs q 1 1 _ _ _ _ _ _ s0
          (irun1_pop_nil xs q (o + 2) m _ _ _ he.i2 _ hm1), fun i hi _ => kc i hi⟩
      | cons b t =>
        cases b with
        | false =>
          have s1 := irun1_pop_cons xs q (o + 2) m Nn Nn (o + 3) he.i2 _ false t hm1
          exact ⟨1 + 1, upd (upd x c r) m t, two _, iruns_seq xs q 1 1 _ _ _ _ _ _ s0 s1,
            fun i hi hj => by rw [upd_other _ m i t hj, kc i hi]⟩
        | true =>
          exact fin true t (iruns_seq xs q 1 1 _ _ _ _ _ _ s0 (irun1_pop_cons xs q (o + 2) m Nn Nn (o + 3) he.i2 _ true t hm1)) rfl

structure SufZAt (q : List IIns) (o l m c Y Nn : Nat) : Prop where
  i0 : inthI q o = some (.base (.pop l (o + 3) (o + 1) (o + 2)))
  i1 : inthI q (o + 1) = some (.base (.pop m Nn o Nn))
  i2 : inthI q (o + 2) = some (.base (.pop m Nn Nn o))
  en : EndZAt q (o + 3) c m Y Nn

structure ZsZAt (q : List IIns) (o l m c Y Nn : Nat) : Prop where
  i0 : inthI q o = some (.base (.pop l (o + 2) (o + 1) (o + 1)))
  i1 : inthI q (o + 1) = some (.base (.pop m Nn o Nn))
  en : EndZAt q (o + 2) c m Y Nn


theorem sufz_run (xs : List (List Bool)) (q : List IIns) (o l m c Y Nn : Nat) (he : SufZAt q o l m c Y Nn)
    (hml : Nat.beq m l = false) (hcl : Nat.beq c l = false) (hcm : Nat.beq c m = false) (dl : List Bool) :
    forall (ll lm : List Bool) (x : Nat -> List Bool), x l = ll -> x m = lm -> x c = dl ->
      Exists fun N => Exists fun y => N <= 2 * ll.length + lm.length + 4 /\ IRuns xs q N o x (bsel (sufzB ll lm dl) Y Nn) y /\
        forall i, Nat.beq i l = false -> Nat.beq i m = false -> Nat.beq i c = false -> y i = x i
  | [], lm, x, hl, hm, hc => by
    have s0 := irun1_pop_nil xs q o l (o + 3) (o + 1) (o + 2) he.i0 x hl
    obtain ⟨N, y, bN, R, k⟩ := endz_run xs q (o + 3) c m Y Nn he.en (Found.Pnp1289.hcd' _ _ hcm) dl lm x hc hm
    exact ⟨1 + N, y, Nat.le_trans (Nat.add_le_add_left bN 1) (Nat.le_of_eq (by show 1 + (lm.length + 3) = 2 * 0 + lm.length + 4; lib_nat)),
      iruns_seq xs q 1 N _ _ _ _ _ _ s0 R, fun i _ hj hk => k i hk hj⟩
  | b :: ll, lm, x, hl, hm, hc => by
    have hm1 : upd x l ll m = lm := by rw [upd_other x l m ll hml]; exact hm
    have hc1 : upd x l ll c = dl := by rw [upd_other x l c ll hcl]; exact hc
    have kl : forall i, Nat.beq i l = false -> upd x l ll i = x i := fun i hi => upd_other x l i ll hi
    have big : forall (e : Bool) (t : List Bool) N, N <= 2 * ll.length + t.length + 4 ->
        1 + 1 + N <= 2 * (b :: ll).length + (e :: t).length + 4 := fun e t N h => by
      have e' : 2 * (b :: ll).length + (e :: t).length + 4 = 1 + 1 + (2 * ll.length + t.length + 4) + 1 := by
        show 2 * (ll.length + 1) + (t.length + 1) + 4 = _; lib_nat
      rw [e']; exact Nat.le_trans (Nat.add_le_add_left h _) (Nat.le_add_right _ 1)
    have small : forall (L : List Bool), 1 + 1 <= 2 * (b :: ll).length + L.length + 4 := fun L =>
      Nat.le_trans (Nat.le_of_ble_eq_true rfl) (Nat.le_add_left 4 _)
    cases b with
    | false =>
      have s0 := irun1_pop_cons xs q o l (o + 3) (o + 1) (o + 2) he.i0 x false ll hl
      cases lm with
      | nil => exact ⟨1 + 1, upd x l ll, small _, iruns_seq xs q 1 1 _ _ _ _ _ _ s0
          (irun1_pop_nil xs q (o + 1) m _ _ _ he.i1 _ hm1), fun i hi _ _ => kl i hi⟩
      | cons e t =>
        cases e with
        | true =>
          have s1 := irun1_pop_cons xs q (o + 1) m Nn o Nn he.i1 _ true t hm1
          exact ⟨1 + 1, _, small _, iruns_seq xs q 1 1 _ _ _ _ _ _ s0 s1,
            fun i hi hj _ => by rw [upd_other _ m i t hj, kl i hi]⟩
        | false =>
          have s1 := irun1_pop_cons xs q (o + 1) m Nn o Nn he.i1 _ false t hm1
          have hl2 : upd (upd x l ll) m t l = ll := by rw [upd_other _ m l t (Found.Pnp1289.hcd' _ _ hml)]; exact upd_same x l ll
          have hc2 : upd (upd x l ll) m t c = dl := by rw [upd_other _ m c t hcm]; exact hc1
          obtain ⟨N, y, bN, R, k⟩ := sufz_run xs q o l m c Y Nn he hml hcl hcm dl ll t _ hl2 (upd_same _ m t) hc2
          exact ⟨1 + 1 + N, y, big _ _ N bN, iruns_seq xs q (1 + 1) N _ _ _ _ _ _ (iruns_seq xs q 1 1 _ _ _ _ _ _ s0 s1) R,
            fun i hi hj hk => by rw [k i hi hj hk, upd_other _ m i t hj, kl i hi]⟩
    | true =>
      have s0 := irun1_pop_cons xs q o l (o + 3) (o + 1) (o + 2) he.i0 x true ll hl
      cases lm with
      | nil => exact ⟨1 + 1, upd x l ll, small _, iruns_seq xs q 1 1 _ _ _ _ _ _ s0
          (irun1_pop_nil xs q (o + 2) m _ _ _ he.i2 _ hm1), fun i hi _ _ => kl i hi⟩
      | cons e t =>
        cases e with
        | false =>
          have s1 := irun1_pop_cons xs q (o + 2) m Nn Nn o he.i2 _ false t hm1
          exact ⟨1 + 1, _, small _, iruns_seq xs q 1 1 _ _ _ _ _ _ s0 s1,
            fun i hi hj _ => by rw [upd_other _ m i t hj, kl i hi]⟩
        | true =>
          have s1 := irun1_pop_cons xs q (o + 2) m Nn Nn o he.i2 _ true t hm1
          have hl2 : upd (upd x l ll) m t l = ll := by rw [upd_other _ m l t (Found.Pnp1289.hcd' _ _ hml)]; exact upd_same x l ll
          have hc2 : upd (upd x l ll) m t c = dl := by rw [upd_other _ m c t hcm]; exact hc1
          obtain ⟨N, y, bN, R, k⟩ := sufz_run xs q o l m c Y Nn he hml hcl hcm dl ll t _ hl2 (upd_same _ m t) hc2
          exact ⟨1 + 1 + N, y, big _ _ N bN, iruns_seq xs q (1 + 1) N _ _ _ _ _ _ (iruns_seq xs q 1 1 _ _ _ _ _ _ s0 s1) R,
            fun i hi hj hk => by rw [k i hi hj hk, upd_other _ m i t hj, kl i hi]⟩

theorem zsz_run (xs : List (List Bool)) (q : List IIns) (o l m c Y Nn : Nat) (he : ZsZAt q o l m c Y Nn)
    (hml : Nat.beq m l = false) (hcl : Nat.beq c l = false) (hcm : Nat.beq c m = false) (dl : List Bool) :
    forall (ll lm : List Bool) (x : Nat -> List Bool), x l = ll -> x m = lm -> x c = dl ->
      Exists fun N => Exists fun y => N <= 2 * ll.length + lm.length + 4 /\ IRuns xs q N o x (bsel (zszB ll lm dl) Y Nn) y /\
        forall i, Nat.beq i l = false -> Nat.beq i m = false -> Nat.beq i c = false -> y i = x i
  | [], lm, x, hl, hm, hc => by
    have s0 := irun1_pop_nil xs q o l (o + 2) (o + 1) (o + 1) he.i0 x hl
    obtain ⟨N, y, bN, R, k⟩ := endz_run xs q (o + 2) c m Y Nn he.en (Found.Pnp1289.hcd' _ _ hcm) dl lm x hc hm
    exact ⟨1 + N, y, Nat.le_trans (Nat.add_le_add_left bN 1) (Nat.le_of_eq (by show 1 + (lm.length + 3) = 2 * 0 + lm.length + 4; lib_nat)),
      iruns_seq xs q 1 N _ _ _ _ _ _ s0 R, fun i _ hj hk => k i hk hj⟩
  | b :: ll, lm, x, hl, hm, hc => by
    have hm1 : upd x l ll m = lm := by rw [upd_other x l m ll hml]; exact hm
    have hc1 : upd x l ll c = dl := by rw [upd_other x l c ll hcl]; exact hc
    have kl : forall i, Nat.beq i l = false -> upd x l ll i = x i := fun i hi => upd_other x l i ll hi
    have big : forall (e : Bool) (t : List Bool) N, N <= 2 * ll.length + t.length + 4 ->
        1 + 1 + N <= 2 * (b :: ll).length + (e :: t).length + 4 := fun e t N h => by
      have e' : 2 * (b :: ll).length + (e :: t).length + 4 = 1 + 1 + (2 * ll.length + t.length + 4) + 1 := by
        show 2 * (ll.length + 1) + (t.length + 1) + 4 = _; lib_nat
      rw [e']; exact Nat.le_trans (Nat.add_le_add_left h _) (Nat.le_add_right _ 1)
    have small : forall (L : List Bool), 1 + 1 <= 2 * (b :: ll).length + L.length + 4 := fun L =>
      Nat.le_trans (Nat.le_of_ble_eq_true rfl) (Nat.le_add_left 4 _)
    have s0 := irun1_pop_cons xs q o l (o + 2) (o + 1) (o + 1) he.i0 x b ll hl
    have s0' : IRuns xs q 1 o x (o + 1) (upd x l ll) := by cases b <;> exact s0
    cases lm with
    | nil => exact ⟨1 + 1, upd x l ll, small _, iruns_seq xs q 1 1 _ _ _ _ _ _ s0'
        (irun1_pop_nil xs q (o + 1) m _ _ _ he.i1 _ hm1), fun i hi _ _ => kl i hi⟩
    | cons e t =>
      cases e with
      | true =>
        have s1 := irun1_pop_cons xs q (o + 1) m Nn o Nn he.i1 _ true t hm1
        exact ⟨1 + 1, _, small _, iruns_seq xs q 1 1 _ _ _ _ _ _ s0' s1,
          fun i hi hj _ => by rw [upd_other _ m i t hj, kl i hi]⟩
      | false =>
        have s1 := irun1_pop_cons xs q (o + 1) m Nn o Nn he.i1 _ false t hm1
        have hl2 : upd (upd x l ll) m t l = ll := by rw [upd_other _ m l t (Found.Pnp1289.hcd' _ _ hml)]; exact upd_same x l ll
        have hc2 : upd (upd x l ll) m t c = dl := by rw [upd_other _ m c t hcm]; exact hc1
        obtain ⟨N, y, bN, R, k⟩ := zsz_run xs q o l m c Y Nn he hml hcl hcm dl ll t _ hl2 (upd_same _ m t) hc2
        exact ⟨1 + 1 + N, y, big _ _ N bN, iruns_seq xs q (1 + 1) N _ _ _ _ _ _ (iruns_seq xs q 1 1 _ _ _ _ _ _ s0' s1) R,
          fun i hi hj hk => by rw [k i hi hj hk, upd_other _ m i t hj, kl i hi]⟩


structure PowZAt (q : List IIns) (o l m Y Nn : Nat) : Prop where
  i0 : inthI q o = some (.base (.pop l (o + 1) (o + 2) (o + 2)))
  i1 : inthI q (o + 1) = some (.base (.pop m Nn Nn (o + 3)))
  i2 : inthI q (o + 2) = some (.base (.pop m Nn o Nn))
  i3 : inthI q (o + 3) = some (.base (.pop m Y (o + 3) Nn))

theorem powz_run (xs : List (List Bool)) (q : List IIns) (o l m Y Nn : Nat) (he : PowZAt q o l m Y Nn)
    (hml : Nat.beq m l = false) :
    forall (ll lm : List Bool) (x : Nat -> List Bool), x l = ll -> x m = lm ->
      Exists fun N => Exists fun y => N <= 2 * ll.length + lm.length + 4 /\ IRuns xs q N o x (bsel (pwzB ll lm) Y Nn) y /\
        forall i, Nat.beq i l = false -> Nat.beq i m = false -> y i = x i
  | [], lm, x, hl, hm => by
    have s0 := irun1_pop_nil xs q o l (o + 1) (o + 2) (o + 2) he.i0 x hl
    have two : 1 + 1 <= 2 * 0 + lm.length + 4 := Nat.le_trans (Nat.le_of_ble_eq_true rfl) (Nat.le_add_left 4 _)
    cases lm with
    | nil => exact ⟨1 + 1, x, two, iruns_seq xs q 1 1 _ _ _ _ _ _ s0 (irun1_pop_nil xs q (o + 1) m _ _ _ he.i1 x hm),
        fun _ _ _ => rfl⟩
    | cons e t =>
      cases e with
      | false =>
        exact ⟨1 + 1, _, two, iruns_seq xs q 1 1 _ _ _ _ _ _ s0 (irun1_pop_cons xs q (o + 1) m Nn Nn (o + 3) he.i1 x false t hm),
          fun i _ hj => upd_other x m i t hj⟩
      | true =>
        have s1 := irun1_pop_cons xs q (o + 1) m Nn Nn (o + 3) he.i1 x true t hm
        obtain ⟨N, y, bN, R, _, k⟩ := zero_run xs q (o + 3) m Y Nn he.i3 t _ (upd_same x m t)
        refine ⟨1 + 1 + N, y, ?_, iruns_seq xs q _ _ _ _ _ _ _ _ (iruns_seq xs q 1 1 _ _ _ _ _ _ s0 s1) R,
          fun i _ hj => by rw [k i hj, upd_other x m i t hj]⟩
        show 1 + 1 + N <= 2 * 0 + (t.length + 1) + 4
        have e' : 2 * 0 + (t.length + 1) + 4 = 1 + 1 + (t.length + 1) + 2 := by lib_nat
        rw [e']; exact Nat.le_trans (Nat.add_le_add_left bN _) (Nat.le_add_right _ 2)
  | b :: ll, lm, x, hl, hm => by
    have hm1 : upd x l ll m = lm := by rw [upd_other x l m ll hml]; exact hm
    have kl : forall i, Nat.beq i l = false -> upd x l ll i = x i := fun i hi => upd_other x l i ll hi
    have big : forall (e : Bool) (t : List Bool) N, N <= 2 * ll.length + t.length + 4 ->
        1 + 1 + N <= 2 * (b :: ll).length + (e :: t).length + 4 := fun e t N h => by
      have e' : 2 * (b :: ll).length + (e :: t).length + 4 = 1 + 1 + (2 * ll.length + t.length + 4) + 1 := by
        show 2 * (ll.length + 1) + (t.length + 1) + 4 = _; lib_nat
      rw [e']; exact Nat.le_trans (Nat.add_le_add_left h _) (Nat.le_add_right _ 1)
    have small : forall (L : List Bool), 1 + 1 <= 2 * (b :: ll).length + L.length + 4 := fun L =>
      Nat.le_trans (Nat.le_of_ble_eq_true rfl) (Nat.le_add_left 4 _)
    have s0 := irun1_pop_cons xs q o l (o + 1) (o + 2) (o + 2) he.i0 x b ll hl
    have s0' : IRuns xs q 1 o x (o + 2) (upd x l ll) := by cases b <;> exact s0
    cases lm with
    | nil => exact ⟨1 + 1, upd x l ll, small _, iruns_seq xs q 1 1 _ _ _ _ _ _ s0'
        (irun1_pop_nil xs q (o + 2) m _ _ _ he.i2 _ hm1), fun i hi _ => kl i hi⟩
    | cons e t =>
      cases e with
      | true =>
        have s1 := irun1_pop_cons xs q (o + 2) m Nn o Nn he.i2 _ true t hm1
        exact ⟨1 + 1, _, small _, iruns_seq xs q 1 1 _ _ _ _ _ _ s0' s1,
          fun i hi hj => by rw [upd_other _ m i t hj, kl i hi]⟩
      | false =>
        have s1 := irun1_pop_cons xs q (o + 2) m Nn o Nn he.i2 _ false t hm1
        have hl2 : upd (upd x l ll) m t l = ll := by rw [upd_other _ m l t (Found.Pnp1289.hcd' _ _ hml)]; exact upd_same x l ll
        obtain ⟨N, y, bN, R, k⟩ := powz_run xs q o l m Y Nn he hml ll t _ hl2 (upd_same _ m t)
        exact ⟨1 + 1 + N, y, big _ _ N bN, iruns_seq xs q (1 + 1) N _ _ _ _ _ _ (iruns_seq xs q 1 1 _ _ _ _ _ _ s0' s1) R,
          fun i hi hj => by rw [k i hi hj, upd_other _ m i t hj, kl i hi]⟩


end Found.Pnp1403

#print axioms Found.Pnp1403.andT'
#print axioms Found.Pnp1403.bit_eq
#print axioms Found.Pnp1403.lastZ_sound
#print axioms Found.Pnp1403.cons_val
#print axioms Found.Pnp1403.sufz_sound
#print axioms Found.Pnp1403.zsz_sound
#print axioms Found.Pnp1403.pwz_sound
#print axioms Found.Pnp1403.endz_run
#print axioms Found.Pnp1403.sufz_run
#print axioms Found.Pnp1403.zsz_run
#print axioms Found.Pnp1403.powz_run

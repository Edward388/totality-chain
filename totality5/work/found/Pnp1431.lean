/-
  T330 piece 1431. found/Pnp1431 -- the records of all simulated registers of a block (route (a)-2,
  step (viii), PNP_MAP note 91 progress 87): RecWinE hides the inner labels of one record (Pnp1428).
  RecsAt places the records of registers 0 .. n - 1 one after another (record i starts at o i and
  ends at o (i + 1)), with slot bits given per register. accR i is the answer of record i at the
  position value P + 8 W i, allA n the answer of the first n records. recs_run: from a ready state at
  P with registers i < T and their counters empty, the run ends at the no label unless all n records
  accept; then register i < n holds decN of its record, its counters fit, the state is ready at
  P + 8 W n, the registers i with n <= i < T and their counters are still empty, and every register
  below R or from R + 92 on that is none of these is kept).

  RecWinE, RecsAt, accR, allA; bsel_and, and_l, and_r, ne_regs, regs_lt, recs_run.
    * RecWinE, RecsAt, allA; recs_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1430

namespace Found.Pnp1431

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp1304 (Ab Be)
open Found.Pnp1305 (Cnt nb_lt nb_gt lt_ab lt_be ab_be beq_addR)
open Found.Pnp1326 (be_lt)
open Found.Pnp1359 (okRC)
open Found.Pnp1428 (RecWinAt)
open Found.Pnp1430 (wAccN decN Ready rec_step)
open Found.Pnp70 (bsel)

/-- One record with its inner labels hidden. -/
def RecWinE (q : List IIns) (o k R r T e Nn : Nat) (psC0 psC1 ps ps0 ps1 ps2 h : List Bool) : Prop :=
  Exists fun a2 => Exists fun a3 => Exists fun a4 => Exists fun a5 => Exists fun a6 => Exists fun a7 =>
  Exists fun a8 => Exists fun a9 => Exists fun a10 => Exists fun a11 => Exists fun a12 => Exists fun a13 =>
  Exists fun e1 => Exists fun e2 => Exists fun Y => Exists fun b1 => Exists fun b2 => Exists fun b3 =>
  Exists fun b4 => RecWinAt q o k R r T a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 e1 e2 Y b1 b2 b3 b4 e Nn
    psC0 psC1 ps ps0 ps1 ps2 h /\ Nat.beq (Y + 47) Nn = false

/-- The records of registers 0 .. n - 1. -/
def RecsAt (q : List IIns) (o : Nat -> Nat) (k R T Nn n : Nat) (C0 C1 Ps K0 P1 P2 Hh : Nat -> List Bool) : Prop :=
  forall i, i < n -> RecWinE q (o i) k R i T (o (i + 1)) Nn (C0 i) (C1 i) (Ps i) (K0 i) (P1 i) (P2 i) (Hh i)

/-- The answer of record i. -/
def accR (xs : List (List Bool)) (k s W : Nat) (jv : List Bool) (P : Nat) (C0 C1 Ps K0 P1 P2 Hh : Nat -> List Bool)
    (i : Nat) : Bool :=
  wAccN xs k s W jv (P + 8 * W * i) (K0 i) (P1 i) (P2 i) (C0 i) (C1 i) (Hh i) && okRC xs k W (C0 i) (C1 i) (Ps i) jv

/-- The answer of the first n records. -/
def allA (xs : List (List Bool)) (k s W : Nat) (jv : List Bool) (P : Nat) (C0 C1 Ps K0 P1 P2 Hh : Nat -> List Bool) :
    Nat -> Bool
  | 0 => true
  | n + 1 => allA xs k s W jv P C0 C1 Ps K0 P1 P2 Hh n && accR xs k s W jv P C0 C1 Ps K0 P1 P2 Hh n

theorem bsel_and (a b : Bool) (X Nn : Nat) : bsel (a && b) X Nn = bsel a (bsel b X Nn) Nn := by
  cases a <;> rfl

theorem and_l : forall (a b : Bool), (a && b) = true -> a = true
  | true, _, _ => rfl
  | false, _, h => nomatch h

theorem and_r : forall (a b : Bool), (a && b) = true -> b = true
  | true, _, h => h
  | false, _, h => nomatch h

/-- The registers, counters of two different simulated registers differ. -/
theorem ne_regs (T i n : Nat) (hi : i < T) (hn : n < T) (h : Nat.beq i n = false) :
    Nat.beq i n = false /\ Nat.beq i (Ab T n) = false /\ Nat.beq i (Be T n) = false /\
    Nat.beq (Ab T i) n = false /\ Nat.beq (Ab T i) (Ab T n) = false /\ Nat.beq (Ab T i) (Be T n) = false /\
    Nat.beq (Be T i) n = false /\ Nat.beq (Be T i) (Ab T n) = false /\ Nat.beq (Be T i) (Be T n) = false :=
  ⟨h, nb_lt _ _ (lt_ab T i n hi), nb_lt _ _ (lt_be T i n hi), nb_gt _ _ (lt_ab T n i hn),
   (beq_addR (T + 1) i n).trans h, nb_lt _ _ (ab_be T i n hi), nb_gt _ _ (lt_be T n i hn), nb_gt _ _ (ab_be T n i hn),
   (beq_addR (T + T + 1) i n).trans h⟩

theorem regs_lt (T R i : Nat) (hi : i < T) (hR : 3 * T + 1 <= R) : i < R /\ Ab T i < R /\ Be T i < R :=
  have bR : Be T i < R := be_lt T i R hi hR
  have aR : Ab T i < R := Nat.lt_trans (ab_be T i i hi) bR
  ⟨Nat.lt_trans (lt_ab T i i hi) aR, aR, bR⟩

theorem recs_run (xs : List (List Bool)) (q : List IIns) (o : Nat -> Nat) (k R T Nn : Nat)
    (C0 C1 Ps K0 P1 P2 Hh : Nat -> List Bool) (hR : 3 * T + 1 <= R) (s W m P : Nat) (jv : List Bool)
    (x : Nat -> List Bool) (rd : Ready R W m s jv x P)
    (hE : forall i, i < T -> x i = [] /\ x (Ab T i) = [] /\ x (Be T i) = []) :
    forall n, n <= T -> RecsAt q o k R T Nn n C0 C1 Ps K0 P1 P2 Hh ->
    Exists fun N => Exists fun y =>
      IRuns xs q N (o 0) x (bsel (allA xs k s W jv P C0 C1 Ps K0 P1 P2 Hh n) (o n) Nn) y /\
      (allA xs k s W jv P C0 C1 Ps K0 P1 P2 Hh n = true ->
        Ready R W m s jv y (P + 8 * W * n) /\
        (forall i, i < n -> y i = decN xs k (P + 8 * W * i) W (C0 i) (C1 i) (Ps i) jv /\
          Cnt m (y i) (y (Ab T i)) (y (Be T i))) /\
        (forall i, n <= i -> i < T -> y i = [] /\ y (Ab T i) = [] /\ y (Be T i) = []) /\
        (forall j, (j < R \/ R + 92 <= j) ->
          (forall i, i < T -> Nat.beq j i = false /\ Nat.beq j (Ab T i) = false /\ Nat.beq j (Be T i) = false) ->
          y j = x j))
  | 0, _, _ => ⟨0, x, ⟨rfl, fun _ => rfl⟩, fun _ =>
      ⟨rd, fun _ h => absurd h (Nat.not_lt_zero _), fun i _ hi => hE i hi, fun _ _ _ => rfl⟩⟩
  | n + 1, hn, hrec => by
    have hnT : n < T := hn
    obtain ⟨N1, y1, R1, O1⟩ := recs_run xs q o k R T Nn C0 C1 Ps K0 P1 P2 Hh hR s W m P jv x rd hE n
      (Nat.le_of_lt hnT) (fun i hi => hrec i (Nat.lt_trans hi (Nat.lt_succ_self n)))
    show Exists fun N => Exists fun y =>
      IRuns xs q N (o 0) x (bsel (allA xs k s W jv P C0 C1 Ps K0 P1 P2 Hh n && accR xs k s W jv P C0 C1 Ps K0 P1 P2 Hh n)
        (o (n + 1)) Nn) y /\
      ((allA xs k s W jv P C0 C1 Ps K0 P1 P2 Hh n && accR xs k s W jv P C0 C1 Ps K0 P1 P2 Hh n) = true -> _)
    cases ha : allA xs k s W jv P C0 C1 Ps K0 P1 P2 Hh n with
    | false =>
      rw [ha] at R1
      exact ⟨N1, y1, R1, fun h' => nomatch h'⟩
    | true =>
      rw [ha] at R1
      obtain ⟨rdy, dec, emp, fr⟩ := O1 ha
      obtain ⟨a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, e1, e2, Y, b1, b2, b3, b4, hw, hYN⟩ :=
        hrec n (Nat.lt_succ_self n)
      have en := emp n (Nat.le_refl n) hnT
      obtain ⟨N2, y2, R2, O2⟩ := rec_step xs q (o n) k R n T a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 e1 e2 Y b1 b2 b3 b4
        (o (n + 1)) Nn (C0 n) (C1 n) (Ps n) (K0 n) (P1 n) (P2 n) (Hh n) hw hYN hnT hR s W m (P + 8 * W * n) jv y1 rdy
        en.1 en.2.1 en.2.2
      have R2' : IRuns xs q N2 (o n) y1 (bsel (accR xs k s W jv P C0 C1 Ps K0 P1 P2 Hh n) (o (n + 1)) Nn) y2 := by
        unfold accR; rw [bsel_and]; exact R2
      refine ⟨_, y2, iruns_seq xs q _ _ _ _ _ _ _ _ R1 R2', fun hacc => ?_⟩
      have hacc' : accR xs k s W jv P C0 C1 Ps K0 P1 P2 Hh n = true := hacc
      obtain ⟨dn, cn, rdy2, fr2⟩ := O2 (and_l _ _ hacc') (and_r _ _ hacc')
      have K : forall i, i < T -> Nat.beq i n = false -> y2 i = y1 i /\ y2 (Ab T i) = y1 (Ab T i) /\ y2 (Be T i) = y1 (Be T i) :=
        fun i hi hne =>
        have ne := ne_regs T i n hi hnT hne
        have lt := regs_lt T R i hi hR
        ⟨fr2 i (Or.inl lt.1) ne.1 ne.2.1 ne.2.2.1, fr2 _ (Or.inl lt.2.1) ne.2.2.2.1 ne.2.2.2.2.1 ne.2.2.2.2.2.1,
         fr2 _ (Or.inl lt.2.2) ne.2.2.2.2.2.2.1 ne.2.2.2.2.2.2.2.1 ne.2.2.2.2.2.2.2.2⟩
      refine ⟨?_, fun i hi => ?_, fun i h1 h2 => ?_, fun j hj hc => ?_⟩
      · have e : P + 8 * W * (n + 1) = P + 8 * W * n + 8 * W := (Nat.add_assoc P (8 * W * n) (8 * W)).symm
        rw [e]; exact rdy2
      · cases Nat.lt_or_ge i n with
        | inl u =>
          have kk := K i (Nat.lt_trans u hnT) (nb_lt _ _ u)
          rw [kk.1, kk.2.1, kk.2.2]; exact dec i u
        | inr u =>
          have e : i = n := Nat.le_antisymm (Nat.le_of_lt_succ hi) u
          rw [e]; exact ⟨dn, cn⟩
      · have kk := K i h2 (nb_gt _ _ h1)
        rw [kk.1, kk.2.1, kk.2.2]; exact emp i (Nat.le_of_lt h1) h2
      · have c := hc n hnT
        rw [fr2 j hj c.1 c.2.1 c.2.2]; exact fr j hj hc

end Found.Pnp1431

#print axioms Found.Pnp1431.bsel_and
#print axioms Found.Pnp1431.and_l
#print axioms Found.Pnp1431.and_r
#print axioms Found.Pnp1431.ne_regs
#print axioms Found.Pnp1431.regs_lt
#print axioms Found.Pnp1431.recs_run

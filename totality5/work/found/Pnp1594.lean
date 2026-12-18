/-
  T330 piece 1594. found/Pnp1594 -- the record loop with pre-checks (route (a)-2, PNP_MAP note 91
  progress 232). CoE: the five pre-check pieces of one register (Pnp1585 .. Pnp1590) between two labels,
  with every inner label hidden. RecsCoAt: for each register i < n, a pre-check from o i to oc i and the
  record window step (RecWinE, Pnp1431) from oc i to o (i + 1); all registers share the pre-check block
  B .. B + 25. coR is the Boolean pre-check of register i at field position P + 8 W i, allAC the answer of
  the first n records with pre-checks. recs_runCo: the loop runs to bsel (allAC n) (o n) Nn and, when the
  answer is true, the state is Ready at P + 8 W n, registers below n hold their decoded records with
  counters, registers from n on are empty, the block is empty and every register outside the record
  window, the block and the register area is kept. This is recs_run (Pnp1431) with the pre-check added.

  le_ex, blk_all, CoE, RecsCoAt, coR, allAC, recs_runCo.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1593

namespace Found.Pnp1594

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp70 (bsel)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1339 (fldA)
open Found.Pnp1304 (Ab Be)
open Found.Pnp1305 (Cnt nb_lt nb_gt)
open Found.Pnp1585 (CoPreAt)
open Found.Pnp1586 (CntChk2At)
open Found.Pnp1587 (CoLoadAt)
open Found.Pnp1583 (OffChkAt)
open Found.Pnp1588 (coB)
open Found.Pnp1590 (CoEndAt)
open Found.Pnp1430 (Ready decN wAccN)
open Found.Pnp1431 (RecWinE accR allA bsel_and and_l and_r ne_regs regs_lt)

/-- A register at or above B is B plus an offset. -/
theorem le_ex (B : Nat) : forall i, B <= i -> Exists fun m => i = B + m := by
  intro i h
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    obtain ⟨m, e⟩ := ih
    exact ⟨m + 1, by rw [e]; rfl⟩

/-- Emptiness by offset gives emptiness by range. -/
theorem blk_all (B : Nat) (y : Nat -> List Bool) (h : forall m, m < 26 -> y (B + m) = []) :
    forall i, B <= i -> i < B + 26 -> y i = [] := fun i h1 h2 => by
  obtain ⟨m, e⟩ := le_ex B i h1
  rw [e] at h2
  rw [e]; exact h m (Nat.lt_of_add_lt_add_left h2)

/-- The pre-check of one register between the labels o and e. -/
def CoE (q : List IIns) (o k R B Nn e : Nat) (ps0 qa1 psC : List Bool) : Prop :=
  Exists fun (b1 : Nat) => Exists fun (b2 : Nat) => Exists fun (b3 : Nat) => Exists fun (e1 : Nat) => Exists fun (c1 : Nat) => Exists fun (c2 : Nat) => Exists fun (e2 : Nat) => Exists fun (a1 : Nat) => Exists fun (f1 : Nat) => Exists fun (a2 : Nat) => Exists fun (f2 : Nat) => Exists fun (a3 : Nat) => Exists fun (f3 : Nat) => Exists fun (Y' : Nat) => Exists fun (Y2 : Nat) => Exists fun (E3 : Nat) => Exists fun (d1 : Nat) => Exists fun (d2 : Nat) => Exists fun (d3 : Nat) => Exists fun (o4 : Nat) => Exists fun (e5 : Nat) => Exists fun (E4 : Nat) => Exists fun (h1 : Nat) => Exists fun (g1 : Nat) => Exists fun (h2 : Nat) => Exists fun (g2 : Nat) => Exists fun (h3 : Nat) => Exists fun (u1 : Nat) => Exists fun (u2 : Nat) => Exists fun (u3 : Nat) => Exists fun (mm : Nat) => Exists fun (r1 : Nat) => Exists fun (r0 : Nat) => Exists fun (r2 : Nat) => Exists fun (r3 : Nat) => Exists fun (n1 : Nat) => Exists fun (r4 : Nat) => Exists fun (n2 : Nat) => Exists fun (r5 : Nat) => Exists fun (r6 : Nat) => Exists fun (n3 : Nat) => Exists fun (h1' : Nat) => Exists fun (g1' : Nat) => Exists fun (h2' : Nat) => Exists fun (g2' : Nat) => Exists fun (h3' : Nat) => Exists fun (u1' : Nat) => Exists fun (u2' : Nat) => Exists fun (u3' : Nat) => Exists fun (mm' : Nat) => Exists fun (ps1 : List Bool) => Exists fun (ps2 : List Bool) => Exists fun (qa0 : List Bool) => Exists fun (qa2 : List Bool) => Exists fun (qb0 : List Bool) => Exists fun (qb2 : List Bool) => 
    CoPreAt q o k (R + 13) (B + 8) (B + 9) B b1 b2 b3 e1 /\
    CoLoadAt q e1 (R + 24 + 12) (R + 24 + 5) (R + 24 + 6) (B + 10) (B + 9) c1 c2 e2 /\
    CntChk2At q e2 k (B + 10) a1 f1 a2 f2 a3 f3 (B + 1) Y' Y2 E3 Nn ps0 ps1 ps2 /\
    OffChkAt q E3 k (B + 10) (B + 2) (B + 3) (B + 4) (B + 5) B (B + 6) (B + 7) d1 d2 d3 o4 e5 E4 Nn E4 Nn
      h1 g1 h2 g2 h3 u1 u2 u3 mm qa0 qa1 qa2 r1 r0 r2 r3 n1 r4 n2 r5 r6 n3 h1' g1' h2' g2' h3' u1' u2' u3' mm'
      psC qb0 qa1 qb2 /\
    CoEndAt q E4 B /\ E4 + 26 = e

/-- The records of registers 0 .. n - 1, each after its pre-check. -/
def RecsCoAt (q : List IIns) (o oc : Nat -> Nat) (k R B T Nn n : Nat) (C0 C1 Ps K0 P1 P2 Hh Q0 Q1 Cl : Nat -> List Bool) :
    Prop :=
  forall i, i < n -> CoE q (o i) k R B Nn (oc i) (Q0 i) (Q1 i) (Cl i) /\
    RecWinE q (oc i) k R i T (o (i + 1)) Nn (C0 i) (C1 i) (Ps i) (K0 i) (P1 i) (P2 i) (Hh i)

/-- The pre-check answer of register i. -/
def coR (xs : List (List Bool)) (k s W : Nat) (jv : List Bool) (P : Nat) (Q0 Q1 Cl : Nat -> List Bool) (i : Nat) : Bool :=
  coB xs k s W (Q0 i) (Q1 i) (fldA xs k (P + 8 * W * i) W 0) (fldA xs k (P + 8 * W * i) W 1) jv
    (rdL xs k (binV (rA (Cl i) jv)) W [])

/-- The answer of the first n records with pre-checks. -/
def allAC (xs : List (List Bool)) (k s W : Nat) (jv : List Bool) (P : Nat)
    (C0 C1 Ps K0 P1 P2 Hh Q0 Q1 Cl : Nat -> List Bool) : Nat -> Bool
  | 0 => true
  | n + 1 => allAC xs k s W jv P C0 C1 Ps K0 P1 P2 Hh Q0 Q1 Cl n &&
      (coR xs k s W jv P Q0 Q1 Cl n && accR xs k s W jv P C0 C1 Ps K0 P1 P2 Hh n)

theorem recs_runCo (xs : List (List Bool)) (q : List IIns) (o oc : Nat -> Nat) (k R B T Nn : Nat)
    (C0 C1 Ps K0 P1 P2 Hh Q0 Q1 Cl : Nat -> List Bool) (hR : 3 * T + 1 <= R) (hRB : R + 92 <= B)
    (s W m P : Nat) (jv : List Bool)
    (x : Nat -> List Bool) (rd : Ready R W m s jv x P)
    (hE : forall i, i < T -> x i = [] /\ x (Ab T i) = [] /\ x (Be T i) = [])
    (hB : forall i, B <= i -> i < B + 26 -> x i = []) :
    forall n, n <= T -> RecsCoAt q o oc k R B T Nn n C0 C1 Ps K0 P1 P2 Hh Q0 Q1 Cl ->
    Exists fun N => Exists fun y =>
      IRuns xs q N (o 0) x (bsel (allAC xs k s W jv P C0 C1 Ps K0 P1 P2 Hh Q0 Q1 Cl n) (o n) Nn) y /\
      (allAC xs k s W jv P C0 C1 Ps K0 P1 P2 Hh Q0 Q1 Cl n = true ->
        Ready R W m s jv y (P + 8 * W * n) /\
        (forall i, i < n -> y i = decN xs k (P + 8 * W * i) W (C0 i) (C1 i) (Ps i) jv /\
          Cnt m (y i) (y (Ab T i)) (y (Be T i))) /\
        (forall i, n <= i -> i < T -> y i = [] /\ y (Ab T i) = [] /\ y (Be T i) = []) /\
        (forall i, B <= i -> i < B + 26 -> y i = []) /\
        (forall j, (j < R \/ R + 92 <= j) -> (j < B \/ B + 26 <= j) ->
          (forall i, i < T -> Nat.beq j i = false /\ Nat.beq j (Ab T i) = false /\ Nat.beq j (Be T i) = false) ->
          y j = x j))
  | 0, _, _ => ⟨0, x, ⟨rfl, fun _ => rfl⟩, fun _ =>
      ⟨rd, fun _ h => absurd h (Nat.not_lt_zero _), fun i _ hi => hE i hi, hB, fun _ _ _ _ => rfl⟩⟩
  | n + 1, hn, hrec => by
    have hnT : n < T := hn
    obtain ⟨N1, y1, R1, O1⟩ := recs_runCo xs q o oc k R B T Nn C0 C1 Ps K0 P1 P2 Hh Q0 Q1 Cl hR hRB s W m P jv x rd hE hB n
      (Nat.le_of_lt hnT) (fun i hi => hrec i (Nat.lt_trans hi (Nat.lt_succ_self n)))
    show Exists fun N => Exists fun y =>
      IRuns xs q N (o 0) x (bsel (allAC xs k s W jv P C0 C1 Ps K0 P1 P2 Hh Q0 Q1 Cl n &&
        (coR xs k s W jv P Q0 Q1 Cl n && accR xs k s W jv P C0 C1 Ps K0 P1 P2 Hh n)) (o (n + 1)) Nn) y /\
      ((allAC xs k s W jv P C0 C1 Ps K0 P1 P2 Hh Q0 Q1 Cl n &&
        (coR xs k s W jv P Q0 Q1 Cl n && accR xs k s W jv P C0 C1 Ps K0 P1 P2 Hh n)) = true -> _)
    cases ha : allAC xs k s W jv P C0 C1 Ps K0 P1 P2 Hh Q0 Q1 Cl n with
    | false =>
      rw [ha] at R1
      exact ⟨N1, y1, R1, fun h' => nomatch h'⟩
    | true =>
      rw [ha] at R1
      obtain ⟨rdy, dec, emp, eB, fr⟩ := O1 ha
      obtain ⟨hco, hw⟩ := hrec n (Nat.lt_succ_self n)
      obtain ⟨b1, b2, b3, e1, c1, c2, e2, a1, f1, a2, f2, a3, f3, Y', Y2, E3, d1, d2, d3, o4, e5, E4, h1, g1, h2, g2, h3, u1, u2, u3, mm, r1, r0, r2, r3, n1, r4, n2, r5, r6, n3, h1', g1', h2', g2', h3', u1', u2', u3', mm', ps1, ps2, qa0, qa2, qb0, qb2, he1, he2, he3, he4, he5, hE4⟩ := hco
      obtain ⟨x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, w1, w2, Y, t1, t2, t3, t4, hw', hYN⟩ := hw
      rw [← hE4] at hw'
      have en := emp n (Nat.le_refl n) hnT
      obtain ⟨N2, y2, R2, O2⟩ := Found.Pnp1593.rec_stepCo xs q (o n) k R B Nn b1 b2 b3 e1 c1 c2 e2 a1 f1 a2 f2 a3 f3 Y' Y2 E3 (Q0 n) ps1 ps2 d1 d2 d3 o4 e5 E4 h1 g1 h2 g2 h3 u1 u2 u3 mm qa0 (Q1 n) qa2 r1 r0 r2 r3 n1 r4 n2 r5 r6 n3 h1' g1' h2' g2' h3' u1' u2' u3' mm' (Cl n) qb0 qb2
        he1 he2 he3 he4 he5 hRB n T x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 w1 w2 Y t1 t2 t3 t4 (o (n + 1))
        (C0 n) (C1 n) (Ps n) (K0 n) (P1 n) (P2 n) (Hh n) hw' hYN hnT hR W m s (P + 8 * W * n) jv y1 rdy
        en.1 en.2.1 en.2.2 eB
      have R2' : IRuns xs q N2 (o n) y1 (bsel (coR xs k s W jv P Q0 Q1 Cl n && accR xs k s W jv P C0 C1 Ps K0 P1 P2 Hh n)
          (o (n + 1)) Nn) y2 := by
        unfold accR; rw [bsel_and, bsel_and]; exact R2
      refine ⟨_, y2, iruns_seq xs q _ _ _ _ _ _ _ _ R1 R2', fun hacc => ?_⟩
      have hacc' : (coR xs k s W jv P Q0 Q1 Cl n && accR xs k s W jv P C0 C1 Ps K0 P1 P2 Hh n) = true := hacc
      have hc := and_l _ _ hacc'
      have hr := and_r _ _ hacc'
      obtain ⟨dn, cn, rdy2, eB2, fr2⟩ := O2 hc (and_l _ _ hr) (and_r _ _ hr)
      have bR : forall i, i < R -> i < B \/ B + 26 <= i := fun i h =>
        Or.inl (Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.le_add_right R 92) hRB))
      have K : forall i, i < T -> Nat.beq i n = false -> y2 i = y1 i /\ y2 (Ab T i) = y1 (Ab T i) /\ y2 (Be T i) = y1 (Be T i) :=
        fun i hi hne =>
        have ne := ne_regs T i n hi hnT hne
        have lt := regs_lt T R i hi hR
        ⟨fr2 i (Or.inl lt.1) (bR _ lt.1) ne.1 ne.2.1 ne.2.2.1,
         fr2 _ (Or.inl lt.2.1) (bR _ lt.2.1) ne.2.2.2.1 ne.2.2.2.2.1 ne.2.2.2.2.2.1,
         fr2 _ (Or.inl lt.2.2) (bR _ lt.2.2) ne.2.2.2.2.2.2.1 ne.2.2.2.2.2.2.2.1 ne.2.2.2.2.2.2.2.2⟩
      refine ⟨?_, fun i hi => ?_, fun i h1 h2 => ?_, blk_all B y2 eB2, fun j hj hjB hc => ?_⟩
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
        rw [fr2 j hj hjB c.1 c.2.1 c.2.2]; exact fr j hj hjB hc

end Found.Pnp1594

#print axioms Found.Pnp1594.le_ex
#print axioms Found.Pnp1594.blk_all
#print axioms Found.Pnp1594.recs_runCo

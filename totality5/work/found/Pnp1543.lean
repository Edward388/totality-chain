/-
  T330 piece 1543. found/Pnp1543 -- the skeleton entry check of all registers (route (a)-2, PNP_MAP
  note 91 progress 176, step (c2-c)): SkRegE packs one SkRegAt (Pnp1542) between two addresses with its
  inner addresses hidden; SkAllAt places K of them at o + D r, register r with its own slot bits
  ps0 r .. ps3 r. chain_ok is a chain of blocks that either pass on or reject (no step count).
  SkI is the invariant after r registers: the entry equations of every r' < r, the block registers
  R + 1 .. R + 22 as at the start (node p, supplies), and every register below R or from R + 23 on, and
  R + 9 .. R + 11, as at the start. skall_run: the run from o either rejects or reaches o + D K with the
  entry equations of every register r < K and the registers as at the start.

  SkRegE, SkAllAt, SkEq, SkI; chain_ok, skreg_e, sk_step, skall_run.
    * SkAllAt, SkEq; skall_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1542

namespace Found.Pnp1543

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp1179 (pw)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1302 (addL)
open Found.Pnp1352 (zB)
open Found.Pnp1338 (decC)
open Found.Pnp1542 (SkRegAt skreg_run)

/-- One register check with hidden inner addresses. -/
def SkRegE (q : List IIns) (o e k R Nn : Nat) (ps0 ps1 ps2 ps3 : List Bool) : Prop :=
  Exists fun a1 => Exists fun e1 => Exists fun a2 => Exists fun e2 => Exists fun a3 => Exists fun o1 => Exists fun o2 => Exists fun o3 => Exists fun o4 => Exists fun o5 => Exists fun o6 => Exists fun m6 => Exists fun o7 => Exists fun a7 => Exists fun o8 => Exists fun eA => Exists fun b1 => Exists fun b2 => Exists fun c1 => Exists fun f1 => Exists fun c2 => Exists fun f2 => Exists fun c3 => Exists fun b3 => Exists fun b4 => Exists fun d4 => Exists fun b5 => Exists fun d5 => Exists fun b6 => Exists fun b7 => Exists fun eB => Exists fun g1 => Exists fun g2 => Exists fun g3 => Exists fun g4 => Exists fun g5 => Exists fun m5 =>
    SkRegAt q o k R a1 e1 a2 e2 a3 o1 o2 o3 o4 o5 o6 m6 o7 a7 o8 eA b1 b2 c1 f1 c2 f2 c3 b3 b4 d4 b5 d5 b6 b7 eB g1 g2 g3 g4 g5 m5 e Nn ps0 ps1 ps2 ps3

/-- K register checks in a row. -/
def SkAllAt (q : List IIns) (o D k R Nn K : Nat) (ps0 ps1 ps2 ps3 : Nat -> List Bool) : Prop :=
  forall r, r < K -> SkRegE q (o + D * r) (o + D * (r + 1)) k R Nn (ps0 r) (ps1 r) (ps2 r) (ps3 r)

/-- The entry equations of register r at node p. -/
def SkEq (xs : List (List Bool)) (k s W : Nat) (ps0 ps1 ps2 ps3 : List Bool) (p : List Bool) : Prop :=
  binV (zB s ++ rdL xs k (binV (rA ps1 p)) W []) + (decC (rdL xs k (binV (rA ps3 p)) W [])).length =
      binV (rdL xs k (binV (rA ps0 (addL false p (true :: [])))) s [] ++
        rdL xs k (binV (rA ps1 (addL false p (true :: [])))) W []) + pw 2 s /\
          binV (rdL xs k (binV (rA ps2 (addL false p (true :: [])))) W []) = pw 2 s

/-- The invariant after r registers. -/
def SkI (xs : List (List Bool)) (k R s W : Nat) (ps0 ps1 ps2 ps3 : Nat -> List Bool) (p : List Bool)
    (x0 : Nat -> List Bool) (r : Nat) (y : Nat -> List Bool) : Prop :=
  (forall r', r' < r -> SkEq xs k s W (ps0 r') (ps1 r') (ps2 r') (ps3 r') p) /\
    y (R + 1) = [] /\ y (R + 2) = [] /\ y (R + 3) = [] /\ y (R + 4) = [] /\ y (R + 5) = onesL W /\
    y (R + 6) = p /\ y (R + 7) = [] /\ y (R + 8) = [] /\ y (R + 12) = onesL s /\
    y (R + 13) = [] /\ y (R + 14) = [] /\ y (R + 15) = [] /\ y (R + 16) = [] /\ y (R + 17) = [] /\
    y (R + 18) = [] /\ y (R + 19) = [] /\ y (R + 20) = [] /\ y (R + 21) = [] /\ y (R + 22) = [] /\
    y (R + 9) = x0 (R + 9) /\ y (R + 10) = x0 (R + 10) /\ y (R + 11) = x0 (R + 11) /\
    (forall i, i < R \/ R + 23 <= i -> y i = x0 i)

/-- A chain of blocks that pass on or reject. -/
theorem chain_ok (xs : List (List Bool)) (q : List IIns) (o : Nat -> Nat) (Nn K : Nat)
    (P : Nat -> (Nat -> List Bool) -> Prop)
    (step : forall r x, r < K -> P r x -> Exists fun N => Exists fun y =>
      (IRuns xs q N (o r) x (o (r + 1)) y /\ P (r + 1) y) \/ IRuns xs q N (o r) x Nn y) :
    forall (n : Nat) (x : Nat -> List Bool), n <= K -> P 0 x ->
      Exists fun N => Exists fun y => (IRuns xs q N (o 0) x (o n) y /\ P n y) \/ IRuns xs q N (o 0) x Nn y
  | 0, x, _, h => ⟨0, x, Or.inl ⟨⟨rfl, fun _ => rfl⟩, h⟩⟩
  | n + 1, x, hn, h => by
    obtain ⟨N1, y1, r1⟩ := chain_ok xs q o Nn K P step n x (Nat.le_of_succ_le hn) h
    cases r1 with
    | inr R1 => exact ⟨N1, y1, Or.inr R1⟩
    | inl r1 =>
      obtain ⟨N2, y2, r2⟩ := step n y1 hn r1.2
      cases r2 with
      | inl r2 => exact ⟨N1 + N2, y2, Or.inl ⟨iruns_seq xs q N1 N2 _ _ _ _ _ _ r1.1 r2.1, r2.2⟩⟩
      | inr R2 => exact ⟨N1 + N2, y2, Or.inr (iruns_seq xs q N1 N2 _ _ _ _ _ _ r1.1 R2)⟩

/-- One register check from the invariant. -/
theorem sk_step (xs : List (List Bool)) (q : List IIns) (o D k R Nn K s W : Nat) (ps0 ps1 ps2 ps3 : Nat -> List Bool)
    (p : List Bool) (x0 : Nat -> List Bool) (he : SkAllAt q o D k R Nn K ps0 ps1 ps2 ps3)
    (r : Nat) (x : Nat -> List Bool) (hr : r < K) (hI : SkI xs k R s W ps0 ps1 ps2 ps3 p x0 r x) :
    Exists fun N => Exists fun y =>
      (IRuns xs q N (o + D * r) x (o + D * (r + 1)) y /\ SkI xs k R s W ps0 ps1 ps2 ps3 p x0 (r + 1) y) \/
        IRuns xs q N (o + D * r) x Nn y := by
  obtain ⟨E, x1, x2, x3, x4, x5, x6, x7, x8, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x9, x10, x11, fr⟩ := hI
  obtain ⟨a1, e1, a2, e2, a3, o1, o2, o3, o4, o5, o6, m6, o7, a7, o8, eA, b1, b2, c1, f1, c2, f2, c3, b3, b4, d4, b5, d5, b6, b7, eB, g1, g2, g3, g4, g5, m5, hs⟩ := he r hr
  obtain ⟨N, y, O⟩ := skreg_run xs q (o + D * r) k R a1 e1 a2 e2 a3 o1 o2 o3 o4 o5 o6 m6 o7 a7 o8 eA b1 b2 c1 f1 c2 f2 c3 b3 b4 d4 b5 d5 b6 b7 eB g1 g2 g3 g4 g5 m5 (o + D * (r + 1)) Nn
    (ps0 r) (ps1 r) (ps2 r) (ps3 r) hs s W p x x1 x2 x3 x4 x5 x12 x6 x7 x8 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
  cases O with
  | inr RN => exact ⟨N, y, Or.inr RN⟩
  | inl O =>
    obtain ⟨RY, q1, q2, y1, y2, y3, y4, y5, y6, y7, y8, y12, y13, y14, y15, y16, y17, y18, y19, y20, y21, y22,
      y9, y10, y11, fy⟩ := O
    refine ⟨N, y, Or.inl ⟨RY, fun r' hr' => ?_, y1, y2, y3, y4, y5, y6, y7, y8, y12, y13, y14, y15, y16, y17, y18,
      y19, y20, y21, y22, y9.trans x9, y10.trans x10, y11.trans x11, fun i hi => (fy i hi).trans (fr i hi)⟩⟩
    cases Nat.lt_or_ge r' r with
    | inl h => exact E r' h
    | inr h =>
      have e : r' = r := Nat.le_antisymm (Nat.le_of_lt_succ hr') h
      rw [e]
      exact ⟨q1, q2⟩

/-- The skeleton entry check of all registers. -/
theorem skall_run (xs : List (List Bool)) (q : List IIns) (o D k R Nn K s W : Nat) (ps0 ps1 ps2 ps3 : Nat -> List Bool)
    (p : List Bool) (he : SkAllAt q o D k R Nn K ps0 ps1 ps2 ps3) (x : Nat -> List Bool)
    (h0 : SkI xs k R s W ps0 ps1 ps2 ps3 p x 0 x) :
    Exists fun N => Exists fun y =>
      (IRuns xs q N o x (o + D * K) y /\ SkI xs k R s W ps0 ps1 ps2 ps3 p x K y) \/ IRuns xs q N o x Nn y := by
  have t := chain_ok xs q (fun r => o + D * r) Nn K (SkI xs k R s W ps0 ps1 ps2 ps3 p x)
    (fun r z hr hz => sk_step xs q o D k R Nn K s W ps0 ps1 ps2 ps3 p x he r z hr hz) K x (Nat.le_refl K) h0
  exact t

end Found.Pnp1543

#print axioms Found.Pnp1543.chain_ok
#print axioms Found.Pnp1543.sk_step
#print axioms Found.Pnp1543.skall_run

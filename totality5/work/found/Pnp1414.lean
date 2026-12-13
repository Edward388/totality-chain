/-
  T330 piece 1414. found/Pnp1414 -- reading one skeleton cell (route (a)-2, step (viii), PNP_MAP note 91
  progress 80): the cell low ++ hi ++ lb has the widths s, wh, L kept as ones in the supplies S0, S1,
  S2. CellAt q o k S0 S1 S2 G D0 D1 D2 is three field readers (FldSAt, Pnp1413) in a row on the work
  registers G + 1 .. G + 4. cell_run: from the binary position l the three registers get rdL k
  (binV l) s, rdL k (binV l + s) wh, rdL k (binV l + s + wh) L (onto empty registers), the position ends
  at binV l + s + wh + L, and every register outside G + 1 .. G + 4 and D0, D1, D2 is kept).

  CellAt, cellC; cell_run.
    * CellAt; cell_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1413

namespace Found.Pnp1414

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp819 (ones)
open Found.Pnp1289 (rdL hcd')
open Found.Pnp1413 (FldSAt fldS_run)

structure CellAt (q : List IIns) (o k S0 S1 S2 G D0 D1 D2 : Nat) : Prop where
  f0 : FldSAt q o k S0 G D0
  f1 : FldSAt q (o + 25) k S1 G D1
  f2 : FldSAt q (o + 50) k S2 G D2

/-- The cost bound of one cell. -/
def cellC (s wh L : Nat) : Nat := (21 * s + 3) + (21 * wh + 3) + (21 * L + 3)

theorem fin3c (N1 N2 N3 P1 P2 P3 A B C Q : Nat) (h1 : N1 + P1 <= A + Q) (h2 : N2 + P2 <= B + P1) (h3 : N3 + P3 <= C + P2) :
    N1 + N2 + N3 + P3 <= A + B + C + Q := by
  have e1 : N1 + N2 + N3 + P3 + (P1 + P2) = (N1 + P1) + (N2 + P2) + (N3 + P3) := by lib_nat
  have e2 : A + B + C + Q + (P1 + P2) = (A + Q) + (B + P1) + (C + P2) := by lib_nat
  have h := Nat.add_le_add (Nat.add_le_add h1 h2) h3
  rw [<- e1, <- e2] at h
  exact Found.Owf117.cancel_r _ _ _ h

/-- Reading one skeleton cell. -/
theorem cell_run (xs : List (List Bool)) (q : List IIns) (o k S0 S1 S2 G D0 D1 D2 : Nat) (he : CellAt q o k S0 S1 S2 G D0 D1 D2)
    (hD0 : forall j, 1 <= j -> j <= 4 -> Nat.beq D0 (G + j) = false)
    (hD1 : forall j, 1 <= j -> j <= 4 -> Nat.beq D1 (G + j) = false)
    (hD2 : forall j, 1 <= j -> j <= 4 -> Nat.beq D2 (G + j) = false)
    (hS0 : forall j, 1 <= j -> j <= 4 -> Nat.beq S0 (G + j) = false)
    (hS1 : forall j, 1 <= j -> j <= 4 -> Nat.beq S1 (G + j) = false)
    (hS2 : forall j, 1 <= j -> j <= 4 -> Nat.beq S2 (G + j) = false)
    (a00 : Nat.beq S0 D0 = false) (a11 : Nat.beq S1 D1 = false) (a22 : Nat.beq S2 D2 = false)
    (a10 : Nat.beq S1 D0 = false) (a20 : Nat.beq S2 D0 = false) (a21 : Nat.beq S2 D1 = false)
    (b10 : Nat.beq D1 D0 = false) (b20 : Nat.beq D2 D0 = false) (b21 : Nat.beq D2 D1 = false)
    (s wh L : Nat) (l : List Bool) (x : Nat -> List Bool)
    (h0 : x S0 = onesL s) (h1' : x S1 = onesL wh) (h2' : x S2 = onesL L)
    (g1 : x (G + 1) = []) (g2 : x (G + 2) = []) (g3 : x (G + 3) = l) (g4 : x (G + 4) = [])
    (e0 : x D0 = []) (e1 : x D1 = []) (e2 : x D2 = []) :
    Exists fun N => Exists fun y => N + 6 * ones (y (G + 3)) <= cellC s wh L + 6 * ones l /\
      IRuns xs q N o x (o + 75) y /\ y (G + 1) = [] /\ y (G + 2) = [] /\
      binV (y (G + 3)) = binV l + s + wh + L /\ y (G + 4) = [] /\
      y D0 = rdL xs k (binV l) s [] /\ y D1 = rdL xs k (binV l + s) wh [] /\ y D2 = rdL xs k (binV l + s + wh) L [] /\
      forall i, (forall j, 1 <= j -> j <= 4 -> Nat.beq i (G + j) = false) -> Nat.beq i D0 = false ->
        Nat.beq i D1 = false -> Nat.beq i D2 = false -> y i = x i := by
  obtain ⟨N1, y1, b1, R1, s1, c1, t1, p1, u1, d1, k1, _⟩ :=
    fldS_run xs q o k S0 G D0 he.f0 hD0 hS0 a00 s l [] x h0 g1 g2 g3 g4 e0
  have G1 : forall j, 1 <= j -> j <= 4 -> forall Z, (forall j, 1 <= j -> j <= 4 -> Nat.beq Z (G + j) = false) ->
      Nat.beq (G + j) Z = false := fun j h h' Z hZ => hcd' _ _ (hZ j h h')
  have x1S1 : y1 S1 = onesL wh := by rw [k1 S1 hS1 a10]; exact h1'
  have x1D1 : y1 D1 = [] := by rw [k1 D1 hD1 b10]; exact e1
  obtain ⟨N2, y2, b2, R2, s2, c2, t2, p2, u2, d2, k2, _⟩ :=
    fldS_run xs q (o + 25) k S1 G D1 he.f1 hD1 hS1 a11 wh (y1 (G + 3)) [] y1 x1S1 c1 t1 rfl u1 x1D1
  have x2S2 : y2 S2 = onesL L := by rw [k2 S2 hS2 a21, k1 S2 hS2 a20]; exact h2'
  have x2D2 : y2 D2 = [] := by rw [k2 D2 hD2 b21, k1 D2 hD2 b20]; exact e2
  obtain ⟨N3, y, b3, R3, _, c3, t3, p3, u3, d3, k3, _⟩ :=
    fldS_run xs q (o + 50) k S2 G D2 he.f2 hD2 hS2 a22 L (y2 (G + 3)) [] y2 x2S2 c2 t2 rfl u2 x2D2
  refine ⟨N1 + N2 + N3, y, fin3c N1 N2 N3 _ _ _ _ _ _ _ b1 b2 b3, ?_, c3, t3, ?_, u3, ?_, ?_, ?_, ?_⟩
  · exact iruns_seq xs q (N1 + N2) N3 _ _ _ _ _ _ (iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2) R3
  · rw [p3, p2, p1]
  · rw [k3 D0 hD0 (hcd' _ _ b20), k2 D0 hD0 (hcd' _ _ b10)]; exact d1
  · rw [k3 D1 hD1 (hcd' _ _ b21), d2, p1]
  · rw [d3, p2, p1]
  · intro i hi h0' h1'' h2''
    rw [k3 i hi h2'', k2 i hi h1'', k1 i hi h0']

end Found.Pnp1414

#print axioms Found.Pnp1414.fin3c
#print axioms Found.Pnp1414.cell_run

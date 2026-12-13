/-
  T330 piece 1116. found/Pnp1116 -- the time budget of the diagonal simulator (route (a)-2,
  PNP_MAP note 89 (S2)-(S3): from the header registers A = a and C = c in unary, the multiple loop
  of Pnp1113 puts a * |s| ones on r, the transfer of Pnp835 moves the c ones of C onto r, and the
  copy of Pnp850 puts a second copy on D, so r and D both hold T = c + a * |s| in unary, the work
  registers A, C, tmp and t end empty, and the cost is linear in |s| for fixed a and c).

  BudAt: the three blocks. BD: the distinct registers. bud_run.
    * BudAt, BD; bud_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1115

namespace Found.Pnp1116

open Found.Pnp774 (IIns)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp805 (nthS)
open Found.Pnp810 (trs)
open Found.Pnp835 (TrAt tr_run)
open Found.Pnp850 (DupAt dup_run)
open Found.Pnp1113 (MulAt mul_run trs_app)

structure BudAt (q : List IIns) (o A k i t r C D tmp : Nat) : Prop where
  mu : MulAt q o A k i t r (o + 12)
  tr : TrAt q (o + 12) C r (o + 15)
  dp : DupAt q (o + 15) r D tmp

/-- Distinct registers of the budget block. -/
structure BD (A i t r C D tmp : Nat) : Prop where
  it : Nat.beq i t = false
  ri : Nat.beq r i = false
  rt : Nat.beq r t = false
  Ai : Nat.beq A i = false
  At : Nat.beq A t = false
  Ar : Nat.beq A r = false
  CA : Nat.beq C A = false
  Cr : Nat.beq C r = false
  Ci : Nat.beq C i = false
  Ct : Nat.beq C t = false
  rD : Nat.beq r D = false
  rm : Nat.beq r tmp = false
  Dm : Nat.beq D tmp = false
  mA : Nat.beq tmp A = false
  mi : Nat.beq tmp i = false
  mt : Nat.beq tmp t = false
  mC : Nat.beq tmp C = false
  DA : Nat.beq D A = false
  DC : Nat.beq D C = false
  Di : Nat.beq D i = false
  Dt : Nat.beq D t = false

theorem bud_run (xs : List (List Bool)) (q : List IIns) (o A k i t r C D tmp : Nat) (h : BudAt q o A k i t r C D tmp)
    (B : BD A i t r C D tmp) (s : List Bool) (hs : nthS xs k = some s) (a c : Nat) (x : Nat -> List Bool)
    (hA : x A = trs a) (hC : x C = trs c) (ht : x t = []) (hr : x r = []) (hD : x D = []) (hm : x tmp = []) :
    Exists fun N => Exists fun y => N <= a * (24 * s.length + 4) + (x i).length + 1 + (3 * c + 1) +
        (7 * (c + a * s.length) + 2) /\ IRuns xs q N o x (o + 22) y /\
      y r = trs (c + a * s.length) /\ y D = trs (c + a * s.length) /\ y A = [] /\ y C = [] /\ y t = [] /\
      y tmp = [] /\ forall j, Nat.beq j A = false -> Nat.beq j r = false -> Nat.beq j i = false ->
        Nat.beq j t = false -> Nat.beq j C = false -> Nat.beq j D = false -> Nat.beq j tmp = false -> y j = x j := by
  obtain ⟨N1, y1, b1, R1, r1, a1, t1, k1⟩ := mul_run xs q o A k i t r (o + 12) h.mu s hs B.it B.ri B.rt B.Ai B.At B.Ar a x hA ht
  have y1C : y1 C = trs c := by rw [k1 C B.CA B.Cr B.Ci B.Ct]; exact hC
  obtain ⟨y2, R2, c2, r2, k2⟩ := tr_run xs q (o + 12) C r (o + 15) h.tr B.Cr c y1 y1C
  have y2r : y2 r = trs (c + a * s.length) := by
    rw [r2, r1, hr]
    rw [Found.Pnp785.app_nil']
    have e := trs_app c (a * s.length) []
    rw [Found.Pnp785.app_nil', Found.Pnp785.app_nil'] at e
    exact e
  have y2D : y2 D = [] := by
    rw [k2 D B.DC (Found.Pnp831.beq_symm _ _ B.rD), k1 D B.DA (Found.Pnp831.beq_symm _ _ B.rD) B.Di B.Dt]
    exact hD
  have y2m : y2 tmp = [] := by
    rw [k2 tmp B.mC (Found.Pnp831.beq_symm _ _ B.rm), k1 tmp B.mA (Found.Pnp831.beq_symm _ _ B.rm) B.mi B.mt]
    exact hm
  obtain ⟨y, R3, r3, d3, m3, k3⟩ := dup_run xs q (o + 15) r D tmp h.dp B.rD B.rm B.Dm (c + a * s.length) y2 y2r y2m
  refine ⟨N1 + (3 * c + 1) + (7 * (c + a * s.length) + 2), y,
    Nat.add_le_add_right (Nat.add_le_add_right b1 _) _,
    iruns_seq xs q _ _ o (o + 15) (o + 22) x y2 y (iruns_seq xs q N1 _ o (o + 12) (o + 15) x y1 y2 R1 R2) R3,
    r3, by rw [d3, y2D, Found.Pnp785.app_nil'], ?_, ?_, ?_, m3, fun j jA jr ji jt jC jD jm => ?_⟩
  · rw [k3 A B.Ar (Found.Pnp831.beq_symm _ _ B.DA) (Found.Pnp831.beq_symm _ _ B.mA),
      k2 A (Found.Pnp831.beq_symm _ _ B.CA) B.Ar]
    exact a1
  · rw [k3 C B.Cr (Found.Pnp831.beq_symm _ _ B.DC) (Found.Pnp831.beq_symm _ _ B.mC)]
    exact c2
  · rw [k3 t (Found.Pnp831.beq_symm _ _ B.rt) (Found.Pnp831.beq_symm _ _ B.Dt) (Found.Pnp831.beq_symm _ _ B.mt),
      k2 t (Found.Pnp831.beq_symm _ _ B.Ct) (Found.Pnp831.beq_symm _ _ B.rt)]
    exact t1
  · rw [k3 j jr jD jm, k2 j jC jr, k1 j jA jr ji jt]

end Found.Pnp1116

#print axioms Found.Pnp1116.bud_run

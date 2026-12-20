/-
  T330 piece 2129. found/Pnp2129 -- one last-toucher branch read from the test name (route (a)-2, concrete
  checker H10 step (v), part (E6) F4): after the register and the slot bit have been chosen, the rest of
  the test name holds j and w' in binary, high bit first (dZ3, Pnp2118). BrAt reads them from string k2
  into J and Wr (two number gadgets DecBAt, Pnp2114) and runs the branch (Pnp2128). br_run: from the
  position of the rest z the run ends at Acc when lckZ holds for j = getN (decNs2 2 z).1 0 and
  w' = getN (decNs2 2 z).1 1 and at Rej otherwise, keeping every register outside the branch, the
  position register and Wr, within 2 (B + 1) (12 B + 30) steps plus the branch bound brB.

  brB, BrAt, br_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2128
import found.Pnp2115

namespace Found.Pnp2129

set_option autoImplicit false

open Found.Pnp774 (IIns binV inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp1289 (hcd' Keep4)
open Found.Pnp2109 (decB getN)
open Found.Pnp2114 (DecBAt Pos revOnto decb_run)
open Found.Pnp2115 (vR decNs2)
open Found.Pnp2123 (tB)
open Found.Pnp2126 (Dis LckAt)
open Found.Pnp2127 (LDis LoadAt)

/-- The step bound of one branch (Pnp2128) in the lengths of j, w' and the constant bit lists. -/
def brB (Lj Lw W s e L1 L2 : Nat) : Nat :=
  64 * (Lj + W + L1 + 1) + ((7 * Lj + 2) + ((6 * Lj + 3) +
        (64 * (Lj + 1 + L2 + s + W + 1) + e * (6 * (W + e) + 3)))) + (1 +
        ((9 * ((Lj + Lw + W + e + 1) + (Lj + Lw + W + e + 1)) + 6) +
        ((64 * ((Lj + Lw + W + e + 1) + L2 + s + W + 1) + (9 * ((Lj + Lw + W + e + 1) + W) + 6) + (W + 1)) +
        ((9 * ((Lj + Lw + W + e + 1) + (Lj + Lw + W + e + 1)) + 6) +
        ((9 * ((Lj + Lw + W + e + 1) + (Lj + Lw + W + e + 1)) + 6) +
        ((64 * ((Lj + Lw + W + e + 1) + L2 + s + W + 1) + (9 * ((Lj + Lw + W + e + 1) + W) + 6) + (W + 1)) + 0))))))

structure BrAt (q : List IIns) (o k k2 pp Sw Ss G J P U Nr Jk H T Wr r e o1 oL o1' o2' o3 : Nat)
    (oF oF1 oT oT1 oT2 oT3 oT4 Acc Rej : Nat) (psK Wps : Nat -> List Bool) : Prop where
  d1 : DecBAt q o k2 pp J (G + 2) o1
  d2 : DecBAt q o1 k2 pp Wr (G + 2) oL
  ld : LoadAt q oL k Sw Ss G J P U Nr Jk H e o1' o2' o3 (Wps (2 * r + e)) (psK r)
  pp3 : inthI q o3 = some (.base (.pop U oF oF oT))
  lk : LckAt q k Ss Sw G Jk T U Wr Nr H oF oF1 oT oT1 oT2 oT3 oT4 Acc Rej (psK r)

/-- The position register is apart from the branch registers. -/
structure PDis (G pp J P U Nr Jk H Sw Ss T Wr : Nat) : Prop where
  g : forall j, 1 <= j -> j <= 4 -> Nat.beq pp (G + j) = false
  pJ : Nat.beq pp J = false
  pP : Nat.beq pp P = false
  pU : Nat.beq pp U = false
  pN : Nat.beq pp Nr = false
  pK : Nat.beq pp Jk = false
  pH : Nat.beq pp H = false
  pW : Nat.beq pp Sw = false
  pS : Nat.beq pp Ss = false
  pT : Nat.beq pp T = false
  pR : Nat.beq pp Wr = false

theorem br_run (xs : List (List Bool)) (q : List IIns) (o k k2 pp Sw Ss G J P U Nr Jk H T Wr r e o1 oL o1' o2' o3 : Nat)
    (oF oF1 oT oT1 oT2 oT3 oT4 Acc Rej : Nat) (psK Wps : Nat -> List Bool)
    (he : BrAt q o k k2 pp Sw Ss G J P U Nr Jk H T Wr r e o1 oL o1' o2' o3 oF oF1 oT oT1 oT2 oT3 oT4 Acc Rej psK Wps)
    (d : LDis G J P U Nr Jk H Sw Ss) (dd : Dis G T Ss Sw Jk U Wr Nr H) (dp : PDis G pp J P U Nr Jk H Sw Ss T Wr)
    (hWJ : Nat.beq Wr J = false) (hWP : Nat.beq Wr P = false) (hTJ : Nat.beq T J = false) (hTP : Nat.beq T P = false)
    (hTN : Nat.beq T Nr = false)
    (s W B : Nat) (z l : List Bool) (x : Nat -> List Bool) (hpos : x pp = l) (hP0 : Pos xs k2 (binV l) z) (hB : l.length + z.length <= B)
    (hJ : x J = []) (hWr : x Wr = []) (hW : x Sw = onesL W) (hS : x Ss = onesL s) (hP : x P = []) (hU : x U = [])
    (hN : x Nr = []) (hK : x Jk = []) (hH : x H = []) (hT : x T = [])
    (h1 : x (G + 1) = []) (h2 : x (G + 2) = []) (h3 : x (G + 3) = []) (h4 : x (G + 4) = []) :
    Exists fun N => Exists fun y => IRuns xs q N o x (tB (Found.Pnp2101.lckZ xs k psK Wps s W r e (getN (decNs2 2 z).1 0)
        (getN (decNs2 2 z).1 1)) Acc Rej) y /\
      (forall i, (forall j, 1 <= j -> j <= 4 -> Nat.beq i (G + j) = false) -> Nat.beq i J = false -> Nat.beq i P = false ->
        Nat.beq i U = false -> Nat.beq i Nr = false -> Nat.beq i Jk = false -> Nat.beq i H = false -> Nat.beq i Sw = false ->
        Nat.beq i Ss = false -> Nat.beq i pp = false -> Nat.beq i Wr = false -> y i = x i) /\
      N <= (B + 1) * (12 * B + 30) + ((B + 1) * (12 * B + 30) + brB (revOnto (decB z).1 []).length
        (revOnto (decB (decB z).2).1 []).length W s e (Wps (2 * r + e)).length (psK r).length) := by
  have l2 : 1 <= 2 := Nat.le_of_ble_eq_true rfl
  have u2 : 2 <= 4 := Nat.le_of_ble_eq_true rfl
  have pt : Nat.beq pp (G + 2) = false := dp.g 2 l2 u2
  have jt : Nat.beq J (G + 2) = false := d.gJ 2 l2 u2
  have wt : Nat.beq Wr (G + 2) = false := dd.gWr 2 l2 u2
  obtain ⟨N1, y1, l1, b1, R1, p1, P1, L1, t1, d1, k1⟩ := decb_run xs q o k2 pp J (G + 2) o1 he.d1 pt (hcd' _ _ dp.pJ) jt dp.pJ
    (hcd' _ _ jt) B z x l [] hpos h2 hJ hP0 hB
  have kk1 : forall i, Nat.beq i pp = false -> Nat.beq i (G + 2) = false -> Nat.beq i J = false -> y1 i = x i :=
    fun i a b c => k1 i a b c c
  obtain ⟨N2, y2, l2', b2, R2, p2, P2, L2, t2, d2, k2⟩ := decb_run xs q o1 k2 pp Wr (G + 2) oL he.d2 pt (hcd' _ _ dp.pR) wt dp.pR
    (hcd' _ _ wt) B _ y1 l1 [] p1 t1 (by rw [kk1 Wr (hcd' _ _ dp.pR) wt hWJ]; exact hWr) P1 L1
  have f2 : forall i, Nat.beq i pp = false -> Nat.beq i (G + 2) = false -> Nat.beq i J = false -> Nat.beq i Wr = false ->
      y2 i = x i := fun i a b c f => by rw [k2 i a b f f, kk1 i a b c]
  have e2 : forall i, (forall j, 1 <= j -> j <= 4 -> Nat.beq i (G + j) = false) -> Nat.beq i pp = false ->
      Nat.beq i J = false -> Nat.beq i Wr = false -> y2 i = x i := fun i hG a c f => f2 i a (hG 2 l2 u2) c f
  have l1' : 1 <= 1 := Nat.le_refl 1
  have l3 : 1 <= 3 := Nat.le_of_ble_eq_true rfl
  have l4 : 1 <= 4 := Nat.le_of_ble_eq_true rfl
  have u3 : 3 <= 4 := Nat.le_of_ble_eq_true rfl
  have u4 : 4 <= 4 := Nat.le_refl 4
  have yJ : y2 J = revOnto (decB z).1 [] := by rw [k2 J (hcd' _ _ dp.pJ) jt (hcd' _ _ hWJ) (hcd' _ _ hWJ)]; exact d1
  obtain ⟨N3, y3, R3, k3, b3⟩ := Found.Pnp2128.branch_run xs q oL k Sw Ss G J P U Nr Jk H T Wr r e o1' o2' o3
    oF oF1 oT oT1 oT2 oT3 oT4 Acc Rej psK Wps he.ld he.pp3 he.lk d dd hWJ hWP hTJ hTP hTN s W _ _ y2 yJ d2
    (by rw [e2 Sw d.gW (hcd' _ _ dp.pW) (hcd' _ _ d.jW) (hcd' _ _ dd.wSw)]; exact hW)
    (by rw [e2 Ss d.gS (hcd' _ _ dp.pS) (hcd' _ _ d.jS) (hcd' _ _ dd.wSs)]; exact hS)
    (by rw [e2 P d.gP (hcd' _ _ dp.pP) (hcd' _ _ d.jP) (hcd' _ _ hWP)]; exact hP)
    (by rw [e2 U d.gU (hcd' _ _ dp.pU) (hcd' _ _ d.jU) dd.uWr]; exact hU)
    (by rw [e2 Nr d.gN (hcd' _ _ dp.pN) (hcd' _ _ d.jN) (hcd' _ _ dd.wNr)]; exact hN)
    (by rw [e2 Jk d.gK (hcd' _ _ dp.pK) (hcd' _ _ d.jK) (hcd' _ _ dd.wJk)]; exact hK)
    (by rw [e2 H d.gH (hcd' _ _ dp.pH) (hcd' _ _ d.jH) (hcd' _ _ dd.wH)]; exact hH)
    (by rw [e2 T dd.gT (hcd' _ _ dp.pT) hTJ (hcd' _ _ dd.wT)]; exact hT)
    (by rw [f2 (G + 1) (hcd' _ _ (dp.g 1 l1' l4)) (hcd' _ _ (Found.Pnp2121.gg G 2 1 (Nat.le_of_ble_eq_true rfl))) (hcd' _ _ (d.gJ 1 l1' l4)) (hcd' _ _ (dd.gWr 1 l1' l4))]; exact h1)
    t2
    (by rw [f2 (G + 3) (hcd' _ _ (dp.g 3 l3 u3)) (Found.Pnp2121.gg G 3 2 (Nat.le_of_ble_eq_true rfl)) (hcd' _ _ (d.gJ 3 l3 u3))
        (hcd' _ _ (dd.gWr 3 l3 u3))]; exact h3)
    (by rw [f2 (G + 4) (hcd' _ _ (dp.g 4 l4 u4)) (Found.Pnp2121.gg G 4 2 (Nat.le_of_ble_eq_true rfl)) (hcd' _ _ (d.gJ 4 l4 u4))
        (hcd' _ _ (dd.gWr 4 l4 u4))]; exact h4)
  refine ⟨N1 + (N2 + N3), y3, iruns_seq xs q N1 _ _ _ _ _ _ _ R1 (iruns_seq xs q N2 N3 _ _ _ _ _ _ R2 R3), ?_, ?_⟩
  · intro i hG a b c f g hh w s' pi wi
    rw [k3 i hG a b c f g hh w s']
    exact e2 i hG pi a wi
  · have zl : z.length + 1 <= B + 1 := Nat.add_le_add_right (Nat.le_trans (Nat.le_add_left _ _) hB) 1
    have zl2 : (decB z).2.length + 1 <= B + 1 := Nat.add_le_add_right (Nat.le_trans (Nat.le_add_left _ _) L1) 1
    exact Nat.add_le_add (Nat.le_trans b1 (Nat.mul_le_mul_right _ zl)) (Nat.add_le_add (Nat.le_trans b2
      (Nat.mul_le_mul_right _ zl2)) b3)

end Found.Pnp2129

#print axioms Found.Pnp2129.br_run

/-
  T330 piece 2143. found/Pnp2143 -- the body of the inner search loop (route (a)-2, concrete checker H10
  step (v), part (E6) F5 (d)). For the outer number n (register Xo) and a later number w (register Wr) the
  cone test needs !(!J w && memB n (pr w)), with J the claimed set test (Pnp2134) and pr the predecessor
  lists (Pnp2139). The J test runs first: if J w holds the body exits at Yes; otherwise the predecessor test
  runs with exits swapped (a hit goes to No, a miss to Yes). in_run: the run ends at
  tB (!(!J w && memB n (pr w))) Yes No, every register is as it was, within jtB + prB steps.

  in_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2139
import found.Pnp2134

namespace Found.Pnp2143

set_option autoImplicit false

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp1287 (prP)
open Found.Pnp1471 (Cof)
open Found.Pnp2107 (memB)
open Found.Pnp2123 (tB)
open Found.Pnp1466 (jAny)
open Found.Pnp1777 (jOff)
open Found.Pnp2134 (JTestAt JTDis jtB jtest_run)
open Found.Pnp2137 (CDis)
open Found.Pnp2139 (PrAt prB pr_run)

theorem in_run (xs : List (List Bool)) (q : List IIns)
    (o k Sw G D Wr Cc Z Pt Nj nx a2 hit F0 h1 h2 f1 f2 Yes p0 : Nat)
    (hj : JTestAt q o k Sw G D Wr Cc Z Pt Nj nx a2 hit F0 h1 h2 f1 f2 Yes p0) (dj : JTDis G Sw D Wr Cc Z Pt Nj)
    (S Xo P T oH m hy hn K No : Nat) (a : Nat -> Nat -> Nat) (Wps : Nat -> List Bool)
    (hp : PrAt q p0 k S G Wr Xo D P T Z oH m hy hn K No Yes a Wps) (dp : CDis G S Wr Xo D P T)
    (gZ : forall j, 1 <= j -> j <= 4 -> Nat.beq Z (G + j) = false) (ZV : Nat.beq Z Wr = false)
    (Pv W nJ Lp B Lv Lx L : Nat) (hL : forall r e, (Wps (2 * r + e)).length <= L) (x : Nat -> List Bool)
    (hZ : x Z = []) (hD : x D = []) (hC : x Cc = []) (hP0 : x P = []) (hT0 : x T = [])
    (g1 : x (G + 1) = []) (g2 : x (G + 2) = []) (g3 : x (G + 3) = []) (g4 : x (G + 4) = [])
    (hSw : x Sw = onesL W) (hS : x S = onesL W) (hN : x Nj = onesL nJ) (hPt : binV (x Pt) = Pv)
    (hLp : (x Pt).length + nJ * W <= Lp) (hXB : (x Wr).length <= B) (hLv : (x Wr).length <= Lv) (hLx : (x Xo).length <= Lx) :
    Exists fun N => Exists fun y => N <= jtB W Lp B nJ + prB Lv Lx W L K /\
      IRuns xs q N o x (tB (!(!(jOff (jAny xs k Pv W nJ) (binV (x Wr))) &&
        memB (binV (x Xo)) (prP K (Cof xs k W W Wps) (binV (x Wr))))) Yes No) y /\ forall i, y i = x i := by
  obtain ⟨N1, y1, b1, R1, e1⟩ := jtest_run xs q o k Sw G D Wr Cc Z Pt Nj nx a2 hit F0 h1 h2 f1 f2 Yes p0 hj dj Pv W nJ Lp B x
    hZ hD hC g1 g2 g3 g4 hSw hN hPt hLp hXB
  cases hJ : jOff (jAny xs k Pv W nJ) (binV (x Wr)) with
  | true =>
    rw [hJ] at R1
    exact ⟨N1, y1, Nat.le_trans b1 (Nat.le_add_right _ _), R1, e1⟩
  | false =>
    rw [hJ] at R1
    obtain ⟨N2, y2, b2, R2, e2⟩ := pr_run xs q p0 k S G Wr Xo D P T Z oH m hy hn K No Yes a Wps hp dp gZ ZV W Lv Lx L hL y1
      (by rw [e1]; exact hLv) (by rw [e1]; exact hLx) (by rw [e1]; exact hS) (by rw [e1]; exact hD) (by rw [e1]; exact hP0)
      (by rw [e1]; exact hT0) (by rw [e1]; exact hZ) (by rw [e1]; exact g1) (by rw [e1]; exact g2) (by rw [e1]; exact g3)
      (by rw [e1]; exact g4)
    rw [e1 Xo, e1 Wr] at R2
    have R12 := iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2
    refine ⟨N1 + N2, y2, Nat.add_le_add b1 b2, ?_, fun i => by rw [e2 i, e1 i]⟩
    cases hm : memB (binV (x Xo)) (prP K (Cof xs k W W Wps) (binV (x Wr))) with
    | true => rw [hm] at R12; exact R12
    | false => rw [hm] at R12; exact R12

end Found.Pnp2143

#print axioms Found.Pnp2143.in_run

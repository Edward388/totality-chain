/-
  T330 piece 2148. found/Pnp2148 -- the cone branch of the front test (route (a)-2, concrete checker H10
  step (v), part (E6) F5 (e)). After its two head bits a cone test name is j in binary, then N + 3 numbers
  (dZ3, Pnp2118). The branch reads j (DecBAt, Pnp2114), compares it with the constant N + 1 (lt_id,
  Pnp2125; j >= N + 1 passes at once), and runs the whole cone test of Pnp2147 on the numbers that follow.
  len_dec2: decNs2 M always gives M numbers, so the length condition holds. cone_br_run: the run ends at
  the pass exit exactly when the cone value of chkT (Pnp2108), !(j < N + 1 and |l| = N + 3) || !(coneB ...),
  is true, at the fail exit otherwise, keeping every register outside the loop registers, Jr and G + 2.

  Aw, len_dec2, beq_self, cone_br_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2147

namespace Found.Pnp2148

set_option autoImplicit false

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp1289 (hcd')
open Found.Pnp1287 (prP)
open Found.Pnp1471 (Cof)
open Found.Pnp1466 (jAny)
open Found.Pnp1777 (jOff)
open Found.Pnp2098 (ltB)
open Found.Pnp2107 (coneB)
open Found.Pnp2109 (decB)
open Found.Pnp2114 (DecBAt Pos revOnto decb_run)
open Found.Pnp2115 (vR decNs2)
open Found.Pnp2121 (gg)
open Found.Pnp2123 (tB LtCpAt)
open Found.Pnp2125 (lt_id)
open Found.Pnp2132 (ScanAt Off4 len_rev len_decB)
open Found.Pnp2134 (JTDis)
open Found.Pnp2137 (CDis)
open Found.Pnp2142 (anyBd)
open Found.Pnp2144 (HOut OBAt obB)
open Found.Pnp2145 (NotIn)
open Found.Pnp2146 (IncAt tB_not)
open Found.Pnp2147 (cone_full)

/-- Register R is neither of the two registers the number reader changes besides the position. -/
def Aw (A B R : Nat) : Prop := Nat.beq R A = false /\ Nat.beq R B = false

theorem len_dec2 : forall (M : Nat) (z : List Bool), (decNs2 M z).1.length = M
  | 0, _ => rfl
  | M + 1, z => by
    show (decNs2 M (decB z).2).1.length + 1 = M + 1
    rw [len_dec2 M (decB z).2]

theorem beq_self : forall n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self n

theorem cone_br_run (xs : List (List Bool)) (q : List IIns) (o0 o1 Nc o k k2 Sw S G D Cc Z Pt Nj P T Jr X0 pp C H K t0 oB oC E Out : Nat)
    (a : Nat -> Nat -> Nat) (Wps : Nat -> List Bool)
    (hd : DecBAt q o0 k2 pp Jr (G + 2) o1) (hl : LtCpAt q o1 Jr Nc (G + 1) (G + 4) (G + 2) o Out)
    (hs : ScanAt q o k2 C pp X0 t0 oB oC E) (iS b1 b2 bB bC bE bO c1 c2 d1 d2 : Nat) (hob : OBAt q oB k k2 Sw S G D Cc Z Pt Nj P T Jr X0 pp C H K iS Out a Wps)
    (hin : IncAt q iS k2 pp C H X0 G oC Out b1 b2 bB bC bE bO c1 c2 d1 d2)
    (hpt : Nat.beq pp t0 = false) (hXp : Nat.beq X0 pp = false) (hXt : Nat.beq X0 t0 = false)
    (hpX : Nat.beq pp X0 = false) (htX : Nat.beq t0 X0 = false) (hCp : Nat.beq C pp = false) (hCX : Nat.beq C X0 = false)
    (hCt : Nat.beq C t0 = false) (hpC : Nat.beq pp C = false) (htC : Nat.beq t0 C = false)
    (dj0 : JTDis G Sw D X0 Cc Z Pt Nj) (dj1 : JTDis G Sw D (H + 3) Cc Z Pt Nj) (dp : CDis G S (H + 3) X0 D P T)
    (ho : HOut H G Z D Cc P T Sw S Nj Pt X0) (gZ : forall j, 1 <= j -> j <= 4 -> Nat.beq Z (G + j) = false)
    (ZV : Nat.beq Z (H + 3) = false) (gJ : forall j, 1 <= j -> j <= 4 -> Nat.beq Jr (G + j) = false) (XJ : Nat.beq X0 Jr = false)
    (hp : forall j, 1 <= j -> j <= 4 -> Nat.beq pp (H + j) = false)
    (hc : forall j, 1 <= j -> j <= 4 -> Nat.beq C (H + j) = false)
    (nZ : NotIn pp C X0 t0 Z) (nD : NotIn pp C X0 t0 D) (nCc : NotIn pp C X0 t0 Cc) (nP : NotIn pp C X0 t0 P)
    (nT : NotIn pp C X0 t0 T) (nSw : NotIn pp C X0 t0 Sw) (nS : NotIn pp C X0 t0 S) (nNj : NotIn pp C X0 t0 Nj)
    (nPt : NotIn pp C X0 t0 Pt) (nJr : NotIn pp C X0 t0 Jr)
    (nG : forall j, 1 <= j -> j <= 4 -> NotIn pp C X0 t0 (G + j)) (nH : forall j, 1 <= j -> j <= 4 -> NotIn pp C X0 t0 (H + j))
    (aZ : Aw (G + 2) Jr Z) (aD : Aw (G + 2) Jr D) (aCc : Aw (G + 2) Jr Cc) (aP : Aw (G + 2) Jr P) (aT : Aw (G + 2) Jr T)
    (aSw : Aw (G + 2) Jr Sw) (aS : Aw (G + 2) Jr S) (aNj : Aw (G + 2) Jr Nj) (aPt : Aw (G + 2) Jr Pt) (aC : Aw (G + 2) Jr C)
    (aX : Aw (G + 2) Jr X0) (at0 : Aw (G + 2) Jr t0) (aNc : Aw (G + 2) Jr Nc) (aH : forall j, 1 <= j -> j <= 4 -> Aw (G + 2) Jr (H + j))
    (hpG : Nat.beq pp (G + 2) = false) (hNp : Nat.beq Nc pp = false) (hJN : Nat.beq Jr Nc = false) (gN : forall j, 1 <= j -> j <= 4 -> Nat.beq Nc (G + j) = false)
    (Pv W nJ Lp B L Nn : Nat) (hL : forall r e, (Wps (2 * r + e)).length <= L) (z lp : List Bool) (x : Nat -> List Bool)
    (hZ : x Z = []) (hD : x D = []) (hC : x Cc = []) (hP0 : x P = []) (hT0 : x T = [])
    (g1 : x (G + 1) = []) (g2 : x (G + 2) = []) (g3 : x (G + 3) = []) (g4 : x (G + 4) = [])
    (x1 : x (H + 1) = []) (x2 : x (H + 2) = []) (x3 : x (H + 3) = []) (x4 : x (H + 4) = [])
    (hSw : x Sw = onesL W) (hS : x S = onesL W) (hN : x Nj = onesL nJ) (hPt : binV (x Pt) = Pv)
    (hLp : (x Pt).length + nJ * W <= Lp) (hJ0 : x Jr = []) (hNc : binV (x Nc) = Nn + 1)
    (hpp : x pp = lp) (hP : Pos xs k2 (binV lp) z) (hB : lp.length + z.length <= B) (hCM : x C = onesL (Nn + 3))
    (hX0 : x X0 = []) (ht0 : x t0 = []) :
    Exists fun N => Exists fun y => IRuns xs q N o0 x
      (tB (!(ltB (vR (decB z).1) (Nn + 1) && Nat.beq (decNs2 (Nn + 3) (decB z).2).1.length (Nn + 3)) ||
        !(coneB (prP K (Cof xs k W W Wps)) (jOff (jAny xs k Pv W nJ)) (vR (decB z).1) (decNs2 (Nn + 3) (decB z).2).1)) Out E) y /\
      (forall i, NotIn pp C X0 t0 i -> Aw (G + 2) Jr i -> y i = x i) /\
      N <= (z.length + 1) * (12 * B + 30) + (9 * (B + (x Nc).length) + 6 + ((Nn + 3) * (1 + (B + 1) * (12 * B + 30) +
        (obB B B W Lp nJ L K (Nn + 3) + anyBd B (Nn + 3) (18 * B + 6)) + (B + 1)) + 1)) := by
  have l1 : 1 <= 1 := Nat.le_refl 1
  have l2 : 1 <= 2 := Nat.le_of_ble_eq_true rfl
  have l4 : 1 <= 4 := Nat.le_of_ble_eq_true rfl
  have u2 : 2 <= 4 := Nat.le_of_ble_eq_true rfl
  have u4 : 4 <= 4 := Nat.le_refl 4
  have l3 : 1 <= 3 := Nat.le_of_ble_eq_true rfl
  have u3 : 3 <= 4 := Nat.le_of_ble_eq_true rfl
  have jt : Nat.beq Jr (G + 2) = false := gJ 2 l2 u2
  have jp : Nat.beq Jr pp = false := nJr.1
  obtain ⟨N1, y1, lq, kb1, R1, q1, Q1, L1, tt1, dd1, kk1⟩ := decb_run xs q o0 k2 pp Jr (G + 2) o1 hd hpG jp jt (hcd' _ _ jp)
    (hcd' _ _ jt) B z x lp [] hpp g2 hJ0 hP hB
  have fr1 : forall R, Nat.beq R pp = false -> Aw (G + 2) Jr R -> y1 R = x R := fun R a w => kk1 R a w.1 w.2 w.2
  have g1A : Aw (G + 2) Jr (G + 1) := ⟨hcd' _ _ (gg G 2 1 (Nat.le_of_ble_eq_true rfl)), hcd' _ _ (gJ 1 l1 l4)⟩
  have g3A : Aw (G + 2) Jr (G + 3) := ⟨gg G 3 2 (Nat.le_of_ble_eq_true rfl), hcd' _ _ (gJ 3 l3 u3)⟩
  have g4A : Aw (G + 2) Jr (G + 4) := ⟨gg G 4 2 (Nat.le_of_ble_eq_true rfl), hcd' _ _ (gJ 4 l4 u4)⟩
  have lJ : (y1 Jr).length <= B := by
    rw [dd1, len_rev]
    exact Nat.le_trans (len_decB z) (Nat.le_trans (Nat.le_add_left _ _) hB)
  obtain ⟨N2, y2, kb2, R2, e2⟩ := lt_id xs q o1 Jr Nc (G + 1) (G + 4) (G + 2) o Out hl hJN (gJ 1 l1 l4) (gJ 4 l4 u4) jt
    (gN 1 l1 l4) (gN 4 l4 u4) (gN 2 l2 u2) (hcd' _ _ (gg G 4 1 (Nat.le_of_ble_eq_true rfl)))
    (hcd' _ _ (gg G 2 1 (Nat.le_of_ble_eq_true rfl))) (gg G 4 2 (Nat.le_of_ble_eq_true rfl)) y1
    (by rw [fr1 (G + 1) (nG 1 l1 l4).1 g1A]; exact g1) (by rw [fr1 (G + 4) (nG 4 l4 u4).1 g4A]; exact g4) tt1
  have yJ : binV (y1 Jr) = vR (decB z).1 := by rw [dd1]; rfl
  have yN : y1 Nc = x Nc := fr1 Nc hNp aNc
  rw [yJ, yN, hNc] at R2
  rw [yN] at kb2
  have b12 : N1 + N2 <= (z.length + 1) * (12 * B + 30) + (9 * (B + (x Nc).length) + 6) :=
    Nat.add_le_add (Nat.le_trans kb1 (Nat.mul_le_mul_right _ (Nat.le_refl _)))
      (Nat.le_trans kb2 (Nat.add_le_add_right (Nat.mul_le_mul_left 9 (Nat.add_le_add_right lJ _)) 6))
  have f12 : forall i, NotIn pp C X0 t0 i -> Aw (G + 2) Jr i -> y2 i = x i := fun i n w => by rw [e2 i]; exact fr1 i n.1 w
  have R12 := iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2
  cases cl : ltB (vR (decB z).1) (Nn + 1) with
  | false =>
    rw [cl] at R12
    refine ⟨N1 + N2, y2, ?_, f12, Nat.le_trans b12 (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩
    exact R12
  | true =>
    rw [cl] at R12
    have fy : forall R, NotIn pp C X0 t0 R -> Aw (G + 2) Jr R -> y2 R = x R := f12
    obtain ⟨N3, y3, R3, o3, t3, lp3, lX3, lC3, kb3⟩ := cone_full xs q o k k2 Sw S G D Cc Z Pt Nj P T Jr X0 pp C H K t0 oB oC E Out a Wps
      hs iS b1 b2 bB bC bE bO c1 c2 d1 d2 hob hin hpt hXp hXt hpX htX hCp hCX hCt hpC htC dj0 dj1 dp ho gZ ZV gJ XJ hp hc
      nZ nD nCc nP nT nSw nS nNj nPt nJr nG nH Pv W nJ Lp B B L (Nn + 3) hL (decB z).2 lq y2
      (by rw [fy Z nZ aZ]; exact hZ) (by rw [fy D nD aD]; exact hD) (by rw [fy Cc nCc aCc]; exact hC) (by rw [fy P nP aP]; exact hP0) (by rw [fy T nT aT]; exact hT0)
      (by rw [fy (G + 1) (nG 1 l1 l4) g1A]; exact g1) (by rw [e2 (G + 2)]; exact tt1) (by rw [fy (G + 3) (nG 3 l3 u3) g3A]; exact g3)
      (by rw [fy (G + 4) (nG 4 l4 u4) g4A]; exact g4)
      (by rw [fy (H + 1) (nH 1 l1 l4) (aH 1 l1 l4)]; exact x1) (by rw [fy (H + 2) (nH 2 l2 u2) (aH 2 l2 u2)]; exact x2)
      (by rw [fy (H + 3) (nH 3 l3 u3) (aH 3 l3 u3)]; exact x3) (by rw [fy (H + 4) (nH 4 l4 u4) (aH 4 l4 u4)]; exact x4)
      (by rw [fy Sw nSw aSw]; exact hSw) (by rw [fy S nS aS]; exact hS) (by rw [fy Nj nNj aNj]; exact hN) (by rw [fy Pt nPt aPt]; exact hPt)
      (by rw [fy Pt nPt aPt]; exact hLp) (by rw [e2 Jr]; exact lJ) (by rw [e2 pp]; exact q1) Q1 L1
      (by rw [e2 C, fr1 C (hcd' _ _ hpC) aC]; exact hCM) (by rw [e2 X0, fr1 X0 hXp aX]; exact hX0)
      (by rw [e2 t0, fr1 t0 (hcd' _ _ hpt) at0]; exact ht0)
    rw [e2 Jr, yJ] at R3
    refine ⟨N1 + N2 + N3, y3, ?_, fun i n w => by rw [o3 i n.1 n.2.1 n.2.2.1 n.2.2.2]; exact f12 i n w, ?_⟩
    · rw [len_dec2, beq_self]
      show IRuns xs q (N1 + N2 + N3) o0 x
        (tB (!(coneB (prP K (Cof xs k W W Wps)) (jOff (jAny xs k Pv W nJ)) (vR (decB z).1) (decNs2 (Nn + 3) (decB z).2).1)) Out E) y3
      rw [tB_not]
      exact iruns_seq xs q (N1 + N2) N3 _ _ _ _ _ _ R12 R3
    · exact Nat.le_trans (Nat.add_le_add b12 kb3) (Nat.le_of_eq (Nat.add_assoc _ _ _))

end Found.Pnp2148

#print axioms Found.Pnp2148.len_dec2
#print axioms Found.Pnp2148.beq_self
#print axioms Found.Pnp2148.cone_br_run

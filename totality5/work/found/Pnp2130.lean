/-
  T330 piece 2130. found/Pnp2130 -- the whole last-toucher test name (route (a)-2, concrete checker H10 step
  (v), part (E6) F4): the name of a last-toucher test after its two head bits is r and e in unary, then j
  and w' in binary (dZ3, Pnp2118). LckSelAt chooses the branch of r among K (USelAt, Pnp2119; r >= K
  goes to Acc), then the branch of e among 2 (e >= 2 goes to Acc), and runs the branch BrAt for (r, e)
  (Pnp2129). lck_sel_run: the run ends at Acc exactly when the last-toucher test value of chkT
  (Pnp2108), !(r < K and e < 2) || lckZ ... r e j w', is true, and at Rej otherwise, keeping every
  register outside the branch registers, the position register and Wr.

  ltB_ge, LckSelAt, lck_sel_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2129
import found.Pnp2119

namespace Found.Pnp2130

set_option autoImplicit false

open Found.Pnp774 (IIns binV inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL Keep)
open Found.Pnp1289 (hcd')
open Found.Pnp2098 (ltB ltB_of)
open Found.Pnp2109 (decB getN)
open Found.Pnp2114 (Pos revOnto)
open Found.Pnp2115 (decNs2)
open Found.Pnp2118 (decU)
open Found.Pnp2119 (USelAt ut ut_lt ut_ge usel_run)
open Found.Pnp2123 (tB)
open Found.Pnp2126 (Dis)
open Found.Pnp2127 (LDis)
open Found.Pnp2129 (BrAt PDis brB br_run)

theorem ltB_ge (a b : Nat) (h : b <= a) : ltB a b = false := Found.Pnp1315.ble_ff (a + 1) b (Nat.lt_succ_of_le h)

structure LckSelAt (q : List IIns) (o k k2 pp Sw Ss G J P U Nr Jk H T Wr K Acc Rej : Nat) (psK Wps : Nat -> List Bool)
    (Tr : Nat -> Nat) (Te : Nat -> Nat -> Nat) : Prop where
  s0 : USelAt q o k2 pp (G + 2) K Tr Acc
  s1 : forall i, i < K -> USelAt q (Tr i) k2 pp (G + 2) 2 (Te i) Acc
  br : forall i e, i < K -> e < 2 -> Exists fun o1 => Exists fun oL => Exists fun o1' => Exists fun o2' => Exists fun o3 =>
    Exists fun oF => Exists fun oF1 => Exists fun oT => Exists fun oT1 => Exists fun oT2 => Exists fun oT3 => Exists fun oT4 =>
      BrAt q (Te i e) k k2 pp Sw Ss G J P U Nr Jk H T Wr i e o1 oL o1' o2' o3 oF oF1 oT oT1 oT2 oT3 oT4 Acc Rej psK Wps

/-- The value of the last-toucher test named by the bits z after the two head bits. -/
def lckV (xs : List (List Bool)) (k : Nat) (psK Wps : Nat -> List Bool) (s W K : Nat) (z : List Bool) : Bool :=
  !(ltB (decU z).1 K && ltB (decU (decU z).2).1 2) || Found.Pnp2101.lckZ xs k psK Wps s W (decU z).1 (decU (decU z).2).1
    (getN (decNs2 2 (decU (decU z).2).2).1 0) (getN (decNs2 2 (decU (decU z).2).2).1 1)

/-- The step bound. -/
def selB (B W s : Nat) (psK Wps : Nat -> List Bool) (z : List Bool) : Nat :=
  (B + 1) * (12 * B + 30) + ((B + 1) * (12 * B + 30) + ((B + 1) * (12 * B + 30) + ((B + 1) * (12 * B + 30) +
    brB (revOnto (decB (decU (decU z).2).2).1 []).length (revOnto (decB (decB (decU (decU z).2).2).2).1 []).length W s
      (decU (decU z).2).1 (Wps (2 * (decU z).1 + (decU (decU z).2).1)).length (psK (decU z).1).length)))

theorem lck_sel_run (xs : List (List Bool)) (q : List IIns) (o k k2 pp Sw Ss G J P U Nr Jk H T Wr K Acc Rej : Nat)
    (psK Wps : Nat -> List Bool) (Tr : Nat -> Nat) (Te : Nat -> Nat -> Nat)
    (he : LckSelAt q o k k2 pp Sw Ss G J P U Nr Jk H T Wr K Acc Rej psK Wps Tr Te)
    (d : LDis G J P U Nr Jk H Sw Ss) (dd : Dis G T Ss Sw Jk U Wr Nr H) (dp : PDis G pp J P U Nr Jk H Sw Ss T Wr)
    (hWJ : Nat.beq Wr J = false) (hWP : Nat.beq Wr P = false) (hTJ : Nat.beq T J = false) (hTP : Nat.beq T P = false)
    (hTN : Nat.beq T Nr = false)
    (s W B : Nat) (z l : List Bool) (x : Nat -> List Bool) (hpos : x pp = l) (hP0 : Pos xs k2 (binV l) z) (hB : l.length + z.length <= B)
    (hJ : x J = []) (hWr : x Wr = []) (hW : x Sw = onesL W) (hS : x Ss = onesL s) (hP : x P = []) (hU : x U = [])
    (hN : x Nr = []) (hK : x Jk = []) (hH : x H = []) (hT : x T = [])
    (h1 : x (G + 1) = []) (h2 : x (G + 2) = []) (h3 : x (G + 3) = []) (h4 : x (G + 4) = []) :
    Exists fun N => Exists fun y => IRuns xs q N o x (tB (lckV xs k psK Wps s W K z) Acc Rej) y /\
      (forall i, (forall j, 1 <= j -> j <= 4 -> Nat.beq i (G + j) = false) -> Nat.beq i J = false -> Nat.beq i P = false ->
        Nat.beq i U = false -> Nat.beq i Nr = false -> Nat.beq i Jk = false -> Nat.beq i H = false -> Nat.beq i Sw = false ->
        Nat.beq i Ss = false -> Nat.beq i pp = false -> Nat.beq i Wr = false -> y i = x i) /\
      N <= selB B W s psK Wps z := by
  have l2 : 1 <= 2 := Nat.le_of_ble_eq_true rfl
  have u2 : 2 <= 4 := Nat.le_of_ble_eq_true rfl
  have pt : Nat.beq pp (G + 2) = false := dp.g 2 l2 u2
  have C : (z.length + 1) * (12 * B + 30) <= (B + 1) * (12 * B + 30) :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.le_trans (Nat.le_add_left _ _) hB) 1)
  have top : forall a, a <= (B + 1) * (12 * B + 30) -> a <= selB B W s psK Wps z := fun a h => Nat.le_trans h (Nat.le_add_right _ _)
  have kp : forall (y0 y : Nat -> List Bool), Keep pp (G + 2) y0 y -> forall i, (forall j, 1 <= j -> j <= 4 -> Nat.beq i (G + j) = false) ->
      Nat.beq i pp = false -> y i = y0 i := fun _ _ k i hG a => k i a (hG 2 l2 u2)
  have l1' : 1 <= 1 := Nat.le_refl 1
  have l3 : 1 <= 3 := Nat.le_of_ble_eq_true rfl
  have l4 : 1 <= 4 := Nat.le_of_ble_eq_true rfl
  have u3 : 3 <= 4 := Nat.le_of_ble_eq_true rfl
  have u4 : 4 <= 4 := Nat.le_refl 4
  obtain ⟨N1, y1, l1, b1, R1, p1, P1, t1, k1⟩ := usel_run xs q o k2 pp (G + 2) K Tr Acc he.s0 pt B z 0 x l (Nat.zero_le _) hpos h2 hP0 hB
  rw [Nat.zero_add] at R1 P1
  cases Found.Pnp2092.lt_or_ge' (decU z).1 K with
  | inr hge =>
    rw [ut_ge K Tr Acc _ hge] at R1
    have v : lckV xs k psK Wps s W K z = true := by
      show (!(ltB (decU z).1 K && _) || _) = true
      rw [ltB_ge _ _ hge]; rfl
    rw [v]
    exact ⟨N1, y1, R1, fun i hG _ _ _ _ _ _ _ _ a _ => kp x y1 k1 i hG a, top _ (Nat.le_trans b1 C)⟩
  | inl hr =>
    rw [ut_lt K Tr Acc _ hr] at R1
    obtain ⟨Q1, L1⟩ := P1 hr
    obtain ⟨N2, y2, l2', b2, R2, p2, P2, t2, kq2⟩ := usel_run xs q (Tr (decU z).1) k2 pp (G + 2) 2 (Te (decU z).1) Acc (he.s1 _ hr) pt B
      _ 0 y1 l1 (Nat.zero_le _) p1 t1 Q1 L1
    rw [Nat.zero_add] at R2 P2
    have C2 : ((decU z).2.length + 1) * (12 * B + 30) <= (B + 1) * (12 * B + 30) :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.le_trans (Nat.le_add_left _ _) L1) 1)
    have R12 := iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2
    have k12 : forall i, (forall j, 1 <= j -> j <= 4 -> Nat.beq i (G + j) = false) -> Nat.beq i pp = false -> y2 i = x i :=
      fun i hG a => by rw [kp y1 y2 kq2 i hG a, kp x y1 k1 i hG a]
    cases Found.Pnp2092.lt_or_ge' (decU (decU z).2).1 2 with
    | inr hge =>
      rw [ut_ge 2 (Te (decU z).1) Acc _ hge] at R12
      have v : lckV xs k psK Wps s W K z = true := by
        show (!(ltB (decU z).1 K && ltB (decU (decU z).2).1 2) || _) = true
        rw [ltB_of hr, ltB_ge _ _ hge]; rfl
      rw [v]
      exact ⟨N1 + N2, y2, R12, fun i hG _ _ _ _ _ _ _ _ a _ => k12 i hG a,
        Nat.le_trans (Nat.add_le_add (Nat.le_trans b1 C) (Nat.le_trans b2 C2)) (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩
    | inl he2 =>
      rw [ut_lt 2 (Te (decU z).1) Acc _ he2] at R12
      obtain ⟨Q2, L2⟩ := P2 he2
      obtain ⟨o1, oL, o1', o2', o3, oF, oF1, oT, oT1, oT2, oT3, oT4, hb⟩ := he.br _ _ hr he2
      have kk : forall i, Nat.beq i pp = false -> Nat.beq i (G + 2) = false -> y2 i = x i :=
        fun i a b => by rw [kq2 i a b, k1 i a b]
      have g21 : Nat.beq (G + 1) (G + 2) = false := hcd' _ _ (Found.Pnp2121.gg G 2 1 (Nat.le_of_ble_eq_true rfl))
      have g32 : Nat.beq (G + 3) (G + 2) = false := Found.Pnp2121.gg G 3 2 (Nat.le_of_ble_eq_true rfl)
      have g42 : Nat.beq (G + 4) (G + 2) = false := Found.Pnp2121.gg G 4 2 (Nat.le_of_ble_eq_true rfl)
      obtain ⟨N3, y3, R3, k3, b3⟩ := br_run xs q (Te (decU z).1 (decU (decU z).2).1) k k2 pp Sw Ss G J P U Nr Jk H T Wr (decU z).1 (decU (decU z).2).1
        o1 oL o1' o2' o3 oF oF1 oT oT1 oT2 oT3 oT4 Acc Rej psK Wps hb d dd dp hWJ hWP hTJ hTP hTN s W B _ l2' y2 p2 Q2 L2
        (by rw [kk J (hcd' _ _ dp.pJ) (d.gJ 2 l2 u2)]; exact hJ)
        (by rw [kk Wr (hcd' _ _ dp.pR) (dd.gWr 2 l2 u2)]; exact hWr)
        (by rw [kk Sw (hcd' _ _ dp.pW) (d.gW 2 l2 u2)]; exact hW)
        (by rw [kk Ss (hcd' _ _ dp.pS) (d.gS 2 l2 u2)]; exact hS)
        (by rw [kk P (hcd' _ _ dp.pP) (d.gP 2 l2 u2)]; exact hP)
        (by rw [kk U (hcd' _ _ dp.pU) (d.gU 2 l2 u2)]; exact hU)
        (by rw [kk Nr (hcd' _ _ dp.pN) (d.gN 2 l2 u2)]; exact hN)
        (by rw [kk Jk (hcd' _ _ dp.pK) (d.gK 2 l2 u2)]; exact hK)
        (by rw [kk H (hcd' _ _ dp.pH) (d.gH 2 l2 u2)]; exact hH)
        (by rw [kk T (hcd' _ _ dp.pT) (dd.gT 2 l2 u2)]; exact hT)
        (by rw [kk (G + 1) (hcd' _ _ (dp.g 1 l1' l4)) g21]; exact h1) t2
        (by rw [kk (G + 3) (hcd' _ _ (dp.g 3 l3 u3)) g32]; exact h3)
        (by rw [kk (G + 4) (hcd' _ _ (dp.g 4 l4 u4)) g42]; exact h4)
      have v : lckV xs k psK Wps s W K z = Found.Pnp2101.lckZ xs k psK Wps s W (decU z).1 (decU (decU z).2).1
          (getN (decNs2 2 (decU (decU z).2).2).1 0) (getN (decNs2 2 (decU (decU z).2).2).1 1) := by
        show (!(ltB (decU z).1 K && ltB (decU (decU z).2).1 2) || _) = _
        rw [ltB_of hr, ltB_of he2]; rfl
      rw [v]
      refine ⟨N1 + N2 + N3, y3, iruns_seq xs q (N1 + N2) N3 _ _ _ _ _ _ R12 R3, ?_, ?_⟩
      · intro i hG a b c f g hh w s' pi wi
        rw [k3 i hG a b c f g hh w s' pi wi]
        exact kk i pi (hG 2 l2 u2)
      · rw [Nat.add_assoc]
        exact Nat.add_le_add (Nat.le_trans b1 C) (Nat.add_le_add (Nat.le_trans b2 C2) (Nat.le_trans b3
          (Nat.add_le_add_left (Nat.add_le_add_left (Nat.le_refl _) _) _)))

end Found.Pnp2130

#print axioms Found.Pnp2130.ltB_ge
#print axioms Found.Pnp2130.lck_sel_run

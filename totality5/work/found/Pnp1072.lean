/-
  T330 piece 1072. found/Pnp1072 -- the round bound of the pc check from the program (route (a)-2,
  route R1, the time count (viii): with K = |P| + costP P, every record at a place of P has its
  pc, costP p1, costF (flds ins) and lenF (flds ins) at most K and its next pc at most 2 K + 1, so
  the step bounds bB and lB of Pnp1056 and Pnp1061 are at most the same expressions with K in
  place of each of them (bBK, jK); then J = jK P and Q = qK P w (the round bound with pc and mm at
  most w) meet the round conditions of Pnp1064, Pnp1069 and Pnp1070; the bounds are written
  unexpanded so that every step is a monotone substitution).

  np_le: the next pc is at most pc + 1 + costF (flds ins). lenF_le: lenF <= costF. kBK, bBK, jK,
  qK: the bounds. round_ok: the hypothesis hQ of Pnp1070. q2_ok: 40 w + 32 <= Q.
    * le12, lenF_le, fld_le, np_le, kBK, bBK, jK, qK, plen, place_le, kB_le, round_ok, q2_ok.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1061
import found.Pnp1048

namespace Found.Pnp1072

open Found.Pnp774 (IIns)
open Found.Pnp786 (nextPc)
open Found.Pnp843 (lenF costF)
open Found.Pnp844 (flds)
open Found.Pnp847 (costP)
open Found.Pnp1056 (bB)
open Found.Pnp1061 (lB)

theorem le12 (a : Nat) : a <= 12 * a + 10 := Nat.le_trans (Nat.le_add_right a 10)
  (Nat.add_le_add_right (Nat.le_trans (Nat.le_of_eq (Nat.one_mul a).symm) (Nat.mul_le_mul_right a (Nat.le_of_ble_eq_true rfl))) 10)

theorem lenF_le : forall l : List Nat, lenF l <= costF l
  | [] => Nat.le_refl 0
  | a :: l => by
    show a + 1 + lenF l <= 12 * a + 10 + costF l
    refine Nat.add_le_add ?_ (lenF_le l)
    have h12 : a <= 12 * a := Nat.le_trans (Nat.le_of_eq (Nat.one_mul a).symm) (Nat.mul_le_mul_right a (Nat.le_of_ble_eq_true rfl))
    exact Nat.add_le_add h12 (Nat.le_of_ble_eq_true rfl)

theorem fld_le (a : Nat) (l : List Nat) : a <= costF (a :: l) :=
  Nat.le_trans (le12 a) (Nat.le_add_right _ _)

theorem np_le (pc : Nat) (ov : Option Bool) : forall ins : IIns, nextPc pc ov (some ins) <= pc + 1 + costF (flds ins)
  | .base (.push _ _) => Nat.le_add_right _ _
  | .base (.jmp l) => Nat.le_trans (fld_le l []) (Nat.le_add_left _ _)
  | .base (.pop r e z w) => by
    have h1 : e <= costF [r, e, z, w] := Nat.le_trans (fld_le e [z, w]) (Nat.le_add_left _ _)
    have h2 : z <= costF [r, e, z, w] :=
      Nat.le_trans (Nat.le_trans (fld_le z [w]) (Nat.le_add_left _ _)) (Nat.le_add_left _ _)
    have h3 : w <= costF [r, e, z, w] :=
      Nat.le_trans (Nat.le_trans (Nat.le_trans (fld_le w []) (Nat.le_add_left _ _)) (Nat.le_add_left _ _))
        (Nat.le_add_left _ _)
    cases ov with
    | none => exact Nat.le_trans h1 (Nat.le_add_left _ _)
    | some b => cases b with
      | false => exact Nat.le_trans h2 (Nat.le_add_left _ _)
      | true => exact Nat.le_trans h3 (Nat.le_add_left _ _)
  | .rdx k i e z w => by
    have h1 : e <= costF [k, i, e, z, w] :=
      Nat.le_trans (Nat.le_trans (fld_le e [z, w]) (Nat.le_add_left _ _)) (Nat.le_add_left _ _)
    have h2 : z <= costF [k, i, e, z, w] :=
      Nat.le_trans (Nat.le_trans (Nat.le_trans (fld_le z [w]) (Nat.le_add_left _ _)) (Nat.le_add_left _ _))
        (Nat.le_add_left _ _)
    have h3 : w <= costF [k, i, e, z, w] :=
      Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (fld_le w []) (Nat.le_add_left _ _))
        (Nat.le_add_left _ _)) (Nat.le_add_left _ _)) (Nat.le_add_left _ _)
    cases ov with
    | none => exact Nat.le_trans h1 (Nat.le_add_left _ _)
    | some b => cases b with
      | false => exact Nat.le_trans h2 (Nat.le_add_left _ _)
      | true => exact Nat.le_trans h3 (Nat.le_add_left _ _)

def kBK (K : Nat) : Nat := 9 + K + 7 * (K + 1 + K) + 7 * K + 6
def bBK (K : Nat) : Nat := 7 * K + K + 34 + kBK K + 5 * (K + 1) + (K + 1)
def jK (P : List IIns) : Nat := 7 * (7 * (7 * (P.length + costP P) + (P.length + costP P) + 3) + 30) + kBK (P.length + costP P)
def qK (P : List IIns) (w : Nat) : Nat := 26 * w + 15 * w + 31 + (jK P + bBK (P.length + costP P)) + 2

theorem plen (p1 p2 : List IIns) (ins : IIns) : (p1 ++ ins :: p2).length = p1.length + (p2.length + 1) := by
  rw [Found.Pnp650.len_app]
  rfl

/-- Every quantity of a record at a place is at most K. -/
theorem place_le (P p1 p2 : List IIns) (ins : IIns) (hP : P = p1 ++ ins :: p2) :
    p1.length <= P.length + costP P /\ costP p1 <= P.length + costP P /\ costF (flds ins) <= P.length + costP P := by
  have hA : P.length = p1.length + (p2.length + 1) := by rw [hP]; exact plen p1 p2 ins
  have hC : costP P = costP p1 + (costF (flds ins) + 41 + costP p2) := by rw [hP, Found.Pnp1048.costP_app]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hA, Nat.add_assoc]; exact Nat.le_add_right _ _
  · rw [hC]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  · rw [hC]
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ (costP p2)))
      (Nat.le_trans (Nat.le_add_left _ (costP p1)) (Nat.le_add_left _ _))

theorem kB_le (a cf nx K : Nat) (ha : a <= K) (hc : cf <= K) (hn : nx <= a + 1 + cf) :
    9 + cf + 7 * nx + 7 * a + 6 <= kBK K :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hc 9)
    (Nat.mul_le_mul_left 7 (Nat.le_trans hn (Nat.add_le_add (Nat.add_le_add_right ha 1) hc))))
    (Nat.mul_le_mul_left 7 ha)) 6

theorem round_ok (P : List IIns) (w pc : Nat) (ov : Option Bool) (p1 : List IIns) (ins : IIns) (p2 : List IIns) (mm : Nat)
    (hP : P = p1 ++ ins :: p2) (_hp : pc = p1.length) (hw : w = pc + mm) :
    26 * pc + 15 * mm + 31 + (jK P + bB p1 ins ov) + 2 <= qK P w /\ lB p1 ins ov <= jK P := by
  obtain ⟨ha, hc1, hcf⟩ := place_le P p1 p2 ins hP
  have hk : Found.Pnp1055.kB ins p1.length ov <= kBK (P.length + costP P) :=
    kB_le _ _ _ _ ha hcf (np_le _ ov ins)
  have hb : bB p1 ins ov <= bBK (P.length + costP P) :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 7 ha) hc1) 34) hk)
      (Nat.mul_le_mul_left 5 (Nat.add_le_add_right (Nat.le_trans (lenF_le _) hcf) 1))) (Nat.add_le_add_right ha 1)
  have hl : lB p1 ins ov <= jK P :=
    Nat.add_le_add (Nat.mul_le_mul_left 7 (Nat.add_le_add_right (Nat.mul_le_mul_left 7
      (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 7 ha) hc1) 3)) 30)) hk
  have hpw : pc <= w := Nat.le.intro hw.symm
  have hmw : mm <= w := Nat.le.intro ((Nat.add_comm _ _).trans hw.symm)
  exact ⟨Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 26 hpw)
    (Nat.mul_le_mul_left 15 hmw)) 31) (Nat.add_le_add_left hb _)) 2, hl⟩

theorem q2_ok (P : List IIns) (w : Nat) : 40 * w + 32 <= qK P w := by
  have e : 26 * w + 15 * w = 40 * w + w := by lib_nat
  show 40 * w + 32 <= 26 * w + 15 * w + 31 + (jK P + bBK (P.length + costP P)) + 2
  rw [e]
  have e2 : 40 * w + w + 31 + (jK P + bBK (P.length + costP P)) + 2 = (40 * w + 32) + (w + 1 + (jK P + bBK (P.length + costP P))) := by
    lib_nat
  rw [e2]
  exact Nat.le_add_right _ _

end Found.Pnp1072

#print axioms Found.Pnp1072.le12
#print axioms Found.Pnp1072.lenF_le
#print axioms Found.Pnp1072.fld_le
#print axioms Found.Pnp1072.np_le
#print axioms Found.Pnp1072.plen
#print axioms Found.Pnp1072.place_le
#print axioms Found.Pnp1072.kB_le
#print axioms Found.Pnp1072.round_ok
#print axioms Found.Pnp1072.q2_ok

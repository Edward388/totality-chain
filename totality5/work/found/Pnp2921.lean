/-
  T330 piece 2921. found/Pnp2921 -- cell 3, step C2e-3d: the long-division step as a register run.
  After the adder, divS pops the top bit of S. A zero (phSub, 48 -> 68) means m <= v: push the zero back, turn S over
  onto R and empty B, so R holds the low bits of v - m. A one (phKeep, 48 -> 68) means v < m: empty S and turn B
  over twice onto R, so R holds v. div_run puts the four phases together: from R = (b :: r1) ++ [false] (r1 of W bits,
  val r1 < m) it stops at 68 within 25 W + 38 steps with R = r1' ++ [false], val r1' = red m (2 val r1 + b), the
  scratch registers empty and the constant restored. This is one step of modL (Pnp2916) on registers.
    * phSub, phKeep, last_false, div_run.
  CIC dependence: none.
-/
import found.Pnp2916
import found.Pnp2919
import found.Pnp2920
import found.Pnp2907
import lib.Semi
namespace Found.Pnp2921
set_option autoImplicit false
open Found.Pnp20 (Ins upd nthI revApp upd_same upd_other)
open Found.Pnp2879 (RunsI runsI_seq run1I_jmp run1I_pop0 run1I_pop1 run1I_popE run1I_push)
open Found.Pnp2872 (addBits)
open Found.Pnp2873 (bv val pow_succ2)
open Found.Pnp2907 (clr_run)
open Found.Pnp2917 (notL len_notL)
open Found.Pnp2918 (mv1_run)
open Found.Pnp2919 (val_snoc split_last revApp_snoc step_msb)
open Found.Pnp2920 (divS rr rr0 lenR len_snoc phA phB)
open Found.Pnp2916 (red sub_of_add)

/-- **A zero on top of S: R gets the low bits of v - m.** -/
theorem phSub (W : Nat) (L0 B0 : List Bool) (hL : L0.length = W) (hB : B0.length = W + 1) (x : Nat -> List Bool)
    (h27 : x 27 = false :: revApp L0 []) (h21 : x 21 = []) (h24 : x 24 = B0) :
    Exists fun y : Nat -> List Bool => RunsI divS (4 * W + 9) 48 x 68 y /\ y 21 = L0 ++ [false] /\ y 24 = [] /\
      y 27 = [] /\ (forall i, Nat.beq i 21 = false -> Nat.beq i 24 = false -> Nat.beq i 27 = false -> y i = x i) := by
  have q1 := run1I_pop0 divS 48 27 49 49 57 rfl x _ h27
  let x1 := upd x 27 (revApp L0 [])
  have q2 := run1I_push divS 49 27 false rfl x1
  let x2 := upd x1 27 (false :: x1 27)
  have c27 : x2 27 = false :: revApp L0 [] := by
    show upd x1 27 _ 27 = _
    rw [upd_same]
    show false :: upd x 27 _ 27 = _
    rw [upd_same]
  have o2 : forall i, Nat.beq i 27 = false -> x2 i = x i := fun i hi => by
    show upd x1 27 _ i = _
    rw [upd_other _ 27 i _ hi]
    exact upd_other x 27 i _ hi
  have ⟨x3, q3, d27, d21, dO⟩ := mv1_run divS 50 27 21 rfl rfl rfl rfl rfl rfl _ x2 c27
  rw [o2 21 rfl, h21] at d21
  have e21 : x3 21 = L0 ++ [false] := by
    rw [d21]
    exact rr L0 [] [false]
  have ⟨x4, q4, f24, fO⟩ := clr_run divS 55 24 rfl B0 x3 ((dO 24 rfl rfl).trans ((o2 24 rfl).trans h24))
  have q5 := run1I_jmp divS 56 68 rfl x4
  have all := runsI_seq _ _ 1 48 56 68 x x4 x4 (runsI_seq _ _ _ 48 55 56 x x3 x4
    (runsI_seq _ _ _ 48 50 55 x x2 x3 (runsI_seq _ 1 1 48 49 50 x x1 x2 q1 q2) q3) q4) q5
  have L1 : (false :: revApp L0 []).length = W + 1 := by
    show (revApp L0 []).length + 1 = W + 1
    rw [lenR, hL]
  rw [L1, hB] at all
  have e : 1 + 1 + (3 * (W + 1) + 1) + (W + 1 + 1) + 1 = 4 * W + 9 := by lib_nat
  rw [e] at all
  refine ⟨x4, all, ?_, f24, ?_, ?_⟩
  · rw [fO 21 rfl]; exact e21
  · rw [fO 27 rfl]; exact d27
  · intro i i21 i24 i27
    rw [fO i i24, dO i i27 i21, o2 i i27]

/-- **A one on top of S: R gets v back from B.** -/
theorem phKeep (W : Nat) (L0 B0 : List Bool) (hL : L0.length = W) (hB : B0.length = W + 1) (x : Nat -> List Bool)
    (h27 : x 27 = true :: revApp L0 []) (h21 : x 21 = []) (h22 : x 22 = []) (h24 : x 24 = B0) :
    Exists fun y : Nat -> List Bool => RunsI divS (7 * W + 10) 48 x 68 y /\ y 21 = B0 /\ y 22 = [] /\ y 24 = [] /\
      y 27 = [] /\ (forall i, Nat.beq i 21 = false -> Nat.beq i 22 = false -> Nat.beq i 24 = false ->
        Nat.beq i 27 = false -> y i = x i) := by
  have q1 := run1I_pop1 divS 48 27 49 49 57 rfl x _ h27
  let x1 := upd x 27 (revApp L0 [])
  have o1 : forall i, Nat.beq i 27 = false -> x1 i = x i := fun i hi => upd_other x 27 i _ hi
  have ⟨x2, q2, c27, cO⟩ := clr_run divS 57 27 rfl _ x1 (upd_same x 27 _)
  have ⟨x3, q3, d24, d22, dO⟩ := mv1_run divS 58 24 22 rfl rfl rfl rfl rfl rfl B0 x2
    ((cO 24 rfl).trans ((o1 24 rfl).trans h24))
  rw [cO 22 rfl, o1 22 rfl, h22] at d22
  have ⟨x4, q4, f22, f21, fO⟩ := mv1_run divS 63 22 21 rfl rfl rfl rfl rfl rfl _ x3 d22
  rw [dO 21 rfl rfl, cO 21 rfl, o1 21 rfl, h21, rr0] at f21
  have all := runsI_seq _ _ _ 48 63 68 x x3 x4 (runsI_seq _ _ _ 48 58 63 x x2 x3
    (runsI_seq _ 1 _ 48 57 58 x x1 x2 q1 q2) q3) q4
  have L1 : (revApp B0 []).length = W + 1 := by rw [lenR, hB]
  rw [lenR, hL, hB, L1] at all
  have e : 1 + (W + 1) + (3 * (W + 1) + 1) + (3 * (W + 1) + 1) = 7 * W + 10 := by lib_nat
  rw [e] at all
  refine ⟨x4, all, f21, f22, ?_, ?_, ?_⟩
  · rw [fO 24 rfl rfl]; exact d24
  · rw [fO 27 rfl rfl, dO 27 rfl rfl]; exact c27
  · intro i i21 i22 i24 i27
    rw [fO i i22 i21, dO i i24 i22, cO i i27, o1 i i27]

/-- a word of W + 1 bits below 2 ^ W ends with a zero. -/
theorem last_false (W : Nat) (A : List Bool) (hA : A.length = W + 1) (hv : val A < 2 ^ W) :
    Exists fun A0 : List Bool => A = A0 ++ [false] /\ A0.length = W /\ val A0 = val A := by
  have ⟨A0, c, e, hl⟩ := split_last W A hA
  have hv0 := val_snoc c A0
  rw [← e, hl] at hv0
  cases c with
  | false =>
    refine ⟨A0, e, hl, ?_⟩
    rw [hv0]
    show val A0 = val A0 + 2 ^ W * 0
    rw [Nat.mul_zero, Nat.add_zero]
  | true =>
    have h1 : 2 ^ W <= val A := by
      rw [hv0]
      show 2 ^ W <= val A0 + 2 ^ W * 1
      rw [Nat.mul_one]
      exact Nat.le_add_left _ _
    exact absurd (Nat.lt_of_le_of_lt h1 hv) (Nat.lt_irrefl _)

/-- **One long-division step on registers.** -/
theorem div_run (W : Nat) (b : Bool) (r1 M : List Bool) (hr : r1.length = W) (hM : M.length = W + 1)
    (hm : val M < 2 ^ W) (hv : val (b :: r1) < val M + val M) (x : Nat -> List Bool)
    (h21 : x 21 = (b :: r1) ++ [false]) (h22 : x 22 = []) (h23 : x 23 = []) (h24 : x 24 = []) (h25 : x 25 = [])
    (h26 : x 26 = []) (h27 : x 27 = []) (h40 : x 40 = revApp (notL M) []) :
    Exists fun n : Nat => Exists fun y : Nat -> List Bool => Exists fun r1' : List Bool =>
      n <= 25 * W + 38 /\ RunsI divS n 0 x 68 y /\ y 21 = r1' ++ [false] /\ r1'.length = W /\
      val r1' = red (val M) (val (b :: r1)) /\
      y 22 = [] /\ y 23 = [] /\ y 24 = [] /\ y 25 = [] /\ y 26 = [] /\ y 27 = [] /\ y 40 = x 40 /\
      (forall i, Nat.beq i 21 = false -> Nat.beq i 22 = false -> Nat.beq i 23 = false -> Nat.beq i 24 = false ->
        Nat.beq i 25 = false -> Nat.beq i 26 = false -> Nat.beq i 27 = false -> Nat.beq i 40 = false -> y i = x i) := by
  have ⟨x1, q1, a21, a22, a23, a24, a25, a26, a40, aO⟩ := phA W b r1 M hr hM x h21 h22 h23 h24 h25 h26 h40
  have hA : (b :: r1).length = W + 1 := congrArg (fun t => t + 1) hr
  have hl : (b :: r1).length = (notL M).length := by rw [len_notL, hA, hM]
  have ⟨x2, q2, b27, b23, b25, bO⟩ := phB (b :: r1) (notL M) hl x1 a23 a25
    ((aO 27 rfl rfl rfl rfl rfl rfl rfl).trans h27)
  have ⟨L0, c, e, hL0, hc, hsub⟩ := step_msb W (b :: r1) M hA hM hm hv
  rw [e, revApp_snoc] at b27
  have e21 : x2 21 = [] := (bO 21 rfl rfl rfl).trans a21
  have e22 : x2 22 = [] := (bO 22 rfl rfl rfl).trans a22
  have e24 : x2 24 = b :: r1 := (bO 24 rfl rfl rfl).trans a24
  have e26 : x2 26 = [] := (bO 26 rfl rfl rfl).trans a26
  have e40 : x2 40 = x 40 := (bO 40 rfl rfl rfl).trans (a40.trans h40.symm)
  have q12 := runsI_seq _ _ _ 0 25 48 x x1 x2 q1 q2
  rw [hA] at q12
  cases hb : Nat.ble (val M) (val (b :: r1)) with
  | true =>
    rw [hb] at hc
    rw [hc] at b27
    have ⟨y, q3, c21, c24, c27, cO⟩ := phSub W L0 (b :: r1) hL0 hA x2 b27 e21 e24
    refine ⟨_, y, L0, ?_, runsI_seq _ _ _ 0 48 68 x x2 y q12 q3, c21, hL0, ?_, ?_, ?_, c24, ?_, ?_, c27, ?_, ?_⟩
    · have e1 : 25 * W + 38 = 14 * W + 22 + (1 + (4 * (W + 1) + 1)) + (4 * W + 9) + (3 * W + 1) := by lib_nat
      rw [e1]
      exact Nat.le_add_right _ _
    · show val L0 = cond (Nat.ble (val M) (val (b :: r1))) (val (b :: r1) - val M) (val (b :: r1))
      rw [hb, ← hsub hb]
      exact (sub_of_add (val L0) (val M)).symm
    · rw [cO 22 rfl rfl rfl]; exact e22
    · rw [cO 23 rfl rfl rfl]; exact b23
    · rw [cO 25 rfl rfl rfl]; exact b25
    · rw [cO 26 rfl rfl rfl]; exact e26
    · rw [cO 40 rfl rfl rfl]; exact e40
    · intro i i21 i22 i23 i24 i25 i26 i27 i40
      rw [cO i i21 i24 i27, bO i i23 i25 i27, aO i i21 i22 i23 i24 i25 i26 i40]
  | false =>
    rw [hb] at hc
    rw [hc] at b27
    have ⟨y, q3, c21, c22, c24, c27, cO⟩ := phKeep W L0 (b :: r1) hL0 hA x2 b27 e21 e22 e24
    have hlt : val (b :: r1) < val M := Nat.gt_of_not_le (fun h => Bool.noConfusion ((Nat.ble_eq_true_of_le h).symm.trans hb))
    have ⟨A0, eA, hA0, vA0⟩ := last_false W (b :: r1) hA (Nat.lt_trans hlt hm)
    refine ⟨_, y, A0, ?_, runsI_seq _ _ _ 0 48 68 x x2 y q12 q3, c21.trans eA, hA0, ?_, c22, ?_, c24, ?_, ?_, c27, ?_, ?_⟩
    · have e1 : 25 * W + 38 = 14 * W + 22 + (1 + (4 * (W + 1) + 1)) + (7 * W + 10) := by lib_nat
      rw [e1]
      exact Nat.le_refl _
    · show val A0 = cond (Nat.ble (val M) (val (b :: r1))) (val (b :: r1) - val M) (val (b :: r1))
      rw [hb]
      exact vA0
    · rw [cO 23 rfl rfl rfl rfl]; exact b23
    · rw [cO 25 rfl rfl rfl rfl]; exact b25
    · rw [cO 26 rfl rfl rfl rfl]; exact e26
    · rw [cO 40 rfl rfl rfl rfl]; exact e40
    · intro i i21 i22 i23 i24 i25 i26 i27 i40
      rw [cO i i21 i22 i24 i27, bO i i23 i25 i27, aO i i21 i22 i23 i24 i25 i26 i40]

end Found.Pnp2921

#print axioms Found.Pnp2921.phSub
#print axioms Found.Pnp2921.phKeep
#print axioms Found.Pnp2921.last_false
#print axioms Found.Pnp2921.div_run

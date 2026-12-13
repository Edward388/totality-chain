/-
  T330 piece 1177. found/Pnp1177 -- an outer loop multiplies a spending block (route (a)-2, PNP_MAP
  note 91 progress 11, step (s3): OuterAt q o u v L Fail Ok B: at o a pop of u (empty goes to
  o + 5), a push of 1 on v at o + 1, a pop of the budget L at o + 2 (empty goes to Fail), a jump to
  the inner block at B at o + 3, a jump back to o at o + 4 (the inner block's Ok), and at o + 5 the
  restore loop of v into u (pop of v, empty goes to Ok; push on u; jump back). If the inner block
  spends c (Pnp1176) under an invariant kept by changes of u, v and L, the loop spends a (c + 1)
  from u = a ones and v empty, within (K + K' + 8) a (c + 1) + 2 steps).

  OuterAt, trs_succ, drainO, failO, fillO, outer_spendOK, outer_spendFail.
    * OuterAt; trs_succ, drainO, failO, fillO, outer_spendOK, outer_spendFail.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1176

namespace Found.Pnp1177

open Found.Pnp20 (Ins upd upd_same upd_other)
open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_jmp irun1_push irun1_pop_nil irun1_pop_cons)
open Found.Pnp810 (trs)
open Found.Pnp831 (beq_symm)
open Found.Pnp1176 (SpendOK SpendFail keep_all)

structure OuterAt (q : List IIns) (o u v L Fail Ok B : Nat) : Prop where
  p1 : inthI q o = some (.base (.pop u (o + 5) (o + 1) (o + 1)))
  p2 : inthI q (o + 1) = some (.base (.push v true))
  p3 : inthI q (o + 2) = some (.base (.pop L Fail (o + 3) (o + 3)))
  p4 : inthI q (o + 3) = some (.base (.jmp B))
  p5 : inthI q (o + 4) = some (.base (.jmp o))
  p6 : inthI q (o + 5) = some (.base (.pop v Ok (o + 6) (o + 6)))
  p7 : inthI q (o + 6) = some (.base (.push u true))
  p8 : inthI q (o + 7) = some (.base (.jmp (o + 5)))

theorem trs_succ (m : Nat) : trs (m + 1) = true :: trs m := rfl

theorem e_spend (a c e : Nat) : (a + 1) * (c + 1) + e = c + (a * (c + 1) + e) + 1 := by lib_nat

theorem e_steps (N R : Nat) : 1 + 1 + 1 + 1 + N + 1 + R = N + R + 5 := by lib_nat

theorem le_steps (a K c K' N R : Nat) (hN : N <= K * c + K') (hR : R <= a * (K * c + K' + 5) + 1) :
    N + R + 5 <= (a + 1) * (K * c + K' + 5) + 1 := by
  have s := Nat.add_le_add_right (Nat.add_le_add hN hR) 5
  have e : K * c + K' + (a * (K * c + K' + 5) + 1) + 5 = (a + 1) * (K * c + K' + 5) + 1 := by lib_nat
  rw [e] at s
  exact s

section
variable (xs : List (List Bool)) (q : List IIns) (o u v L Fail Ok B c K K' : Nat) (Pin : (Nat -> List Bool) -> Prop)
  (h : OuterAt q o u v L Fail Ok B)
  (huv : Nat.beq u v = false) (huL : Nat.beq u L = false) (hvL : Nat.beq v L = false)
  (hok : SpendOK xs q B (o + 4) L c K K' Pin) (hfl : SpendFail xs q B Fail L c Pin)
  (hst : forall x x', Pin x -> (forall j, Nat.beq j u = false -> Nat.beq j v = false -> Nat.beq j L = false -> x' j = x j) -> Pin x')

include h huv huL hvL hok hst in
theorem drainO : forall (a e : Nat) (V : List Bool) (x : Nat -> List Bool), x u = trs a -> x v = V ->
    x L = trs (a * (c + 1) + e) -> Pin x ->
    Exists fun N => Exists fun y => N <= a * (K * c + K' + 5) + 1 /\ IRuns xs q N o x (o + 5) y /\ y u = [] /\
      y v = trs a ++ V /\ y L = trs e /\
      forall j, Nat.beq j u = false -> Nat.beq j v = false -> Nat.beq j L = false -> y j = x j
  | 0, e, V, x, hu, hv, hL, _ => ⟨1, x, by rw [Nat.zero_mul]; exact Nat.le_refl 1,
      irun1_pop_nil xs q o u (o + 5) (o + 1) (o + 1) h.p1 x hu, hu, hv,
      by rw [hL, Nat.zero_mul, Nat.zero_add], fun _ _ _ _ => rfl⟩
  | a + 1, e, V, x, hu, hv, hL, hP => by
    have R1 := irun1_pop_cons xs q o u (o + 5) (o + 1) (o + 1) h.p1 x true (trs a) hu
    let x1 := upd x u (trs a)
    have R2 := irun1_push xs q (o + 1) v true h.p2 x1
    let x2 := upd x1 v (true :: x1 v)
    have x2L : x2 L = true :: trs (c + (a * (c + 1) + e)) := (upd_other x1 v L _ (beq_symm v L hvL)).trans
      ((upd_other x u L _ (beq_symm u L huL)).trans (hL.trans (congrArg trs (e_spend a c e))))
    have R3 := irun1_pop_cons xs q (o + 2) L Fail (o + 3) (o + 3) h.p3 x2 true (trs (c + (a * (c + 1) + e))) x2L
    let x3 := upd x2 L (trs (c + (a * (c + 1) + e)))
    have R4 := irun1_jmp xs q (o + 3) B h.p4 x3
    have k3 : forall j, Nat.beq j u = false -> Nat.beq j v = false -> Nat.beq j L = false -> x3 j = x j :=
      fun j ju jv jL => (upd_other x2 L j _ jL).trans ((upd_other x1 v j _ jv).trans (upd_other x u j _ ju))
    have P3 : Pin x3 := hst x x3 hP k3
    obtain ⟨Ni, y1, bi, Ri, y1L, k1⟩ := hok x3 (a * (c + 1) + e) P3 (upd_same x2 L _)
    have R5 := irun1_jmp xs q (o + 4) o h.p5 y1
    have y1u : y1 u = trs a :=
      (k1 u huL).trans ((upd_other x2 L u _ huL).trans ((upd_other x1 v u _ huv).trans (upd_same x u _)))
    have y1v : y1 v = true :: V :=
      (k1 v hvL).trans ((upd_other x2 L v _ hvL).trans ((upd_same x1 v _).trans
        (congrArg (List.cons true) ((upd_other x u v _ (beq_symm u v huv)).trans hv))))
    have P1 : Pin y1 := hst x3 y1 P3 (fun j _ _ jL => k1 j jL)
    obtain ⟨N3, y, b3, R6, yu, yv, yL, yk⟩ := drainO a e (true :: V) y1 y1u y1v y1L P1
    refine ⟨1 + 1 + 1 + 1 + Ni + 1 + N3, y, ?_, ?_, yu, ?_, yL, ?_⟩
    · rw [e_steps Ni N3]
      exact le_steps a K c K' Ni N3 bi b3
    · exact iruns_seq xs q _ _ o o (o + 5) x y1 y
        (iruns_seq xs q _ 1 o (o + 4) o x y1 y1
          (iruns_seq xs q _ Ni o B (o + 4) x x3 y1
            (iruns_seq xs q _ 1 o (o + 3) B x x3 x3 (iruns_seq xs q _ 1 o (o + 2) (o + 3) x x2 x3
              (iruns_seq xs q 1 1 o (o + 1) (o + 2) x x1 x2 R1 R2) R3) R4) Ri) R5) R6
    · rw [yv]
      exact Found.Pnp1113.trs_app a 1 V
    · intro j ju jv jL
      exact (yk j ju jv jL).trans ((k1 j jL).trans (k3 j ju jv jL))

include h huv in
theorem fillO : forall (a : Nat) (R : List Bool) (x : Nat -> List Bool), x v = trs a -> x u = R ->
    Exists fun y => IRuns xs q (3 * a + 1) (o + 5) x Ok y /\ y v = [] /\ y u = trs a ++ R /\
      forall j, Nat.beq j u = false -> Nat.beq j v = false -> y j = x j
  | 0, R, x, hs, hr => ⟨x, irun1_pop_nil xs q (o + 5) v Ok (o + 6) (o + 6) h.p6 x hs, hs, hr, fun _ _ _ => rfl⟩
  | a + 1, R, x, hs, hr => by
    have R1 := irun1_pop_cons xs q (o + 5) v Ok (o + 6) (o + 6) h.p6 x true (trs a) hs
    let x1 := upd x v (trs a)
    have R2 := irun1_push xs q (o + 6) u true h.p7 x1
    let x2 := upd x1 u (true :: x1 u)
    have R3 := irun1_jmp xs q (o + 7) (o + 5) h.p8 x2
    have x2s : x2 v = trs a := (upd_other x1 u v _ (beq_symm u v huv)).trans (upd_same x v _)
    have x2r : x2 u = true :: R := (upd_same x1 u _).trans (congrArg (List.cons true) ((upd_other x v u _ huv).trans hr))
    obtain ⟨y, Ry, ys, yr, yk⟩ := fillO a (true :: R) x2 x2s x2r
    refine ⟨y, ?_, ys, yr.trans (Found.Pnp1113.trs_app a 1 R), fun j jr js =>
      (yk j jr js).trans ((upd_other x1 u j _ jr).trans (upd_other x v j _ js))⟩
    have T := iruns_seq xs q _ _ (o + 5) (o + 5) Ok x x2 y
      (iruns_seq xs q _ 1 (o + 5) (o + 7) (o + 5) x x2 x2 (iruns_seq xs q 1 1 (o + 5) (o + 6) (o + 7) x x1 x2 R1 R2) R3) Ry
    have e1 : 1 + 1 + 1 + (3 * a + 1) = 3 * (a + 1) + 1 := by lib_nat
    rw [e1] at T
    exact T

theorem e_fail (a c d : Nat) : (d + 1) + (c + 1) = c + d + 1 + 1 /\ (a + 1) * (c + 1) = a * (c + 1) + (c + 1) := by
  constructor <;> lib_nat

include h huv huL hvL hok hfl hst in
theorem failO : forall (a e : Nat) (x : Nat -> List Bool), x u = trs a -> x L = trs e -> Pin x -> e < a * (c + 1) ->
    Exists fun N => Exists fun y => IRuns xs q N o x Fail y
  | 0, e, x, _, _, _, he => by
    rw [Nat.zero_mul] at he
    exact absurd he (Nat.not_lt_zero e)
  | a + 1, e, x, hu, hL, hP, he => by
    have R1 := irun1_pop_cons xs q o u (o + 5) (o + 1) (o + 1) h.p1 x true (trs a) hu
    let x1 := upd x u (trs a)
    have R2 := irun1_push xs q (o + 1) v true h.p2 x1
    let x2 := upd x1 v (true :: x1 v)
    have x2L : x2 L = trs e := (upd_other x1 v L _ (beq_symm v L hvL)).trans ((upd_other x u L _ (beq_symm u L huL)).trans hL)
    have R12 := iruns_seq xs q 1 1 o (o + 1) (o + 2) x x1 x2 R1 R2
    cases e with
    | zero => exact ⟨_, _, iruns_seq xs q _ 1 o (o + 2) Fail x x2 x2 R12
        (irun1_pop_nil xs q (o + 2) L Fail (o + 3) (o + 3) h.p3 x2 x2L)⟩
    | succ e' =>
      have R3 := irun1_pop_cons xs q (o + 2) L Fail (o + 3) (o + 3) h.p3 x2 true (trs e') x2L
      let x3 := upd x2 L (trs e')
      have R4 := irun1_jmp xs q (o + 3) B h.p4 x3
      have k3 : forall j, Nat.beq j u = false -> Nat.beq j v = false -> Nat.beq j L = false -> x3 j = x j :=
        fun j ju jv jL => (upd_other x2 L j _ jL).trans ((upd_other x1 v j _ jv).trans (upd_other x u j _ ju))
      have P3 : Pin x3 := hst x x3 hP k3
      have R34 := iruns_seq xs q _ 1 o (o + 3) B x x3 x3 (iruns_seq xs q _ 1 o (o + 2) (o + 3) x x2 x3 R12 R3) R4
      cases Nat.lt_or_ge e' c with
      | inl lt =>
        obtain ⟨Ni, y, Ri⟩ := hfl x3 e' P3 (upd_same x2 L _) lt
        exact ⟨_, y, iruns_seq xs q _ Ni o B Fail x x3 y R34 Ri⟩
      | inr ge =>
        obtain ⟨d, hd⟩ := Nat.le.dest ge
        have x3L : x3 L = trs (c + d) := (upd_same x2 L _).trans (congrArg trs hd.symm)
        obtain ⟨Ni, y1, _, Ri, y1L, k1⟩ := hok x3 d P3 x3L
        have R5 := irun1_jmp xs q (o + 4) o h.p5 y1
        have y1u : y1 u = trs a :=
          (k1 u huL).trans ((upd_other x2 L u _ huL).trans ((upd_other x1 v u _ huv).trans (upd_same x u _)))
        have P1 : Pin y1 := hst x3 y1 P3 (fun j _ _ jL => k1 j jL)
        have hd2 : d < a * (c + 1) := by
          have ee := e_fail a c d
          have s : (d + 1) + (c + 1) <= a * (c + 1) + (c + 1) := by
            rw [ee.1, <- ee.2, hd]
            exact he
          exact Found.Pnp834.le_cancel_r _ _ _ s
        obtain ⟨N3, y, R6⟩ := failO a d y1 y1u y1L P1 hd2
        exact ⟨_, y, iruns_seq xs q _ N3 o o Fail x y1 y
          (iruns_seq xs q _ 1 o (o + 4) o x y1 y1 (iruns_seq xs q _ Ni o B (o + 4) x x3 y1 R34 Ri) R5) R6⟩

theorem le_total (a K c K' : Nat) : a * (K * c + K' + 5) + 1 + (3 * a + 1) <= (K + K' + 8) * (a * (c + 1)) + 2 := by
  have e1 : a * (K * c + K' + 5) + 1 + (3 * a + 1) = a * (K * c + K' + 8) + 2 := by lib_nat
  have e2 : (K + K' + 8) * (a * (c + 1)) + 2 = a * (K * c + K' + 8 + (K' * c + 8 * c + K)) + 2 := by lib_nat
  rw [e1, e2]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left a (Nat.le_add_right _ _)) 2

include h huv huL hvL hok hst in
theorem outer_spendOK (a : Nat) :
    SpendOK xs q o Ok L (a * (c + 1)) (K + K' + 8) 2 (fun x => x u = trs a /\ x v = [] /\ Pin x) := by
  intro x e hP hL
  obtain ⟨N1, y1, b1, R1, y1u, y1v, y1L, k1⟩ := drainO xs q o u v L Fail Ok B c K K' Pin h huv huL hvL hok hst a e [] x
    hP.1 hP.2.1 hL hP.2.2
  obtain ⟨y, R2, yv, yu, k2⟩ := fillO xs q o u v L Fail Ok B h huv a [] y1 (y1v.trans (Found.Pnp785.app_nil' _)) y1u
  refine ⟨N1 + (3 * a + 1), y, Nat.le_trans (Nat.add_le_add_right b1 _) (le_total a K c K'),
    iruns_seq xs q _ _ o (o + 5) Ok x y1 y R1 R2, (k2 L (beq_symm u L huL) (beq_symm v L hvL)).trans y1L, ?_⟩
  exact keep_all x y u v L ((yu.trans (Found.Pnp785.app_nil' _)).trans hP.1.symm) (yv.trans hP.2.1.symm)
    (fun j ju jv jL => (k2 j ju jv).trans (k1 j ju jv jL))

include h huv huL hvL hok hfl hst in
theorem outer_spendFail (a : Nat) : SpendFail xs q o Fail L (a * (c + 1)) (fun x => x u = trs a /\ x v = [] /\ Pin x) :=
  fun x e hP hL he => failO xs q o u v L Fail Ok B c K K' Pin h huv huL hvL hok hfl hst a e x hP.1 hL hP.2.2 he

end

end Found.Pnp1177

#print axioms Found.Pnp1177.trs_succ
#print axioms Found.Pnp1177.e_spend
#print axioms Found.Pnp1177.drainO
#print axioms Found.Pnp1177.fillO
#print axioms Found.Pnp1177.e_fail
#print axioms Found.Pnp1177.failO
#print axioms Found.Pnp1177.le_total
#print axioms Found.Pnp1177.outer_spendOK
#print axioms Found.Pnp1177.outer_spendFail
#print axioms Found.Pnp1177.e_steps
#print axioms Found.Pnp1177.le_steps

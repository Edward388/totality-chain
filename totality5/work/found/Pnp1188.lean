/-
  T330 piece 1188. found/Pnp1188 -- the failing outer loop with a step bound (route (a)-2, PNP_MAP
  note 91 progress 14, step (s4b): the outer loop of Pnp1177 around a block that spends c within
  K c + K' steps and fails within A e + B steps keeping Out: if the budget runs out, the loop reaches
  Fail within (A + K + K' + 5) e + (B + 4) steps and keeps every register in Out other than u and v;
  each pass of the loop takes c + 1 ones from the budget, which pays for its steps).

  fl_a, fl_b, outer_failB, outer_spendFailB.
    * fl_a, fl_b, fl_c; outer_failB, outer_spendFailB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1187
import found.Pnp1177

namespace Found.Pnp1188

open Found.Pnp20 (Ins upd upd_same upd_other)
open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_jmp irun1_push irun1_pop_nil irun1_pop_cons)
open Found.Pnp810 (trs)
open Found.Pnp831 (beq_symm)
open Found.Pnp1176 (SpendOK)
open Found.Pnp1177 (OuterAt e_fail)
open Found.Pnp1187 (SpendFailB)

theorem fl_a (A K K' Bc : Nat) : 1 + 1 + 1 <= (A + K + K' + 5) * 0 + (Bc + 4) := by
  rw [Nat.mul_zero, Nat.zero_add]
  exact Nat.le_trans (Nat.le_add_left 3 Bc) (Nat.add_le_add_left (Nat.le_succ 3) Bc)

theorem fl_b (A K K' Bc e Ni : Nat) (h : Ni <= A * e + Bc) :
    1 + 1 + 1 + 1 + Ni <= (A + K + K' + 5) * (e + 1) + (Bc + 4) := by
  have q : (A + K + K' + 5) * (e + 1) + (Bc + 4) = (A * e + Bc) + 4 + ((K + K' + 5) * e + A + K + K' + 5) := by lib_nat
  have r : 1 + 1 + 1 + 1 + Ni = Ni + 4 := by lib_nat
  rw [q, r]
  exact Nat.le_trans (Nat.add_le_add_right h 4) (Nat.le_add_right _ _)

theorem fl_c (A K K' Bc c d Ni N3 : Nat) (h1 : Ni <= K * c + K') (h3 : N3 <= (A + K + K' + 5) * d + (Bc + 4)) :
    1 + 1 + 1 + 1 + Ni + 1 + N3 <= (A + K + K' + 5) * (c + d + 1) + (Bc + 4) := by
  have q : (A + K + K' + 5) * (c + d + 1) + (Bc + 4) =
      (K * c + K') + ((A + K + K' + 5) * d + (Bc + 4)) + 5 + ((A + K' + 5) * c + A + K) := by lib_nat
  have r : 1 + 1 + 1 + 1 + Ni + 1 + N3 = Ni + N3 + 5 := by lib_nat
  rw [q, r]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add h1 h3) 5) (Nat.le_add_right _ _)

section
variable (xs : List (List Bool)) (q : List IIns) (o u v L Fail Ok B c K K' A Bc : Nat) (Pin : (Nat -> List Bool) -> Prop)
  (Out : Nat -> Prop)
  (h : OuterAt q o u v L Fail Ok B)
  (huv : Nat.beq u v = false) (huL : Nat.beq u L = false) (hvL : Nat.beq v L = false)
  (hok : SpendOK xs q B (o + 4) L c K K' Pin) (hfl : SpendFailB xs q B Fail L c A Bc Pin Out)
  (hst : forall x x', Pin x -> (forall j, Nat.beq j u = false -> Nat.beq j v = false -> Nat.beq j L = false -> x' j = x j) -> Pin x')
  (hOL : forall j, Out j -> Nat.beq j L = false)

include h huv huL hvL hok hfl hst hOL in
theorem outer_failB : forall (a e : Nat) (x : Nat -> List Bool), x u = trs a -> x L = trs e -> Pin x -> e < a * (c + 1) ->
    Exists fun N => Exists fun y => N <= (A + K + K' + 5) * e + (Bc + 4) /\ IRuns xs q N o x Fail y /\
      forall j, (Out j /\ Nat.beq j u = false /\ Nat.beq j v = false) -> y j = x j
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
    have k2 : forall j, Nat.beq j u = false -> Nat.beq j v = false -> x2 j = x j :=
      fun j ju jv => (upd_other x1 v j _ jv).trans (upd_other x u j _ ju)
    cases e with
    | zero => exact ⟨_, _, fl_a A K K' Bc, iruns_seq xs q _ 1 o (o + 2) Fail x x2 x2 R12
        (irun1_pop_nil xs q (o + 2) L Fail (o + 3) (o + 3) h.p3 x2 x2L), fun j hj => k2 j hj.2.1 hj.2.2⟩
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
        obtain ⟨Ni, y, bi, Ri, ki⟩ := hfl x3 e' P3 (upd_same x2 L _) lt
        exact ⟨_, y, fl_b A K K' Bc e' Ni bi, iruns_seq xs q _ Ni o B Fail x x3 y R34 Ri,
          fun j hj => (ki j hj.1).trans (k3 j hj.2.1 hj.2.2 (hOL j hj.1))⟩
      | inr ge =>
        obtain ⟨d, hd⟩ := Nat.le.dest ge
        have x3L : x3 L = trs (c + d) := (upd_same x2 L _).trans (congrArg trs hd.symm)
        obtain ⟨Ni, y1, bi, Ri, y1L, k1⟩ := hok x3 d P3 x3L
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
        obtain ⟨N3, y, b3, R6, k6⟩ := outer_failB a d y1 y1u y1L P1 hd2
        have eb : (A + K + K' + 5) * (c + d + 1) = (A + K + K' + 5) * (e' + 1) := by rw [hd]
        refine ⟨_, y, ?_, iruns_seq xs q _ N3 o o Fail x y1 y
          (iruns_seq xs q _ 1 o (o + 4) o x y1 y1 (iruns_seq xs q _ Ni o B (o + 4) x x3 y1 R34 Ri) R5) R6, ?_⟩
        · rw [<- eb]
          exact fl_c A K K' Bc c d Ni N3 bi b3
        · intro j hj
          exact (k6 j hj).trans ((k1 j (hOL j hj.1)).trans (k3 j hj.2.1 hj.2.2 (hOL j hj.1)))

include h huv huL hvL hok hfl hst hOL in
theorem outer_spendFailB (a : Nat) : SpendFailB xs q o Fail L (a * (c + 1)) (A + K + K' + 5) (Bc + 4)
    (fun x => x u = trs a /\ x v = [] /\ Pin x) (fun j => Out j /\ Nat.beq j u = false /\ Nat.beq j v = false) :=
  fun x e hP hL he => outer_failB xs q o u v L Fail Ok B c K K' A Bc Pin Out h huv huL hvL hok hfl hst hOL a e x hP.1 hL hP.2.2 he

end

end Found.Pnp1188

#print axioms Found.Pnp1188.fl_a
#print axioms Found.Pnp1188.fl_b
#print axioms Found.Pnp1188.fl_c
#print axioms Found.Pnp1188.outer_failB
#print axioms Found.Pnp1188.outer_spendFailB

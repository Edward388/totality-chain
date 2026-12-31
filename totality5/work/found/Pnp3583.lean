/-
  T330 piece 3583. found/Pnp3583 -- H67 route (i), step 8f-6g: the call with no clock within the clocked call's bound.
  The answer of F starts in an empty register, so its length is at most the number of steps, |h y| <= pe e |y|. With this,
  the call with no clock of Pnp3577 (relocated program, moves of the answer, clearing) takes at most
  callB |y| (pe e |y|) (maxR F + 17) steps, the bound of the clocked call of Owf170 with the clock pe e |y| (callT_out).
  So the call with no clock can replace the clocked call in every later bound unchanged.
    * out_le, callT_out.
  CIC dependence: none.
-/
import found.Pnp3577
import found.Pnp69
import lib.Semi
import found.Pnp115
namespace Found.Pnp3583
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins Cfg move revApp)
open Found.Pnp21 (Frag Runs runs_seq)
open Found.Pnp38 (runs_len_le)
open Found.Pnp56 (beq_lt beq_gt beq_add_r)
open Found.Pnp59 (inpR)
open Found.Pnp67 (relocP)
open Found.Pnp70 (nsym)
open Found.Owf127 (maxR)
open Found.Owf129 (Sub)
open Found.Owf148 (mvR)
open Found.Owf169 (clrA rng)
open Found.Owf170 (clear_tail inp_len move_le callB)
open Found.Pnp3352 (CompRMD)

/-- **a call with no clock leaves h y in U within the clocked call's bound.** -/
theorem callT_out (P : List Bool -> Prop) (F : List Ins) (e : PE) (h : List Bool -> List Bool) (hF : CompRMD P F e h)
    (prog : List Ins) (o C s T U : Nat)
    (hCs : C < s) (hTs : T < s) (hUs : U < s)
    (hCT : Nat.beq C T = false) (hCU : Nat.beq C U = false) (hTU : Nat.beq T U = false)
    (hb : Frag prog o (relocP s F))
    (hm1 : Frag prog (o + F.length) (move (16 + s) T))
    (hm2 : Frag prog (o + F.length + 5) (move T U))
    (hc : Sub prog (o + F.length + 10) (clrA (o + F.length + 10) (C :: rng s (maxR F + 17))))
    (y : List Bool) (hy : P y) (R : Nat -> List Bool) (hR : forall i, R (i + s) = inpR y i) (hC : R C = [])
    (hT : R T = []) (hU : R U = []) :
    Exists fun N => Exists fun R' => N <= callB y.length (pe e y.length) (maxR F + 17) /\
      Runs prog N o R (o + F.length + 10 + (maxR F + 17 + 1)) R' /\
      R' U = h y /\ (forall d, R' (d + s) = []) /\ R' C = [] /\
      (forall i, i < s -> Nat.beq i C = false -> Nat.beq i U = false -> R' i = R i) :=
  match hF y hy with
  | ⟨n, xf, hn, hrF, hin, h16⟩ =>
  match Found.Pnp69.call_run prog o s F hb n (inpR y) xf R R ⟨hR, fun _ _ => rfl⟩ hrF hin with
  | ⟨z, hz, hzs, hzl⟩ => by
    have hTC : Nat.beq T C = false := nsym C T hCT
    have hUC : Nat.beq U C = false := nsym C U hCU
    have hUT : Nat.beq U T = false := nsym T U hTU
    have hz' : Runs prog n o R (o + F.length) z := hz
    have hxl : forall d, (xf d).length <= y.length + pe e y.length := fun d =>
      Nat.le_trans (runs_len_le F n 0 F.length (inpR y) xf hrF d) (Nat.add_le_add (inp_len y d) hn)
    have hxK : forall d, maxR F + 17 <= d -> xf d = [] := fun d hd => by
      have hlt : maxR F < d := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 16)) hd
      rw [<- hrF.2 d, Found.Owf129.untouched F d hlt n (Cfg.mk 0 (inpR y))]
      have b13 : Nat.beq d 13 = false := beq_gt d 13 (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left (Nat.zero_lt_succ 3) : 13 < 4 + 13) (Nat.le_trans (Nat.le_add_left 17 (maxR F)) hd))
      show Found.Pnp20.selR (Nat.beq d 13) y [] = []
      rw [b13]
      rfl
    have hT1 : z T = [] := (hzl T hTs).trans hT
    have b16T : Nat.beq (16 + s) T = false := beq_gt _ T (Nat.lt_of_lt_of_le hTs (Nat.le_add_left s 16))
    have hz16 : z (16 + s) = h y := (hzs 16).trans h16
    match mvR prog (o + F.length) (16 + s) T hm1 b16T (h y) z hz16 hT1 with
    | ⟨R2, r2, h2T, h216, h2o⟩ =>
    have bU16 : Nat.beq U (16 + s) = false := beq_lt U _ (Nat.lt_of_lt_of_le hUs (Nat.le_add_left s 16))
    have hU2 : R2 U = [] := by rw [h2o U bU16 hUT, hzl U hUs, hU]
    match mvR prog (o + F.length + 5) T U hm2 hTU (revApp (h y) []) R2 h2T hU2 with
    | ⟨R3, r3, h3U, h3T, h3o⟩ =>
    have hK : forall d, maxR F + 17 <= d -> R3 (d + s) = [] := by
      intro d hd
      have bT : Nat.beq (d + s) T = false := beq_gt _ T (Nat.lt_of_lt_of_le hTs (Nat.le_add_left s d))
      have bU : Nat.beq (d + s) U = false := beq_gt _ U (Nat.lt_of_lt_of_le hUs (Nat.le_add_left s d))
      have b16 : Nat.beq (d + s) (16 + s) = false := by
        rw [beq_add_r]
        exact beq_gt d 16 (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 0))
          (Nat.le_trans (Nat.le_add_left 17 (maxR F)) hd))
      rw [h3o _ bT bU, h2o _ b16 bT, hzs d]
      exact hxK d hd
    have hM : forall d, (R3 (d + s)).length <= y.length + pe e y.length := by
      intro d
      have bT : Nat.beq (d + s) T = false := beq_gt _ T (Nat.lt_of_lt_of_le hTs (Nat.le_add_left s d))
      have bU : Nat.beq (d + s) U = false := beq_gt _ U (Nat.lt_of_lt_of_le hUs (Nat.le_add_left s d))
      refine Nat.le_trans (move_le R2 R3 T U h3T h3o (d + s) bU) ?_
      refine Nat.le_trans (move_le z R2 (16 + s) T h216 h2o (d + s) bT) ?_
      rw [hzs d]
      exact hxl d
    have bC16 : Nat.beq C (16 + s) = false := beq_lt C _ (Nat.lt_of_lt_of_le hCs (Nat.le_add_left s 16))
    have hC3 : R3 C = [] := by rw [h3o C hCT hCU, h2o C bC16 hCT, hzl C hCs, hC]
    have hMC : (R3 C).length <= y.length + pe e y.length := by rw [hC3]; exact Nat.zero_le _
    have e10 : o + F.length + 5 + 5 = o + F.length + 10 := rfl
    rw [e10] at r3
    match clear_tail prog (o + F.length + 10) C s (maxR F + 17) _ hCs hc R3 hK hM hMC with
    | ⟨N4, R4, hN4, r4, h4s, h4C, h4o⟩ =>
    have hl16 : (h y).length <= pe e y.length := by
      rw [<- h16]
      have a := runs_len_le F n 0 F.length (inpR y) xf hrF 16
      have z16 : (inpR y 16).length = 0 := rfl
      rw [z16, Nat.zero_add] at a
      exact Nat.le_trans a hn
    have hlr : (revApp (h y) []).length <= pe e y.length := by
      rw [Found.Owf147.len_revApp_nil]; exact hl16
    refine ⟨n + (3 * (h y).length + 1) + (3 * (revApp (h y) []).length + 1) + N4, R4, ?_,
      runs_seq prog _ N4 _ _ _ R R3 R4 (runs_seq prog _ _ _ _ _ R R2 R3 (runs_seq prog n _ _ _ _ R z R2 hz' r2) r3) r4,
      ?_, h4s, h4C, ?_⟩
    · show n + (3 * (h y).length + 1) + (3 * (revApp (h y) []).length + 1) + N4 <=
        (pe e y.length + pe e y.length + 2) + ((3 * pe e y.length + 1) + (3 * pe e y.length + 1)) +
          (y.length + pe e y.length + (pe e y.length + pe e y.length + 2) + 1) * (maxR F + 17 + 1)
      have a1 : 3 * (h y).length + 1 <= 3 * pe e y.length + 1 := Nat.succ_le_succ (Nat.mul_le_mul_left 3 hl16)
      have a2 : 3 * (revApp (h y) []).length + 1 <= 3 * pe e y.length + 1 := Nat.succ_le_succ (Nat.mul_le_mul_left 3 hlr)
      have hn2 : n <= pe e y.length + pe e y.length + 2 := Nat.le_trans hn (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ 2))
      have hM2 : (y.length + pe e y.length + 1) * (maxR F + 17 + 1) <= (y.length + pe e y.length + (pe e y.length + pe e y.length + 2) + 1) * (maxR F + 17 + 1) :=
        Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.le_add_right _ _))
      have b := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hn2 a1) a2) (Nat.le_trans hN4 hM2)
      refine Nat.le_trans b (Nat.le_of_eq ?_)
      exact congrArg (fun t => t + (y.length + pe e y.length + (pe e y.length + pe e y.length + 2) + 1) * (maxR F + 17 + 1)) (Nat.add_assoc _ _ _)
    · rw [h4o U hUs hUC, h3U]
      exact Found.Owf125.rev_rev (h y)
    · intro i hi hiC hiU
      rw [h4o i hi hiC]
      cases eT : Nat.beq i T with
      | true =>
        have ei : i = T := Found.Pnp115.beq_eq i T eT
        rw [ei, h3T, hT]
      | false =>
        rw [h3o i eT hiU]
        cases e16 : Nat.beq i (16 + s) with
        | true =>
          have ei : i = 16 + s := Found.Pnp115.beq_eq i _ e16
          rw [ei] at hi
          exact absurd hi (Nat.not_lt_of_le (Nat.le_add_left s 16))
        | false =>
          rw [h2o i e16 eT]
          exact hzl i hi

end Found.Pnp3583

#print axioms Found.Pnp3583.callT_out

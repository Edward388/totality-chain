/-
  T330 generated piece Sl3549 (gen_seedless.py from found/Pnp3549, seedless count of Pnp3613/Pnp3614). found/Sl3549 -- H67 route (i), step 8f-5b-2: the decider program with a final phase.
  The output of the decider must read the table (PNP_MAP 8f-5b, path P1), so the output call of decProg (Pnp3484) is
  replaced by a final phase: at zO one mark is pushed on the counter register 10, then the phase loop loopProgO
  (Pnp3482) with the step program FF and the update program FO runs once at base zO + 1 and exits at zF, where
  mvallP 1 16 moves the answer to register 16 (decProgF). decF_layout lists where the blocks sit, as dec_layout does.
    * zF, decProgF, decF_layout.
  CIC dependence: none.
-/
import found.Sl3484
import found.Pnp3614
namespace Found.Sl3549
set_option autoImplicit false
open Found.Pnp20 (Ins nthI)
open Found.Pnp21 (Frag)
open Found.Owf129 (Sub sub_app_l sub_app_r)
open Found.Pnp3362 (eB)
open Found.Pnp3400 (exA)
open Found.Pnp3403 (callAt)
open Found.Pnp2882 (shiftL)
open Found.Pnp2360 (dupP)
open Found.Pnp2343 (mvallP)
open Found.Pnp3467 (lgP)
open Found.Sl3482 (loopProgO)
open Found.Sl3484 (zV zL zO frag_of_sub len_loopProgO)

/-- the end of the final phase loop. -/
def zF (mK mV m m2 mF mF2 : Nat) (FK FV F F2 FF FO : List Ins) : Nat :=
  eB (exA (zO mK mV m m2 FK FV F F2 + 1 + 1 + 17) 11 mF FF) mF2 11 FO + 11 + 1

/-- **the decider program with a final phase that can read the table.** -/
def decProgF (mK mV m m2 mF mF2 : Nat) (FK FV F F2 FF FO : List Ins) : List Ins :=
  shiftL 0 (dupP 13 7 8 9) ++ (shiftL 17 (lgP 13 12 2) ++ (shiftL 30 (dupP 12 1 8 9) ++ (shiftL 47 (mvallP 12 10) ++
  (callAt 52 11 10 2 3 4 5 mK FK ++ (callAt (zV mK FK) 11 1 2 3 4 5 mV FV ++
  (loopProgO (zL mK mV FK FV) 7 8 9 11 1 2 3 4 5 6 m m2 10 (zO mK mV m m2 FK FV F F2) F F2 ++
  ([Ins.push 10 false] ++
  (loopProgO (zO mK mV m m2 FK FV F F2 + 1) 7 8 9 11 1 2 3 4 5 6 mF mF2 10 (zF mK mV m m2 mF mF2 FK FV F F2 FF FO) FF FO ++
   shiftL (zF mK mV m m2 mF mF2 FK FV F F2 FF FO) (mvallP 1 16)))))))))

/-- **where the blocks of the decider program with the final phase sit.** -/
theorem decF_layout (mK mV m m2 mF mF2 : Nat) (FK FV F F2 FF FO : List Ins) :
    Frag (decProgF mK mV m m2 mF mF2 FK FV F F2 FF FO) 0 (dupP 13 7 8 9) /\
    Frag (decProgF mK mV m m2 mF mF2 FK FV F F2 FF FO) (0 + 17) (lgP 13 12 2) /\
    Frag (decProgF mK mV m m2 mF mF2 FK FV F F2 FF FO) (0 + 17 + 13) (dupP 12 1 8 9) /\
    Frag (decProgF mK mV m m2 mF mF2 FK FV F F2 FF FO) (0 + 17 + 13 + 17) (mvallP 12 10) /\
    Sub (decProgF mK mV m m2 mF mF2 FK FV F F2 FF FO) (0 + 17 + 13 + 17 + 5) (callAt (0 + 17 + 13 + 17 + 5) 11 10 2 3 4 5 mK FK) /\
    Sub (decProgF mK mV m m2 mF mF2 FK FV F F2 FF FO) (eB (0 + 17 + 13 + 17 + 5) mK 11 FK + 11)
      (callAt (eB (0 + 17 + 13 + 17 + 5) mK 11 FK + 11) 11 1 2 3 4 5 mV FV) /\
    Sub (decProgF mK mV m m2 mF mF2 FK FV F F2 FF FO) (zL mK mV FK FV)
      (loopProgO (zL mK mV FK FV) 7 8 9 11 1 2 3 4 5 6 m m2 10 (zO mK mV m m2 FK FV F F2) F F2) /\
    nthI (decProgF mK mV m m2 mF mF2 FK FV F F2 FF FO) (zO mK mV m m2 FK FV F F2) = some (Ins.push 10 false) /\
    Sub (decProgF mK mV m m2 mF mF2 FK FV F F2 FF FO) (zO mK mV m m2 FK FV F F2 + 1)
      (loopProgO (zO mK mV m m2 FK FV F F2 + 1) 7 8 9 11 1 2 3 4 5 6 mF mF2 10 (zF mK mV m m2 mF mF2 FK FV F F2 FF FO) FF FO) /\
    Frag (decProgF mK mV m m2 mF mF2 FK FV F F2 FF FO) (zF mK mV m m2 mF mF2 FK FV F F2 FF FO) (mvallP 1 16) := by
  have s0 := Found.Pnp410.sub_self (decProgF mK mV m m2 mF mF2 FK FV F F2 FF FO)
  have l1 : 0 + (shiftL 0 (dupP 13 7 8 9)).length = 0 + 17 := rfl
  have l2 : 0 + 17 + (shiftL 17 (lgP 13 12 2)).length = 0 + 17 + 13 := rfl
  have l3 : 0 + 17 + 13 + (shiftL 30 (dupP 12 1 8 9)).length = 0 + 17 + 13 + 17 := rfl
  have l4 : 0 + 17 + 13 + 17 + (shiftL 47 (mvallP 12 10)).length = 52 := rfl
  have l5 : 52 + (callAt 52 11 10 2 3 4 5 mK FK).length = zV mK FK := Found.Sl3457.len_callAt 52 11 10 2 3 4 5 mK FK
  have l6 : zV mK FK + (callAt (zV mK FK) 11 1 2 3 4 5 mV FV).length = zL mK mV FK FV :=
    Found.Sl3457.len_callAt (zV mK FK) 11 1 2 3 4 5 mV FV
  have l7 : zL mK mV FK FV + (loopProgO (zL mK mV FK FV) 7 8 9 11 1 2 3 4 5 6 m m2 10 (zO mK mV m m2 FK FV F F2) F F2).length =
      zO mK mV m m2 FK FV F F2 := len_loopProgO _ 7 8 9 11 1 2 3 4 5 6 m m2 10 _ F F2
  have l8 : zO mK mV m m2 FK FV F F2 + [Ins.push 10 false].length = zO mK mV m m2 FK FV F F2 + 1 := rfl
  have l9 : zO mK mV m m2 FK FV F F2 + 1 + (loopProgO (zO mK mV m m2 FK FV F F2 + 1) 7 8 9 11 1 2 3 4 5 6 mF mF2 10
      (zF mK mV m m2 mF mF2 FK FV F F2 FF FO) FF FO).length = zF mK mV m m2 mF mF2 FK FV F F2 FF FO :=
    len_loopProgO _ 7 8 9 11 1 2 3 4 5 6 mF mF2 10 _ FF FO
  have s1 := sub_app_r _ _ _ _ s0
  rw [l1] at s1
  have s2 := sub_app_r _ _ _ _ s1
  rw [l2] at s2
  have s3 := sub_app_r _ _ _ _ s2
  rw [l3] at s3
  have s4 := sub_app_r _ _ _ _ s3
  rw [l4] at s4
  have s5 := sub_app_r _ _ _ _ s4
  rw [l5] at s5
  have s6 := sub_app_r _ _ _ _ s5
  rw [l6] at s6
  have s7 := sub_app_r _ _ _ _ s6
  rw [l7] at s7
  have s8 := sub_app_r _ _ _ _ s7
  rw [l8] at s8
  have s9 := sub_app_r _ _ _ _ s8
  rw [l9] at s9
  exact ⟨frag_of_sub _ _ _ (sub_app_l _ _ _ _ s0), frag_of_sub _ _ _ (sub_app_l _ _ _ _ s1),
    frag_of_sub _ _ _ (sub_app_l _ _ _ _ s2), frag_of_sub _ _ _ (sub_app_l _ _ _ _ s3), sub_app_l _ _ _ _ s4,
    sub_app_l _ _ _ _ s5, sub_app_l _ _ _ _ s6, sub_app_l _ _ _ _ s7 0 _ rfl, sub_app_l _ _ _ _ s8, frag_of_sub _ _ _ s9⟩

end Found.Sl3549

#print axioms Found.Sl3549.decF_layout

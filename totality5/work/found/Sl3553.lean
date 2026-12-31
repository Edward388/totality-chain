/-
  T330 generated piece Sl3553 (gen_seedless.py from found/Pnp3553, seedless count of Pnp3613/Pnp3614). found/Sl3553 -- H67 route (i), step 8f-5b-4a: the decider program with a prep call and a final phase.
  The scan of the table in the final phase needs the vote circuit V of the search, which depends only on the round-N
  state. So decProgG (Pnp3553) gets a prep call before the clearing pop: at zO the call callAt zO 11 1 2 3 4 5 mP FP
  (Pnp3403) replaces the state in register 1 by hP (false :: v); it ends at zP, where register 10 is cleared, one mark is
  pushed, and the phase loop with the step program FF and the update program FO runs at base zP + 2 and exits at zH,
  where mvallP 1 16 moves the answer (decProgH, decH_layout).
    * zP, zH, decProgH, decH_layout.
  CIC dependence: none.
-/
import found.Sl3549
import found.Pnp2907
import found.Pnp3614
namespace Found.Sl3553
set_option autoImplicit false
open Found.Pnp20 (Ins nthI upd)
open Found.Pnp21 (Frag Runs runs_seq)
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

/-- the end of the prep call. -/
def zP (mK mV m m2 mP : Nat) (FK FV F F2 FP : List Ins) : Nat := eB (zO mK mV m m2 FK FV F F2) mP 11 FP + 11

/-- the end of the final phase loop. -/
def zH (mK mV m m2 mP mF mF2 : Nat) (FK FV F F2 FP FF FO : List Ins) : Nat :=
  eB (exA (zP mK mV m m2 mP FK FV F F2 FP + 2 + 1 + 17) 11 mF FF) mF2 11 FO + 11 + 1

/-- **the decider program with a prep call and a final phase.** -/
def decProgH (mK mV m m2 mP mF mF2 : Nat) (FK FV F F2 FP FF FO : List Ins) : List Ins :=
  shiftL 0 (dupP 13 7 8 9) ++ (shiftL 17 (lgP 13 12 2) ++ (shiftL 30 (dupP 12 1 8 9) ++ (shiftL 47 (mvallP 12 10) ++
  (callAt 52 11 10 2 3 4 5 mK FK ++ (callAt (zV mK FK) 11 1 2 3 4 5 mV FV ++
  (loopProgO (zL mK mV FK FV) 7 8 9 11 1 2 3 4 5 6 m m2 10 (zO mK mV m m2 FK FV F F2) F F2 ++
  (callAt (zO mK mV m m2 FK FV F F2) 11 1 2 3 4 5 mP FP ++
  ([Ins.pop 10 (zP mK mV m m2 mP FK FV F F2 FP + 1) (zP mK mV m m2 mP FK FV F F2 FP) (zP mK mV m m2 mP FK FV F F2 FP),
    Ins.push 10 false] ++
  (loopProgO (zP mK mV m m2 mP FK FV F F2 FP + 2) 7 8 9 11 1 2 3 4 5 6 mF mF2 10 (zH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO) FF FO ++
   shiftL (zH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO) (mvallP 1 16))))))))))

/-- **where the blocks of decProgH sit.** -/
theorem decH_layout (mK mV m m2 mP mF mF2 : Nat) (FK FV F F2 FP FF FO : List Ins) :
    Frag (decProgH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO) 0 (dupP 13 7 8 9) /\
    Frag (decProgH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO) (0 + 17) (lgP 13 12 2) /\
    Frag (decProgH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO) (0 + 17 + 13) (dupP 12 1 8 9) /\
    Frag (decProgH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO) (0 + 17 + 13 + 17) (mvallP 12 10) /\
    Sub (decProgH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO) (0 + 17 + 13 + 17 + 5) (callAt (0 + 17 + 13 + 17 + 5) 11 10 2 3 4 5 mK FK) /\
    Sub (decProgH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO) (eB (0 + 17 + 13 + 17 + 5) mK 11 FK + 11)
      (callAt (eB (0 + 17 + 13 + 17 + 5) mK 11 FK + 11) 11 1 2 3 4 5 mV FV) /\
    Sub (decProgH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO) (zL mK mV FK FV)
      (loopProgO (zL mK mV FK FV) 7 8 9 11 1 2 3 4 5 6 m m2 10 (zO mK mV m m2 FK FV F F2) F F2) /\
    Sub (decProgH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO) (zO mK mV m m2 FK FV F F2)
      (callAt (zO mK mV m m2 FK FV F F2) 11 1 2 3 4 5 mP FP) /\
    nthI (decProgH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO) (zP mK mV m m2 mP FK FV F F2 FP) =
      some (Ins.pop 10 (zP mK mV m m2 mP FK FV F F2 FP + 1) (zP mK mV m m2 mP FK FV F F2 FP) (zP mK mV m m2 mP FK FV F F2 FP)) /\
    nthI (decProgH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO) (zP mK mV m m2 mP FK FV F F2 FP + 1) = some (Ins.push 10 false) /\
    Sub (decProgH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO) (zP mK mV m m2 mP FK FV F F2 FP + 2)
      (loopProgO (zP mK mV m m2 mP FK FV F F2 FP + 2) 7 8 9 11 1 2 3 4 5 6 mF mF2 10 (zH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO) FF FO) /\
    Frag (decProgH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO) (zH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO) (mvallP 1 16) := by
  have s0 := Found.Pnp410.sub_self (decProgH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO)
  have l1 : 0 + (shiftL 0 (dupP 13 7 8 9)).length = 0 + 17 := rfl
  have l2 : 0 + 17 + (shiftL 17 (lgP 13 12 2)).length = 0 + 17 + 13 := rfl
  have l3 : 0 + 17 + 13 + (shiftL 30 (dupP 12 1 8 9)).length = 0 + 17 + 13 + 17 := rfl
  have l4 : 0 + 17 + 13 + 17 + (shiftL 47 (mvallP 12 10)).length = 52 := rfl
  have l5 : 52 + (callAt 52 11 10 2 3 4 5 mK FK).length = zV mK FK := Found.Sl3457.len_callAt 52 11 10 2 3 4 5 mK FK
  have l6 : zV mK FK + (callAt (zV mK FK) 11 1 2 3 4 5 mV FV).length = zL mK mV FK FV :=
    Found.Sl3457.len_callAt (zV mK FK) 11 1 2 3 4 5 mV FV
  have l7 : zL mK mV FK FV + (loopProgO (zL mK mV FK FV) 7 8 9 11 1 2 3 4 5 6 m m2 10 (zO mK mV m m2 FK FV F F2) F F2).length =
      zO mK mV m m2 FK FV F F2 := len_loopProgO _ 7 8 9 11 1 2 3 4 5 6 m m2 10 _ F F2
  have l7b : zO mK mV m m2 FK FV F F2 + (callAt (zO mK mV m m2 FK FV F F2) 11 1 2 3 4 5 mP FP).length =
      zP mK mV m m2 mP FK FV F F2 FP := Found.Sl3457.len_callAt _ 11 1 2 3 4 5 mP FP
  have l8 : zP mK mV m m2 mP FK FV F F2 FP + [Ins.pop 10 (zP mK mV m m2 mP FK FV F F2 FP + 1) (zP mK mV m m2 mP FK FV F F2 FP)
      (zP mK mV m m2 mP FK FV F F2 FP), Ins.push 10 false].length = zP mK mV m m2 mP FK FV F F2 FP + 2 := rfl
  have l9 : zP mK mV m m2 mP FK FV F F2 FP + 2 + (loopProgO (zP mK mV m m2 mP FK FV F F2 FP + 2) 7 8 9 11 1 2 3 4 5 6 mF mF2 10
      (zH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO) FF FO).length = zH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO :=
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
  have s7b := sub_app_r _ _ _ _ s7
  rw [l7b] at s7b
  have s8 := sub_app_r _ _ _ _ s7b
  rw [l8] at s8
  have s9 := sub_app_r _ _ _ _ s8
  rw [l9] at s9
  exact ⟨frag_of_sub _ _ _ (sub_app_l _ _ _ _ s0), frag_of_sub _ _ _ (sub_app_l _ _ _ _ s1),
    frag_of_sub _ _ _ (sub_app_l _ _ _ _ s2), frag_of_sub _ _ _ (sub_app_l _ _ _ _ s3), sub_app_l _ _ _ _ s4,
    sub_app_l _ _ _ _ s5, sub_app_l _ _ _ _ s6, sub_app_l _ _ _ _ s7, sub_app_l _ _ _ _ s7b 0 _ rfl, sub_app_l _ _ _ _ s7b 1 _ rfl,
    sub_app_l _ _ _ _ s8, frag_of_sub _ _ _ s9⟩

end Found.Sl3553

#print axioms Found.Sl3553.decH_layout

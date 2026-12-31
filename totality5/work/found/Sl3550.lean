/-
  T330 generated piece Sl3550 (gen_seedless.py from found/Pnp3550, seedless count of Pnp3613/Pnp3614). found/Sl3550 -- H67 route (i), step 8f-5b-2': the decider program with a final phase, with the counter cleared.
  The round loop of decProgF (Pnp3549) leaves the counter register 10 in a state its invariant QL does not fix, so the final
  phase is entered after clearing it: at zO the one-instruction loop pop 10 (zO + 1) zO zO empties register 10 (Pnp2907
  clr_run), at zO + 1 one mark is pushed, then the phase loop runs once at base zO + 2 with the step
  program FF and the update program FO and exits at zG, where mvallP 1 16 moves the answer to register 16 (decProgG).
    * zG, decProgG, decG_layout.
  CIC dependence: none.
-/
import found.Sl3549
import found.Pnp2907
import found.Pnp3614
namespace Found.Sl3550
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

/-- the end of the final phase loop. -/
def zG (mK mV m m2 mF mF2 : Nat) (FK FV F F2 FF FO : List Ins) : Nat :=
  eB (exA (zO mK mV m m2 FK FV F F2 + 2 + 1 + 17) 11 mF FF) mF2 11 FO + 11 + 1

/-- **the decider program with a final phase, the counter cleared first.** -/
def decProgG (mK mV m m2 mF mF2 : Nat) (FK FV F F2 FF FO : List Ins) : List Ins :=
  shiftL 0 (dupP 13 7 8 9) ++ (shiftL 17 (lgP 13 12 2) ++ (shiftL 30 (dupP 12 1 8 9) ++ (shiftL 47 (mvallP 12 10) ++
  (callAt 52 11 10 2 3 4 5 mK FK ++ (callAt (zV mK FK) 11 1 2 3 4 5 mV FV ++
  (loopProgO (zL mK mV FK FV) 7 8 9 11 1 2 3 4 5 6 m m2 10 (zO mK mV m m2 FK FV F F2) F F2 ++
  ([Ins.pop 10 (zO mK mV m m2 FK FV F F2 + 1) (zO mK mV m m2 FK FV F F2) (zO mK mV m m2 FK FV F F2), Ins.push 10 false] ++
  (loopProgO (zO mK mV m m2 FK FV F F2 + 2) 7 8 9 11 1 2 3 4 5 6 mF mF2 10 (zG mK mV m m2 mF mF2 FK FV F F2 FF FO) FF FO ++
   shiftL (zG mK mV m m2 mF mF2 FK FV F F2 FF FO) (mvallP 1 16)))))))))

/-- **where the blocks of decProgG sit.** -/
theorem decG_layout (mK mV m m2 mF mF2 : Nat) (FK FV F F2 FF FO : List Ins) :
    Frag (decProgG mK mV m m2 mF mF2 FK FV F F2 FF FO) 0 (dupP 13 7 8 9) /\
    Frag (decProgG mK mV m m2 mF mF2 FK FV F F2 FF FO) (0 + 17) (lgP 13 12 2) /\
    Frag (decProgG mK mV m m2 mF mF2 FK FV F F2 FF FO) (0 + 17 + 13) (dupP 12 1 8 9) /\
    Frag (decProgG mK mV m m2 mF mF2 FK FV F F2 FF FO) (0 + 17 + 13 + 17) (mvallP 12 10) /\
    Sub (decProgG mK mV m m2 mF mF2 FK FV F F2 FF FO) (0 + 17 + 13 + 17 + 5) (callAt (0 + 17 + 13 + 17 + 5) 11 10 2 3 4 5 mK FK) /\
    Sub (decProgG mK mV m m2 mF mF2 FK FV F F2 FF FO) (eB (0 + 17 + 13 + 17 + 5) mK 11 FK + 11)
      (callAt (eB (0 + 17 + 13 + 17 + 5) mK 11 FK + 11) 11 1 2 3 4 5 mV FV) /\
    Sub (decProgG mK mV m m2 mF mF2 FK FV F F2 FF FO) (zL mK mV FK FV)
      (loopProgO (zL mK mV FK FV) 7 8 9 11 1 2 3 4 5 6 m m2 10 (zO mK mV m m2 FK FV F F2) F F2) /\
    nthI (decProgG mK mV m m2 mF mF2 FK FV F F2 FF FO) (zO mK mV m m2 FK FV F F2) =
      some (Ins.pop 10 (zO mK mV m m2 FK FV F F2 + 1) (zO mK mV m m2 FK FV F F2) (zO mK mV m m2 FK FV F F2)) /\
    nthI (decProgG mK mV m m2 mF mF2 FK FV F F2 FF FO) (zO mK mV m m2 FK FV F F2 + 1) = some (Ins.push 10 false) /\
    Sub (decProgG mK mV m m2 mF mF2 FK FV F F2 FF FO) (zO mK mV m m2 FK FV F F2 + 2)
      (loopProgO (zO mK mV m m2 FK FV F F2 + 2) 7 8 9 11 1 2 3 4 5 6 mF mF2 10 (zG mK mV m m2 mF mF2 FK FV F F2 FF FO) FF FO) /\
    Frag (decProgG mK mV m m2 mF mF2 FK FV F F2 FF FO) (zG mK mV m m2 mF mF2 FK FV F F2 FF FO) (mvallP 1 16) := by
  have s0 := Found.Pnp410.sub_self (decProgG mK mV m m2 mF mF2 FK FV F F2 FF FO)
  have l1 : 0 + (shiftL 0 (dupP 13 7 8 9)).length = 0 + 17 := rfl
  have l2 : 0 + 17 + (shiftL 17 (lgP 13 12 2)).length = 0 + 17 + 13 := rfl
  have l3 : 0 + 17 + 13 + (shiftL 30 (dupP 12 1 8 9)).length = 0 + 17 + 13 + 17 := rfl
  have l4 : 0 + 17 + 13 + 17 + (shiftL 47 (mvallP 12 10)).length = 52 := rfl
  have l5 : 52 + (callAt 52 11 10 2 3 4 5 mK FK).length = zV mK FK := Found.Sl3457.len_callAt 52 11 10 2 3 4 5 mK FK
  have l6 : zV mK FK + (callAt (zV mK FK) 11 1 2 3 4 5 mV FV).length = zL mK mV FK FV :=
    Found.Sl3457.len_callAt (zV mK FK) 11 1 2 3 4 5 mV FV
  have l7 : zL mK mV FK FV + (loopProgO (zL mK mV FK FV) 7 8 9 11 1 2 3 4 5 6 m m2 10 (zO mK mV m m2 FK FV F F2) F F2).length =
      zO mK mV m m2 FK FV F F2 := len_loopProgO _ 7 8 9 11 1 2 3 4 5 6 m m2 10 _ F F2
  have l8 : zO mK mV m m2 FK FV F F2 + [Ins.pop 10 (zO mK mV m m2 FK FV F F2 + 1) (zO mK mV m m2 FK FV F F2)
      (zO mK mV m m2 FK FV F F2), Ins.push 10 false].length = zO mK mV m m2 FK FV F F2 + 2 := rfl
  have l9 : zO mK mV m m2 FK FV F F2 + 2 + (loopProgO (zO mK mV m m2 FK FV F F2 + 2) 7 8 9 11 1 2 3 4 5 6 mF mF2 10
      (zG mK mV m m2 mF mF2 FK FV F F2 FF FO) FF FO).length = zG mK mV m m2 mF mF2 FK FV F F2 FF FO :=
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
    sub_app_l _ _ _ _ s5, sub_app_l _ _ _ _ s6, sub_app_l _ _ _ _ s7 0 _ rfl, sub_app_l _ _ _ _ s7 1 _ rfl,
    sub_app_l _ _ _ _ s8, frag_of_sub _ _ _ s9⟩

end Found.Sl3550

#print axioms Found.Sl3550.decG_layout

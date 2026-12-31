/-
  T330 generated piece Sl3484 (gen_seedless.py from found/Pnp3484, seedless count of Pnp3613/Pnp3614). found/Sl3484 -- H67 route (i), near-linear decider, step (c4g-14c-8f-4b): the decider program.
  decProg lays out, from address 0: the head fragments dupP 13 7 8 9 (at 0), lgP 13 12 2 (at 17), dupP 12 1 8 9 (at 30),
  mvallP 12 10 (at 47), the mark call at 52 (register 10, program FK), the start-state call at zV = eB 52 mK 11 FK + 11
  (register 1, program FV), the round loop loopProgO at zL = eB zV mV 11 FV + 11 with exit zO, the output call at zO
  (register 1, program FO) and mvallP 1 16 at zM = eB zO mO 11 FO + 11; its length is zM + 5 (dec_len). The fragments
  are put shifted (Pnp2882 shiftL), so they sit as Frag; the calls and the loop are absolute, so they sit as Sub
  (dec_layout). zO = eB (exA (zL + 18) 11 m F) m2 11 F2 + 12 is the end of the loop (len_loopProgO).
    * len_shiftL, frag_of_sub, len_loopProgO, zV, zL, zO, zM, decProg, dec_layout, dec_len.
  CIC dependence: none.
-/
import found.Sl3482
import found.Pnp3476
import found.Pnp3480
import found.Pnp2882
import lib.Semi
import found.Pnp3614
namespace Found.Sl3484
set_option autoImplicit false
open Found.Pnp20 (Ins nthI)
open Found.Pnp21 (Frag shift)
open Found.Owf129 (Sub sub_app_l sub_app_r)
open Found.Pnp3362 (eB)
open Found.Pnp3400 (exA)
open Found.Pnp3401 (roundBlk)
open Found.Pnp3403 (callAt)
open Found.Pnp2882 (shiftL)
open Found.Pnp2360 (dupP)
open Found.Pnp2343 (mvallP)
open Found.Pnp3467 (lgP)
open Found.Sl3482 (loopProgO)
open Found.Pnp2467 (len_app)

theorem len_shiftL (o : Nat) : forall P : List Ins, (shiftL o P).length = P.length
  | [] => rfl
  | _ :: P => congrArg Nat.succ (len_shiftL o P)

theorem frag_of_sub (prog : List Ins) (o : Nat) (P : List Ins) (h : Sub prog o (shiftL o P)) : Frag prog o P :=
  fun i ins hi => h i _ (Found.Pnp2882.nthI_map o P i ins hi)

theorem e_lp (o a b : Nat) : o + (1 + (a + (b + 1))) = o + 1 + a + b + 1 := by lib_nat

theorem len_loopProgO (o Tsrc T1 T2 s S T C Tc U Tb m m2 K ex : Nat) (F F2 : List Ins) :
    o + (loopProgO o Tsrc T1 T2 s S T C Tc U Tb m m2 K ex F F2).length = eB (exA (o + 1 + 17) s m F) m2 s F2 + 11 + 1 := by
  show o + ([Ins.pop K ex (o + 1) (o + 1)] ++ (roundBlk (o + 1) Tsrc T1 T2 s S T C Tc U Tb m F ++
    (callAt (exA (o + 1 + 17) s m F) s S T C Tc U m2 F2 ++ [Ins.jmp o]))).length = _
  rw [len_app, len_app, len_app]
  show o + (1 + ((roundBlk (o + 1) Tsrc T1 T2 s S T C Tc U Tb m F).length +
    ((callAt (exA (o + 1 + 17) s m F) s S T C Tc U m2 F2).length + 1))) = _
  rw [e_lp, Found.Sl3457.len_roundBlk, Found.Sl3457.len_callAt]

def zV (mK : Nat) (FK : List Ins) : Nat := eB 52 mK 11 FK + 11
def zL (mK mV : Nat) (FK FV : List Ins) : Nat := eB (zV mK FK) mV 11 FV + 11
def zO (mK mV m m2 : Nat) (FK FV F F2 : List Ins) : Nat := eB (exA (zL mK mV FK FV + 1 + 17) 11 m F) m2 11 F2 + 11 + 1
def zM (mK mV m m2 mO : Nat) (FK FV F F2 FO : List Ins) : Nat := eB (zO mK mV m m2 FK FV F F2) mO 11 FO + 11

/-- **the decider program.** -/
def decProg (mK mV m m2 mO : Nat) (FK FV F F2 FO : List Ins) : List Ins :=
  shiftL 0 (dupP 13 7 8 9) ++ (shiftL 17 (lgP 13 12 2) ++ (shiftL 30 (dupP 12 1 8 9) ++ (shiftL 47 (mvallP 12 10) ++
  (callAt 52 11 10 2 3 4 5 mK FK ++ (callAt (zV mK FK) 11 1 2 3 4 5 mV FV ++
  (loopProgO (zL mK mV FK FV) 7 8 9 11 1 2 3 4 5 6 m m2 10 (zO mK mV m m2 FK FV F F2) F F2 ++
  (callAt (zO mK mV m m2 FK FV F F2) 11 1 2 3 4 5 mO FO ++ shiftL (zM mK mV m m2 mO FK FV F F2 FO) (mvallP 1 16))))))))

/-- **where the blocks of the decider program sit.** -/
theorem dec_layout (mK mV m m2 mO : Nat) (FK FV F F2 FO : List Ins) :
    Frag (decProg mK mV m m2 mO FK FV F F2 FO) 0 (dupP 13 7 8 9) /\
    Frag (decProg mK mV m m2 mO FK FV F F2 FO) (0 + 17) (lgP 13 12 2) /\
    Frag (decProg mK mV m m2 mO FK FV F F2 FO) (0 + 17 + 13) (dupP 12 1 8 9) /\
    Frag (decProg mK mV m m2 mO FK FV F F2 FO) (0 + 17 + 13 + 17) (mvallP 12 10) /\
    Sub (decProg mK mV m m2 mO FK FV F F2 FO) (0 + 17 + 13 + 17 + 5) (callAt (0 + 17 + 13 + 17 + 5) 11 10 2 3 4 5 mK FK) /\
    Sub (decProg mK mV m m2 mO FK FV F F2 FO) (eB (0 + 17 + 13 + 17 + 5) mK 11 FK + 11)
      (callAt (eB (0 + 17 + 13 + 17 + 5) mK 11 FK + 11) 11 1 2 3 4 5 mV FV) /\
    Sub (decProg mK mV m m2 mO FK FV F F2 FO) (zL mK mV FK FV)
      (loopProgO (zL mK mV FK FV) 7 8 9 11 1 2 3 4 5 6 m m2 10 (zO mK mV m m2 FK FV F F2) F F2) /\
    Sub (decProg mK mV m m2 mO FK FV F F2 FO) (zO mK mV m m2 FK FV F F2)
      (callAt (zO mK mV m m2 FK FV F F2) 11 1 2 3 4 5 mO FO) /\
    Frag (decProg mK mV m m2 mO FK FV F F2 FO) (eB (zO mK mV m m2 FK FV F F2) mO 11 FO + 11) (mvallP 1 16) := by
  have s0 := Found.Pnp410.sub_self (decProg mK mV m m2 mO FK FV F F2 FO)
  have l1 : 0 + (shiftL 0 (dupP 13 7 8 9)).length = 0 + 17 := rfl
  have l2 : 0 + 17 + (shiftL 17 (lgP 13 12 2)).length = 0 + 17 + 13 := rfl
  have l3 : 0 + 17 + 13 + (shiftL 30 (dupP 12 1 8 9)).length = 0 + 17 + 13 + 17 := rfl
  have l4 : 0 + 17 + 13 + 17 + (shiftL 47 (mvallP 12 10)).length = 52 := rfl
  have l5 : 52 + (callAt 52 11 10 2 3 4 5 mK FK).length = zV mK FK := Found.Sl3457.len_callAt 52 11 10 2 3 4 5 mK FK
  have l6 : zV mK FK + (callAt (zV mK FK) 11 1 2 3 4 5 mV FV).length = zL mK mV FK FV :=
    Found.Sl3457.len_callAt (zV mK FK) 11 1 2 3 4 5 mV FV
  have l7 : zL mK mV FK FV + (loopProgO (zL mK mV FK FV) 7 8 9 11 1 2 3 4 5 6 m m2 10 (zO mK mV m m2 FK FV F F2) F F2).length =
      zO mK mV m m2 FK FV F F2 := len_loopProgO _ 7 8 9 11 1 2 3 4 5 6 m m2 10 _ F F2
  have l8 : zO mK mV m m2 FK FV F F2 + (callAt (zO mK mV m m2 FK FV F F2) 11 1 2 3 4 5 mO FO).length =
      zM mK mV m m2 mO FK FV F F2 FO := Found.Sl3457.len_callAt _ 11 1 2 3 4 5 mO FO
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
  exact ⟨frag_of_sub _ _ _ (sub_app_l _ _ _ _ s0), frag_of_sub _ _ _ (sub_app_l _ _ _ _ s1),
    frag_of_sub _ _ _ (sub_app_l _ _ _ _ s2), frag_of_sub _ _ _ (sub_app_l _ _ _ _ s3), sub_app_l _ _ _ _ s4,
    sub_app_l _ _ _ _ s5, sub_app_l _ _ _ _ s6, sub_app_l _ _ _ _ s7, frag_of_sub _ _ _ s8⟩

theorem e_len (a b c d e f g h i : Nat) :
    a + (b + (c + (d + (e + (f + (g + (h + i))))))) = a + b + c + d + e + f + g + h + i := by lib_nat

/-- the decider program ends right after the output move. -/
theorem dec_len (mK mV m m2 mO : Nat) (FK FV F F2 FO : List Ins) :
    (decProg mK mV m m2 mO FK FV F F2 FO).length = zM mK mV m m2 mO FK FV F F2 FO + 5 := by
  unfold decProg
  rw [len_app, len_app, len_app, len_app, len_app, len_app, len_app, len_app]
  have l4 : (shiftL 0 (dupP 13 7 8 9)).length + (shiftL 17 (lgP 13 12 2)).length + (shiftL 30 (dupP 12 1 8 9)).length +
      (shiftL 47 (mvallP 12 10)).length = 52 := rfl
  rw [e_len, l4, Found.Sl3457.len_callAt]
  show zV mK FK + (callAt (zV mK FK) 11 1 2 3 4 5 mV FV).length + _ + _ + _ = _
  rw [Found.Sl3457.len_callAt]
  show zL mK mV FK FV + _ + _ + _ = _
  rw [len_loopProgO]
  show zO mK mV m m2 FK FV F F2 + (callAt (zO mK mV m m2 FK FV F F2) 11 1 2 3 4 5 mO FO).length + _ = _
  rw [Found.Sl3457.len_callAt]
  rfl

end Found.Sl3484

#print axioms Found.Sl3484.len_shiftL
#print axioms Found.Sl3484.frag_of_sub
#print axioms Found.Sl3484.e_lp
#print axioms Found.Sl3484.len_loopProgO
#print axioms Found.Sl3484.dec_layout
#print axioms Found.Sl3484.e_len
#print axioms Found.Sl3484.dec_len

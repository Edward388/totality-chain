/-
  T330 piece 3589. found/Pnp3589 -- H67 route (i), step 8f-6l: the decider with no clock ends at its length and is closed.
  decProgH (the copy Nc3553, built from the blocks with no clock) has length zH + 5, the address where its run ends
  (decH_len). If every called program is closed at its length (Pnp3587: clamp them), every jump target of the decider
  is at most its length (decH_closed): the phase loop is closed at its end when its exit lies before (cl_loop), and
  the other parts are the closed blocks of Pnp3588 and concrete pieces. With Pnp2367.runs_inside, every run of the
  decider to its end can then be cut to a run of at most as many steps that stays inside the program (decH_inside).
    * shiftL_map, e_len11, decH_len, cl_loop, decH_closed, decH_inside.
  CIC dependence: none.
-/
import found.Nc3553
import found.Pnp3588
import lib.Semi
namespace Found.Pnp3589
set_option autoImplicit false
open Found.Pnp3585 (eB exA callAt roundBlk)
open Found.Pnp20 (Ins)
open Found.Pnp21 (Runs shift)
open Found.Pnp68 (Inside)
open Found.Pnp2882 (shiftL)
open Found.Pnp2360 (dupP)
open Found.Pnp2343 (mvallP)
open Found.Pnp3467 (lgP)
open Found.Nc3482 (loopProgO)
open Found.Nc3484 (zV zL zO len_loopProgO len_shiftL)
open Found.Nc3553 (zP zH decProgH)
open Found.Pnp2367 (closedB insB)
open Found.Pnp2404 (closed_shift le_ble)
open Found.Pnp3588 (cl_step cl_call cl_blk le_z1 le_ex)
open Found.Pnp2467 (len_app)

theorem shiftL_map (o : Nat) : forall P : List Ins, shiftL o P = P.map (shift o)
  | [] => rfl
  | i :: P => congrArg (List.cons (shift o i)) (shiftL_map o P)

theorem e_len11 (a b c d e f g h i j k : Nat) :
    a + (b + (c + (d + (e + (f + (g + (h + (i + (j + k))))))))) = a + b + c + d + e + f + g + h + i + j + k := by lib_nat

/-- **the decider with no clock ends at zH + 5.** -/
theorem decH_len (mK mV m m2 mP mF mF2 : Nat) (FK FV F F2 FP FF FO : List Ins) :
    (decProgH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO).length = zH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO + 5 := by
  unfold decProgH
  rw [len_app, len_app, len_app, len_app, len_app, len_app, len_app, len_app, len_app, len_app]
  have l4 : (shiftL 0 (dupP 13 7 8 9)).length + (shiftL 17 (lgP 13 12 2)).length + (shiftL 30 (dupP 12 1 8 9)).length +
      (shiftL 47 (mvallP 12 10)).length = 52 := rfl
  have eV : 52 + (callAt 52 11 10 2 3 4 5 mK FK).length = zV mK FK := Found.Pnp3585.len_callAt 52 11 10 2 3 4 5 mK FK
  have eL : zV mK FK + (callAt (zV mK FK) 11 1 2 3 4 5 mV FV).length = zL mK mV FK FV := Found.Pnp3585.len_callAt _ _ _ _ _ _ _ _ _
  have eO : zL mK mV FK FV + (loopProgO (zL mK mV FK FV) 7 8 9 11 1 2 3 4 5 6 m m2 10 (zO mK mV m m2 FK FV F F2) F F2).length =
      zO mK mV m m2 FK FV F F2 := len_loopProgO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have eP : zO mK mV m m2 FK FV F F2 + (callAt (zO mK mV m m2 FK FV F F2) 11 1 2 3 4 5 mP FP).length = zP mK mV m m2 mP FK FV F F2 FP :=
    Found.Pnp3585.len_callAt _ _ _ _ _ _ _ _ _
  have e2 : zP mK mV m m2 mP FK FV F F2 FP + [Ins.pop 10 (zP mK mV m m2 mP FK FV F F2 FP + 1) (zP mK mV m m2 mP FK FV F F2 FP)
      (zP mK mV m m2 mP FK FV F F2 FP), Ins.push 10 false].length = zP mK mV m m2 mP FK FV F F2 FP + 2 := rfl
  have eH : zP mK mV m m2 mP FK FV F F2 FP + 2 + (loopProgO (zP mK mV m m2 mP FK FV F F2 FP + 2) 7 8 9 11 1 2 3 4 5 6 mF mF2 10
      (zH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO) FF FO).length = zH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO := len_loopProgO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  rw [e_len11, l4, eV, eL, eO, eP, e2, eH, len_shiftL]
  rfl

/-- **the phase loop with no clock is closed at its end when its exit is not after it.** -/
theorem cl_loop (o Tsrc T1 T2 s S T C Tc U Tb m m2 K ex : Nat) (F F2 : List Ins) (hF : closedB F.length F = true)
    (hF2 : closedB F2.length F2 = true) (hex : ex <= eB (exA (o + 1 + 17) s m F) m2 s F2 + 11 + 1) :
    closedB (eB (exA (o + 1 + 17) s m F) m2 s F2 + 11 + 1) (loopProgO o Tsrc T1 T2 s S T C Tc U Tb m m2 K ex F F2) = true := by
  have hb : exA (o + 1 + 17) s m F <= eB (exA (o + 1 + 17) s m F) m2 s F2 + 11 :=
    Nat.le_trans (Nat.le_add_right _ 11) (Nat.le_trans (Found.Pnp3588.le_eD _ F2) (Nat.le_add_right _ 11))
  have ho1 : o + 1 <= exA (o + 1 + 17) s m F :=
    Nat.le_trans (Nat.le_add_right (o + 1) 17) (Nat.le_trans (Nat.le_succ _) (Nat.le_trans (le_z1 (o + 1 + 17) F) (le_ex (o + 1 + 17) F)))
  have hN : eB (exA (o + 1 + 17) s m F) m2 s F2 + 11 <= eB (exA (o + 1 + 17) s m F) m2 s F2 + 11 + 1 := Nat.le_succ _
  have hj := Found.Pnp2418.cl_jmp (eB (exA (o + 1 + 17) s m F) m2 s F2 + 11 + 1) o
    (Nat.le_trans (Nat.le_succ o) (Nat.le_trans ho1 (Nat.le_trans hb hN))) [] rfl
  have t2 := cl_step _ _ _ _ (cl_call (exA (o + 1 + 17) s m F) s S T C Tc U F2 hF2) hN hj
  have t1 : closedB (eB (exA (o + 1 + 17) s m F) m2 s F2 + 11 + 1) (roundBlk (o + 1) Tsrc T1 T2 s S T C Tc U Tb m F ++
      (callAt (exA (o + 1 + 17) s m F) s S T C Tc U m2 F2 ++ [Ins.jmp o])) = true :=
    cl_step _ _ _ _ (cl_blk (o + 1) Tsrc T1 T2 s S T C Tc U Tb F hF) (Nat.le_trans hb hN) t2
  show (insB _ (Ins.pop K ex (o + 1) (o + 1)) && closedB _ (roundBlk (o + 1) Tsrc T1 T2 s S T C Tc U Tb m F ++
    (callAt (exA (o + 1 + 17) s m F) s S T C Tc U m2 F2 ++ [Ins.jmp o]))) = true
  rw [t1]
  show ((Nat.ble ex _ && (Nat.ble (o + 1) _ && Nat.ble (o + 1) _)) && true) = true
  have h1 := Nat.le_trans ho1 (Nat.le_trans hb hN)
  rw [le_ble _ _ hex, le_ble _ _ h1]
  rfl

theorem le_len (a : Nat) (l : List Ins) (b : Nat) (h : a + l.length = b) : a <= b := Nat.le.intro h

/-- **the decider with no clock is closed at its length.** -/
theorem decH_closed (mK mV m m2 mP mF mF2 : Nat) (FK FV F F2 FP FF FO : List Ins) (hK : closedB FK.length FK = true)
    (hV : closedB FV.length FV = true) (h1 : closedB F.length F = true) (h2 : closedB F2.length F2 = true)
    (hP : closedB FP.length FP = true) (hFF : closedB FF.length FF = true) (hO : closedB FO.length FO = true) :
    closedB (decProgH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO).length (decProgH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO) = true := by
  rw [decH_len]
  have eV : 52 + (callAt 52 11 10 2 3 4 5 mK FK).length = zV mK FK := Found.Pnp3585.len_callAt 52 11 10 2 3 4 5 mK FK
  have eL : zV mK FK + (callAt (zV mK FK) 11 1 2 3 4 5 mV FV).length = zL mK mV FK FV := Found.Pnp3585.len_callAt _ _ _ _ _ _ _ _ _
  have eO := len_loopProgO (zL mK mV FK FV) 7 8 9 11 1 2 3 4 5 6 m m2 10 (zO mK mV m m2 FK FV F F2) F F2
  have eP : zO mK mV m m2 FK FV F F2 + (callAt (zO mK mV m m2 FK FV F F2) 11 1 2 3 4 5 mP FP).length = zP mK mV m m2 mP FK FV F F2 FP :=
    Found.Pnp3585.len_callAt _ _ _ _ _ _ _ _ _
  have eH := len_loopProgO (zP mK mV m m2 mP FK FV F F2 FP + 2) 7 8 9 11 1 2 3 4 5 6 mF mF2 10 (zH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO) FF FO
  have aH : zH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO <= zH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO + 5 := Nat.le_add_right _ 5
  have aP2 : zP mK mV m m2 mP FK FV F F2 FP + 2 <= zH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO + 5 := Nat.le_trans (le_len _ _ _ eH) aH
  have aP : zP mK mV m m2 mP FK FV F F2 FP <= zH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO + 5 := Nat.le_trans (Nat.le_add_right _ 2) aP2
  have aO : zO mK mV m m2 FK FV F F2 <= zH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO + 5 := Nat.le_trans (le_len _ _ _ eP) aP
  have aL : zL mK mV FK FV <= zH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO + 5 := Nat.le_trans (le_len _ _ _ eO) aO
  have aV : zV mK FK <= zH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO + 5 := Nat.le_trans (le_len _ _ _ eL) aL
  have a52 : 52 <= zH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO + 5 := Nat.le_trans (le_len _ _ _ eV) aV
  have c11 : closedB (zH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO + 5) (shiftL (zH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO) (mvallP 1 16)) = true := by
    rw [shiftL_map]; exact closed_shift 5 _ (mvallP 1 16) rfl
  have c10 := cl_step _ _ _ _ (cl_loop (zP mK mV m m2 mP FK FV F F2 FP + 2) 7 8 9 11 1 2 3 4 5 6 mF mF2 10 (zH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO) FF FO
    hFF hO (Nat.le_refl _)) aH c11
  have c9 : closedB (zH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO + 5) ([Ins.pop 10 (zP mK mV m m2 mP FK FV F F2 FP + 1) (zP mK mV m m2 mP FK FV F F2 FP)
      (zP mK mV m m2 mP FK FV F F2 FP), Ins.push 10 false] ++
      loopProgO (zP mK mV m m2 mP FK FV F F2 FP + 2) 7 8 9 11 1 2 3 4 5 6 mF mF2 10 (zH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO) FF FO ++
      shiftL (zH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO) (mvallP 1 16)) = true := by
    show (insB _ (Ins.pop 10 (zP mK mV m m2 mP FK FV F F2 FP + 1) (zP mK mV m m2 mP FK FV F F2 FP)
      (zP mK mV m m2 mP FK FV F F2 FP)) && (true && closedB _ (loopProgO (zP mK mV m m2 mP FK FV F F2 FP + 2) 7 8 9 11 1 2 3 4 5 6 mF mF2 10 (zH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO) FF FO ++
      shiftL (zH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO) (mvallP 1 16)))) = true
    rw [c10]
    show ((Nat.ble (zP mK mV m m2 mP FK FV F F2 FP + 1) _ && (Nat.ble (zP mK mV m m2 mP FK FV F F2 FP) _ &&
      Nat.ble (zP mK mV m m2 mP FK FV F F2 FP) _)) && (true && true)) = true
    rw [le_ble _ _ (Nat.le_trans (Nat.le_succ _) aP2), le_ble _ _ aP]
    rfl
  have c8 := cl_step _ _ _ _ (cl_call (zO mK mV m m2 FK FV F F2) 11 1 2 3 4 5 FP hP) aP c9
  have c7 := cl_step _ _ _ _ (cl_loop (zL mK mV FK FV) 7 8 9 11 1 2 3 4 5 6 m m2 10 (zO mK mV m m2 FK FV F F2) F F2 h1 h2
    (Nat.le_refl _)) aO c8
  have c6 := cl_step _ _ _ _ (cl_call (zV mK FK) 11 1 2 3 4 5 FV hV) aL c7
  have c5 := cl_step _ _ _ _ (cl_call 52 11 10 2 3 4 5 FK hK) aV c6
  have c4 := cl_step _ 52 _ _ (rfl : closedB 52 (shiftL 47 (mvallP 12 10)) = true) a52 c5
  have c3 := cl_step _ 47 _ _ (rfl : closedB 47 (shiftL 30 (dupP 12 1 8 9)) = true) (Nat.le_trans (Nat.le.intro (k := 5) rfl) a52) c4
  have c2 := cl_step _ 30 _ _ (rfl : closedB 30 (shiftL 17 (lgP 13 12 2)) = true) (Nat.le_trans (Nat.le.intro (k := 22) rfl) a52) c3
  exact cl_step _ 17 _ _ (rfl : closedB 17 (shiftL 0 (dupP 13 7 8 9)) = true) (Nat.le_trans (Nat.le.intro (k := 35) rfl) a52) c2

/-- **a run of the closed decider to its end can be taken inside the program.** -/
theorem decH_inside (mK mV m m2 mP mF mF2 : Nat) (FK FV F F2 FP FF FO : List Ins) (hK : closedB FK.length FK = true)
    (hV : closedB FV.length FV = true) (h1 : closedB F.length F = true) (h2 : closedB F2.length F2 = true)
    (hP : closedB FP.length FP = true) (hFF : closedB FF.length FF = true) (hO : closedB FO.length FO = true)
    (N : Nat) (x y : Nat -> List Bool) (hr : Runs (decProgH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO) N 0 x (zH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO + 5) y) :
    Exists fun N' => N' <= N /\ Runs (decProgH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO) N' 0 x (decProgH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO).length y /\
      Inside (decProgH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO) N' (Found.Pnp20.Cfg.mk 0 x) := by
  have hr' : Runs (decProgH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO) N 0 x (decProgH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO).length y := by rw [decH_len]; exact hr
  exact Found.Pnp2367.runs_inside _ (decH_closed mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO hK hV h1 h2 hP hFF hO) N x y hr'

end Found.Pnp3589

#print axioms Found.Pnp3589.shiftL_map
#print axioms Found.Pnp3589.e_len11
#print axioms Found.Pnp3589.decH_len
#print axioms Found.Pnp3589.cl_loop
#print axioms Found.Pnp3589.le_len
#print axioms Found.Pnp3589.decH_closed
#print axioms Found.Pnp3589.decH_inside

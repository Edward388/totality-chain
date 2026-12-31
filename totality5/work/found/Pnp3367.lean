/-
  T330 piece 3367. found/Pnp3367 -- chain 3, step 18t-11h-20i: window 4's decider from registers that are values of TL
  terms of the formula's bit code.
  With the width term WT of Pnp3365 (W = WT + 1, k1 = 0), the register terms of Pnp3359 (X50T, X53T, X55T, X9T, X13T,
  X57T) and of Pnp3365 (X51T on the level list LvT, X11T for both counters) have exactly the values that dec_front
  (Pnp3363) asks for, so the decider started from registers equal to these values ends with satDecQ n k M f (dec_fromT).
  What is left for the front program: put the term values into the registers (one program, cf_of_VB) and bound sizes.
    * LvT, den_LvT, dec_fromT.
  CIC dependence: none.
-/
import found.Pnp3363
import found.Pnp3365
namespace Found.Pnp3367
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp815 (AF)
open Found.Pnp821 (encA)
open Found.Pnp2989 (revT)
open LibAccModelTr (ModLe)
open Found.Pnp3295 (satSQ satMsQ satFlQ)
open Found.Pnp3350 (satMsQT den_satMsQT)
open Found.Pnp3356 (levsOfT den_levsOfT)
open Found.Pnp3357 (den_revNT)
open Found.Pnp3359 (BT den_BT X50T den_X50T X53T den_X53T X55T den_X55T X9T den_X9T X13T den_X13T X57T den_X57T)
open Found.Pnp3365 (WT den_WT X51T den_X51T X11T den_X11T)
open Found.Pnp20 (revApp)
open Found.Pnp2879 (RunsI)
open Found.Pnp2869 (rep)
open Found.Pnp2893 (pw2)
open Found.Pnp2897 (mks)
open Found.Pnp2899 (tblM)
open Found.Pnp2912 (zB)
open Found.Pnp2913 (isNe)
open Found.Pnp2915 (fP)
open Found.Pnp2917 (notL)
open Found.Pnp2928 (encL revN)
open Found.Pnp2930 (Fp)
open Found.Pnp2932 (cFp)
open Found.Pnp2934 (wd levsOf)
open Found.Pnp2935 (tOf)

variable {G : List Ty}
variable (psL : Tm (.nat :: G) (.list .nat)) (M : Nat) (k : Tm (.nat :: G) .nat) (bits : Tm (.nat :: G) (.list .bool))

/-- the level list. -/
def LvT (W : Tm (.nat :: G) .nat) : Tm (.nat :: G) (.list Found.Pnp3356.lvTy) :=
  levsOfT W .zero (revT (satMsQT psL M k (BT M k bits) bits))

theorem den_LvT (W : Tm (.nat :: G) .nat) (r : Env G) (n : Nat) (f : AF) (hM : ModLe M f)
    (hb : den bits (Env.cons (t := .nat) n r) = encA f [])
    (hp : den psL (Env.cons (t := .nat) n r) = LibAccFactor.psUp LibAccFactorD.facF M) :
    den (LvT psL M k bits W) (Env.cons (t := .nat) n r) = levsOf (den W (Env.cons (t := .nat) n r)) 0 (revN (satMsQ n (den k (Env.cons (t := .nat) n r)) M (LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f) f) []) := by
  have hB := den_BT M k bits r n f hb
  have hMs := den_satMsQT psL M k (BT M k bits) bits r n f hM hb hp
  rw [hB] at hMs
  have hR : den (revT (satMsQT psL M k (BT M k bits) bits)) (Env.cons (t := .nat) n r) = revN (satMsQ n (den k (Env.cons (t := .nat) n r)) M (LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f) f) [] :=
    (den_revNT _ _).trans (congrArg (fun l => revN l []) hMs)
  exact (den_levsOfT _ _ _ _).trans (congrArg (levsOf (den W (Env.cons (t := .nat) n r)) 0) hR)

/-- **window 4's decider from registers holding the values of the front terms.** -/
theorem dec_fromT (r : Env G) (n : Nat) (f : AF) (hM : ModLe M f)
    (hb : den bits (Env.cons (t := .nat) n r) = encA f [])
    (hp : den psL (Env.cons (t := .nat) n r) = LibAccFactor.psUp LibAccFactorD.facF M) (x : Nat -> List Bool)
    (x50 : x 50 = den (X50T psL M k bits (.succ (WT psL M k bits))) (Env.cons (t := .nat) n r))
    (x51 : x 51 = den (X51T (LvT psL M k bits (.succ (WT psL M k bits)))) (Env.cons (t := .nat) n r))
    (x53 : x 53 = den (X53T psL M k bits) (Env.cons (t := .nat) n r))
    (x55 : x 55 = den (X55T psL M k bits (.succ (WT psL M k bits))) (Env.cons (t := .nat) n r))
    (x57 : x 57 = den (X57T (G := G) .zero) (Env.cons (t := .nat) n r))
    (x21 : x 21 = []) (x22 : x 22 = []) (x23 : x 23 = []) (x24 : x 24 = []) (x25 : x 25 = []) (x26 : x 26 = []) (x27 : x 27 = []) (x29 : x 29 = []) (x30 : x 30 = []) (x31 : x 31 = []) (x32 : x 32 = []) (x33 : x 33 = []) (x34 : x 34 = []) (x35 : x 35 = []) (x36 : x 36 = []) (x37 : x 37 = []) (x38 : x 38 = []) (x39 : x 39 = []) (x40 : x 40 = []) (x41 : x 41 = []) (x42 : x 42 = []) (x43 : x 43 = []) (x44 : x 44 = []) (x45 : x 45 = []) (x46 : x 46 = []) (x52 : x 52 = []) (x56 : x 56 = []) (x58 : x 58 = []) (x59 : x 59 = []) (x60 : x 60 = [])
    (h9 : x 9 = den (X9T psL M k bits) (Env.cons (t := .nat) n r))
    (h11 : x 11 = den (X11T (.var .z)) (Env.cons (t := .nat) n r)) (h12 : x 12 = den (X11T (.var .z)) (Env.cons (t := .nat) n r))
    (h13 : x 13 = den (X13T (WT psL M k bits)) (Env.cons (t := .nat) n r))
    (h0 : x 0 = []) (hx1 : x 1 = []) (hx2 : x 2 = []) (h3 : x 3 = []) (h4 : x 4 = []) (h5 : x 5 = [])
    (h6 : x 6 = []) (h7 : x 7 = []) (h8 : x 8 = []) (h10 : x 10 = []) (h14 : x 14 = []) (h15 : x 15 = [])
    (h16 : x 16 = []) :
    Exists fun n0 : Nat => Exists fun y : Nat -> List Bool =>
      n0 <= zB (Found.Pnp3361.Qp (Found.Pnp3361.sumL (satMsQ n (den k (Env.cons (t := .nat) n r)) M (LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f) f)) (satSQ n (den k (Env.cons (t := .nat) n r)) M (LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f) f) (Found.Pnp3293.satLQ n (den k (Env.cons (t := .nat) n r)) M (LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f) f).length (pw2 n)) n (Found.Pnp3293.satLQ n (den k (Env.cons (t := .nat) n r)) M (LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f) f).length +
        (pw2 n * (4 * ((Found.Pnp3361.Qp (Found.Pnp3361.sumL (satMsQ n (den k (Env.cons (t := .nat) n r)) M (LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f) f)) (satSQ n (den k (Env.cons (t := .nat) n r)) M (LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f) f) (Found.Pnp3293.satLQ n (den k (Env.cons (t := .nat) n r)) M (LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f) f).length (pw2 n)) + 1) + cFp (Found.Pnp3361.Qp (Found.Pnp3361.sumL (satMsQ n (den k (Env.cons (t := .nat) n r)) M (LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f) f)) (satSQ n (den k (Env.cons (t := .nat) n r)) M (LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f) f) (Found.Pnp3293.satLQ n (den k (Env.cons (t := .nat) n r)) M (LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f) f).length (pw2 n)) 0 (levsOf ((Found.Pnp3361.Qp (Found.Pnp3361.sumL (satMsQ n (den k (Env.cons (t := .nat) n r)) M (LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f) f)) (satSQ n (den k (Env.cons (t := .nat) n r)) M (LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f) f) (Found.Pnp3293.satLQ n (den k (Env.cons (t := .nat) n r)) M (LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f) f).length (pw2 n)) + 1 + 0) 0 (revN (satMsQ n (den k (Env.cons (t := .nat) n r)) M (LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f) f) [])) + 8) + 2) /\
      RunsI (fP Fp) n0 0 x (374 + (12 + (Fp.length + 3))) y /\
      isNe (y 15) = Found.Pnp3293.satDecQ n (den k (Env.cons (t := .nat) n r)) M f := by
  have hW := den_WT psL M k bits r n f hM hb hp
  have a50 : x 50 = revApp (encL ((Found.Pnp3361.Qp (Found.Pnp3361.sumL (satMsQ n (den k (Env.cons (t := .nat) n r)) M (LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f) f)) (satSQ n (den k (Env.cons (t := .nat) n r)) M (LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f) f) (Found.Pnp3293.satLQ n (den k (Env.cons (t := .nat) n r)) M (LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f) f).length (pw2 n)) + 1 + 0) (levsOf ((Found.Pnp3361.Qp (Found.Pnp3361.sumL (satMsQ n (den k (Env.cons (t := .nat) n r)) M (LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f) f)) (satSQ n (den k (Env.cons (t := .nat) n r)) M (LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f) f) (Found.Pnp3293.satLQ n (den k (Env.cons (t := .nat) n r)) M (LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f) f).length (pw2 n)) + 1 + 0) 0 (revN (satMsQ n (den k (Env.cons (t := .nat) n r)) M (LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f) f) [])) []) [] := by
    rw [x50, den_X50T psL M k bits (.succ (WT psL M k bits)) r n f hM hb hp]
    exact congrArg (fun W : Nat => revApp (encL W (levsOf W 0 (revN (satMsQ n (den k (Env.cons (t := .nat) n r)) M (LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f) f) [])) []) []) (congrArg Nat.succ hW)
  have a51 : x 51 = revApp (rep (levsOf ((Found.Pnp3361.Qp (Found.Pnp3361.sumL (satMsQ n (den k (Env.cons (t := .nat) n r)) M (LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f) f)) (satSQ n (den k (Env.cons (t := .nat) n r)) M (LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f) f) (Found.Pnp3293.satLQ n (den k (Env.cons (t := .nat) n r)) M (LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f) f).length (pw2 n)) + 1 + 0) 0 (revN (satMsQ n (den k (Env.cons (t := .nat) n r)) M (LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f) f) [])).length false) [] := by
    rw [x51, den_X51T, den_LvT psL M k bits (.succ (WT psL M k bits)) r n f hM hb hp]
    exact congrArg (fun W : Nat => revApp (rep (levsOf W 0 (revN (satMsQ n (den k (Env.cons (t := .nat) n r)) M (LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f) f) [])).length false) []) (congrArg Nat.succ hW)
  have a55 : x 55 = revApp (notL (wd ((Found.Pnp3361.Qp (Found.Pnp3361.sumL (satMsQ n (den k (Env.cons (t := .nat) n r)) M (LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f) f)) (satSQ n (den k (Env.cons (t := .nat) n r)) M (LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f) f) (Found.Pnp3293.satLQ n (den k (Env.cons (t := .nat) n r)) M (LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f) f).length (pw2 n)) + 1 + 0) (tOf (satSQ n (den k (Env.cons (t := .nat) n r)) M (LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f) f) (satMsQ n (den k (Env.cons (t := .nat) n r)) M (LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f) f)))) [] := by
    rw [x55, den_X55T psL M k bits (.succ (WT psL M k bits)) r n f hM hb hp]
    exact congrArg (fun W : Nat => revApp (notL (wd W (tOf (satSQ n (den k (Env.cons (t := .nat) n r)) M (LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f) f) (satMsQ n (den k (Env.cons (t := .nat) n r)) M (LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f) f)))) []) (congrArg Nat.succ hW)
  have a13 : x 13 = rep ((Found.Pnp3361.Qp (Found.Pnp3361.sumL (satMsQ n (den k (Env.cons (t := .nat) n r)) M (LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f) f)) (satSQ n (den k (Env.cons (t := .nat) n r)) M (LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f) f) (Found.Pnp3293.satLQ n (den k (Env.cons (t := .nat) n r)) M (LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f) f).length (pw2 n)) + 1) true := by
    rw [h13, den_X13T]
    exact congrArg (fun W : Nat => rep (Nat.succ W) true) hW
  exact Found.Pnp3363.dec_front n (den k (Env.cons (t := .nat) n r)) M f x a50 a51 (x53.trans (den_X53T psL M k bits r n f hM hb hp)) a55
    (x57.trans (den_X57T _ _))
    x21 x22 x23 x24 x25 x26 x27 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x52 x56 x58 x59 x60
    (h9.trans (den_X9T psL M k bits r n f hM hb hp)) (h11.trans (den_X11T _ _)) (h12.trans (den_X11T _ _)) a13
    h0 hx1 hx2 h3 h4 h5 h6 h7 h8 h10 h14 h15 h16

end Found.Pnp3367

#print axioms Found.Pnp3367.den_LvT
#print axioms Found.Pnp3367.dec_fromT

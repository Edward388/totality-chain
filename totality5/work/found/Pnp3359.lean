/-
  T330 piece 3359. found/Pnp3359 -- chain 3, step 18t-11h-20e: the registers of window 4's decider from the bit code.
  dec_satDecQ (Pnp3295) runs window 4's satisfiability decider from registers that hold, for the formula f with bit code
  bits and the constant B = satB n' k M f: x50 the reversed code of the levels of the reversed moduli, x53 the output
  sign, x55 the reversed negated threshold word, x9 the table of the SYM moduli, x13 and x57 runs of ones and zeros.
  With B given by the term satBT (Pnp3353), each of these is a TL term of the bit code (den_X50T, den_X53T, den_X55T,
  den_X9T, den_X13T, den_X57T), so one term computes the whole register file from the input.
    * BT, den_BT, X50T, den_X50T, X53T, den_X53T, X55T, den_X55T, X9T, den_X9T, X13T, den_X13T, X57T, den_X57T.
  CIC dependence: none.
-/
import found.Pnp3351
import found.Pnp3353
import found.Pnp3357
namespace Found.Pnp3359
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp815 (AF)
open Found.Pnp821 (encA)
open Found.Pnp2989 (revT den_rev revS)
open LibAccModelTr (ModLe)
open Found.Pnp3350 (satSQT den_satSQT satMsQT den_satMsQT)
open Found.Pnp3351 (satLQT den_satLQT satFlQT den_satFlQT)
open Found.Pnp3353 (satBT den_satBT)
open Found.Pnp3355 (wdT den_wdT notLT den_notLT tOfT den_tOfT revApp_rev)
open Found.Pnp3356 (encLT den_encLT levsOfT den_levsOfT repT den_repT)
open Found.Pnp3357 (mksT den_mksT tbl1T den_tbl1T den_revNT)

variable {G : List Ty}
variable (psL : Tm (.nat :: G) (.list .nat)) (M : Nat) (k : Tm (.nat :: G) .nat) (bits : Tm (.nat :: G) (.list .bool))

/-- the constant satB of the decider. -/
def BT : Tm (.nat :: G) .nat := satBT (.var .z) k M bits

theorem den_BT (r : Env G) (n : Nat) (f : AF) (hb : den bits (Env.cons (t := .nat) n r) = encA f []) :
    den (BT M k bits) (Env.cons (t := .nat) n r) = LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f :=
  den_satBT _ _ M bits _ f hb

/-- register 50. -/
def X50T (W : Tm (.nat :: G) .nat) : Tm (.nat :: G) (.list .bool) :=
  revT (encLT W (levsOfT W .zero (revT (satMsQT psL M k (BT M k bits) bits))) .nil)

theorem den_X50T (W : Tm (.nat :: G) .nat) (r : Env G) (n : Nat) (f : AF) (hM : ModLe M f)
    (hb : den bits (Env.cons (t := .nat) n r) = encA f [])
    (hp : den psL (Env.cons (t := .nat) n r) = LibAccFactor.psUp LibAccFactorD.facF M) :
    den (X50T psL M k bits W) (Env.cons (t := .nat) n r) =
      Found.Pnp20.revApp (Found.Pnp2928.encL (den W (Env.cons (t := .nat) n r)) (Found.Pnp2934.levsOf (den W (Env.cons (t := .nat) n r)) 0
        (Found.Pnp2928.revN (Found.Pnp3295.satMsQ n (den k (Env.cons (t := .nat) n r)) M
          (LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f) f) [])) []) [] := by
  have hB := den_BT M k bits r n f hb
  have hMs := den_satMsQT psL M k (BT M k bits) bits r n f hM hb hp
  rw [hB] at hMs
  have hR : den (revT (satMsQT psL M k (BT M k bits) bits)) (Env.cons (t := .nat) n r) =
      Found.Pnp2928.revN (Found.Pnp3295.satMsQ n (den k (Env.cons (t := .nat) n r)) M (LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f) f) [] :=
    (den_revNT _ _).trans (congrArg (fun l => Found.Pnp2928.revN l []) hMs)
  have hE : den (encLT W (levsOfT W .zero (revT (satMsQT psL M k (BT M k bits) bits))) .nil) (Env.cons (t := .nat) n r) =
      Found.Pnp2928.encL (den W (Env.cons (t := .nat) n r)) (Found.Pnp2934.levsOf (den W (Env.cons (t := .nat) n r)) 0
        (Found.Pnp2928.revN (Found.Pnp3295.satMsQ n (den k (Env.cons (t := .nat) n r)) M (LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f) f) [])) [] :=
    (den_encLT _ _ _ _).trans (congrArg (fun L => Found.Pnp2928.encL (den W (Env.cons (t := .nat) n r)) L []) ((den_levsOfT _ _ _ _).trans
      (congrArg (Found.Pnp2934.levsOf (den W (Env.cons (t := .nat) n r)) 0) hR)))
  exact (den_rev _ _).trans ((congrArg revS hE).trans (revApp_rev _).symm)

/-- register 53. -/
def X53T : Tm (.nat :: G) (.list .bool) := .cons (satFlQT psL M k bits) .nil

theorem den_X53T (r : Env G) (n : Nat) (f : AF) (hM : ModLe M f)
    (hb : den bits (Env.cons (t := .nat) n r) = encA f [])
    (hp : den psL (Env.cons (t := .nat) n r) = LibAccFactor.psUp LibAccFactorD.facF M) :
    den (X53T psL M k bits) (Env.cons (t := .nat) n r) =
      [Found.Pnp3295.satFlQ n (den k (Env.cons (t := .nat) n r)) M (LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f) f] :=
  congrArg (fun b => [b]) ((den_satFlQT psL M k (BT M k bits) bits r n f hM hb hp).trans
    (congrArg (fun B => Found.Pnp3295.satFlQ n (den k (Env.cons (t := .nat) n r)) M B f) (den_BT M k bits r n f hb)))

/-- register 55. -/
def X55T (W : Tm (.nat :: G) .nat) : Tm (.nat :: G) (.list .bool) :=
  revT (notLT (wdT W (tOfT (satSQT psL M k (BT M k bits) bits) (satMsQT psL M k (BT M k bits) bits))))

theorem den_X55T (W : Tm (.nat :: G) .nat) (r : Env G) (n : Nat) (f : AF) (hM : ModLe M f)
    (hb : den bits (Env.cons (t := .nat) n r) = encA f [])
    (hp : den psL (Env.cons (t := .nat) n r) = LibAccFactor.psUp LibAccFactorD.facF M) :
    den (X55T psL M k bits W) (Env.cons (t := .nat) n r) =
      Found.Pnp20.revApp (Found.Pnp2917.notL (Found.Pnp2934.wd (den W (Env.cons (t := .nat) n r)) (Found.Pnp2935.tOf
        (Found.Pnp3295.satSQ n (den k (Env.cons (t := .nat) n r)) M (LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f) f)
        (Found.Pnp3295.satMsQ n (den k (Env.cons (t := .nat) n r)) M (LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f) f)))) [] := by
  have hB := den_BT M k bits r n f hb
  have hS := den_satSQT psL M k (BT M k bits) bits r n f hM hb hp
  have hMs := den_satMsQT psL M k (BT M k bits) bits r n f hM hb hp
  rw [hB] at hS hMs
  have hT := (den_tOfT (satSQT psL M k (BT M k bits) bits) (satMsQT psL M k (BT M k bits) bits) (Env.cons (t := .nat) n r)).trans
    (congr (congrArg Found.Pnp2935.tOf hS) hMs)
  have hN : den (notLT (wdT W (tOfT (satSQT psL M k (BT M k bits) bits) (satMsQT psL M k (BT M k bits) bits)))) (Env.cons (t := .nat) n r) =
      Found.Pnp2917.notL (Found.Pnp2934.wd (den W (Env.cons (t := .nat) n r)) (Found.Pnp2935.tOf
        (Found.Pnp3295.satSQ n (den k (Env.cons (t := .nat) n r)) M (LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f) f)
        (Found.Pnp3295.satMsQ n (den k (Env.cons (t := .nat) n r)) M (LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f) f))) :=
    (den_notLT _ _).trans (congrArg Found.Pnp2917.notL ((den_wdT _ _ _).trans (congrArg (Found.Pnp2934.wd (den W (Env.cons (t := .nat) n r))) hT)))
  exact (den_rev _ _).trans ((congrArg revS hN).trans (revApp_rev _).symm)

/-- register 9. -/
def X9T : Tm (.nat :: G) (.list .bool) := tbl1T (mksT (.var .z) (satLQT psL M k (BT M k bits) bits))

theorem den_X9T (r : Env G) (n : Nat) (f : AF) (hM : ModLe M f)
    (hb : den bits (Env.cons (t := .nat) n r) = encA f [])
    (hp : den psL (Env.cons (t := .nat) n r) = LibAccFactor.psUp LibAccFactorD.facF M) :
    den (X9T psL M k bits) (Env.cons (t := .nat) n r) =
      Found.Pnp2899.tblM [Found.Pnp2897.mks 0 n (Found.Pnp3293.satLQ n (den k (Env.cons (t := .nat) n r)) M
        (LibAccSatD.satB n (den k (Env.cons (t := .nat) n r)) M f) f)] [] := by
  have hB := den_BT M k bits r n f hb
  have hL := den_satLQT psL M k (BT M k bits) bits r n f hM hb hp
  rw [hB] at hL
  exact (den_tbl1T _ _).trans (congrArg (fun L => Found.Pnp2899.tblM [L] []) ((den_mksT _ _ _).trans
    (congrArg (Found.Pnp2897.mks 0 n) hL)))

/-- registers 13 and 57. -/
def X13T (w : Tm (.nat :: G) .nat) : Tm (.nat :: G) (.list .bool) := repT (.succ w) true

theorem den_X13T (w : Tm (.nat :: G) .nat) (r : Env (.nat :: G)) : den (X13T w) r = Found.Pnp2869.rep (Nat.succ (den w r)) true := den_repT _ _ _

def X57T (k1 : Tm (.nat :: G) .nat) : Tm (.nat :: G) (.list .bool) := repT (.succ k1) false

theorem den_X57T (k1 : Tm (.nat :: G) .nat) (r : Env (.nat :: G)) : den (X57T k1) r = Found.Pnp2869.rep (Nat.succ (den k1 r)) false := den_repT _ _ _

end Found.Pnp3359

#print axioms Found.Pnp3359.den_BT
#print axioms Found.Pnp3359.den_X50T
#print axioms Found.Pnp3359.den_X53T
#print axioms Found.Pnp3359.den_X55T
#print axioms Found.Pnp3359.den_X9T
#print axioms Found.Pnp3359.den_X13T
#print axioms Found.Pnp3359.den_X57T

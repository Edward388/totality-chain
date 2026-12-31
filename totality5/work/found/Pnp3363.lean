/-
  T330 piece 3363. found/Pnp3363 -- chain 3, step 18t-11h-20g: window 4's decider started from computed registers.
  dec_satDecQ (Pnp3295) has free width parameters w, k1, Bm, a level-count register K and two counters c, c2. With the
  choice of Pnp3361 (Bm the sum of the moduli, k1 = 0, w = Qp of the moduli, the threshold and the table size, all
  width conditions by params_ok), K = rep (number of levels) false and c = c2 = rep n' false, every hypothesis of
  dec_satDecQ except the register values is discharged (dec_front). So the decider gives satDecQ from registers that are
  exactly the values of the TL terms of Pnp3359 and runs of zeros.
    * dec_front.
  CIC dependence: none.
-/
import found.Pnp3295
import found.Pnp3361
import found.Pnp2903
namespace Found.Pnp3363
set_option autoImplicit false
open Found.Pnp3295 (satSQ satMsQ satFlQ)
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

/-- **window 4's decider from the computed registers, with every width hypothesis discharged.** -/
theorem dec_front (n' k M : Nat) (f : Found.Pnp815.AF) (x : Nat -> List Bool)
    (x50 : x 50 = revApp (encL ((Found.Pnp3361.Qp (Found.Pnp3361.sumL (satMsQ n' k M (LibAccSatD.satB n' k M f) f)) (satSQ n' k M (LibAccSatD.satB n' k M f) f) (Found.Pnp3293.satLQ n' k M (LibAccSatD.satB n' k M f) f).length (pw2 n')) + 1 + 0) (levsOf ((Found.Pnp3361.Qp (Found.Pnp3361.sumL (satMsQ n' k M (LibAccSatD.satB n' k M f) f)) (satSQ n' k M (LibAccSatD.satB n' k M f) f) (Found.Pnp3293.satLQ n' k M (LibAccSatD.satB n' k M f) f).length (pw2 n')) + 1 + 0) 0 (revN (satMsQ n' k M (LibAccSatD.satB n' k M f) f) [])) []) [])
    (x51 : x 51 = revApp (rep (levsOf ((Found.Pnp3361.Qp (Found.Pnp3361.sumL (satMsQ n' k M (LibAccSatD.satB n' k M f) f)) (satSQ n' k M (LibAccSatD.satB n' k M f) f) (Found.Pnp3293.satLQ n' k M (LibAccSatD.satB n' k M f) f).length (pw2 n')) + 1 + 0) 0 (revN (satMsQ n' k M (LibAccSatD.satB n' k M f) f) [])).length false) [])
    (x53 : x 53 = [satFlQ n' k M (LibAccSatD.satB n' k M f) f])
    (x55 : x 55 = revApp (notL (wd ((Found.Pnp3361.Qp (Found.Pnp3361.sumL (satMsQ n' k M (LibAccSatD.satB n' k M f) f)) (satSQ n' k M (LibAccSatD.satB n' k M f) f) (Found.Pnp3293.satLQ n' k M (LibAccSatD.satB n' k M f) f).length (pw2 n')) + 1 + 0) (tOf (satSQ n' k M (LibAccSatD.satB n' k M f) f) (satMsQ n' k M (LibAccSatD.satB n' k M f) f)))) [])
    (x57 : x 57 = rep (0 + 1) false)
    (x21 : x 21 = []) (x22 : x 22 = []) (x23 : x 23 = []) (x24 : x 24 = []) (x25 : x 25 = []) (x26 : x 26 = []) (x27 : x 27 = []) (x29 : x 29 = []) (x30 : x 30 = []) (x31 : x 31 = []) (x32 : x 32 = []) (x33 : x 33 = []) (x34 : x 34 = []) (x35 : x 35 = []) (x36 : x 36 = []) (x37 : x 37 = []) (x38 : x 38 = []) (x39 : x 39 = []) (x40 : x 40 = []) (x41 : x 41 = []) (x42 : x 42 = []) (x43 : x 43 = []) (x44 : x 44 = []) (x45 : x 45 = []) (x46 : x 46 = []) (x52 : x 52 = []) (x56 : x 56 = []) (x58 : x 58 = []) (x59 : x 59 = []) (x60 : x 60 = [])
    (h9 : x 9 = tblM [mks 0 n' (Found.Pnp3293.satLQ n' k M (LibAccSatD.satB n' k M f) f)] [])
    (h11 : x 11 = rep n' false) (h12 : x 12 = rep n' false) (h13 : x 13 = rep ((Found.Pnp3361.Qp (Found.Pnp3361.sumL (satMsQ n' k M (LibAccSatD.satB n' k M f) f)) (satSQ n' k M (LibAccSatD.satB n' k M f) f) (Found.Pnp3293.satLQ n' k M (LibAccSatD.satB n' k M f) f).length (pw2 n')) + 1) true)
    (h0 : x 0 = []) (hx1 : x 1 = []) (hx2 : x 2 = []) (h3 : x 3 = []) (h4 : x 4 = []) (h5 : x 5 = [])
    (h6 : x 6 = []) (h7 : x 7 = []) (h8 : x 8 = []) (h10 : x 10 = []) (h14 : x 14 = []) (h15 : x 15 = [])
    (h16 : x 16 = []) :
    Exists fun n : Nat => Exists fun y : Nat -> List Bool =>
      n <= zB (Found.Pnp3361.Qp (Found.Pnp3361.sumL (satMsQ n' k M (LibAccSatD.satB n' k M f) f)) (satSQ n' k M (LibAccSatD.satB n' k M f) f) (Found.Pnp3293.satLQ n' k M (LibAccSatD.satB n' k M f) f).length (pw2 n')) n' (Found.Pnp3293.satLQ n' k M (LibAccSatD.satB n' k M f) f).length +
        (pw2 n' * (4 * ((Found.Pnp3361.Qp (Found.Pnp3361.sumL (satMsQ n' k M (LibAccSatD.satB n' k M f) f)) (satSQ n' k M (LibAccSatD.satB n' k M f) f) (Found.Pnp3293.satLQ n' k M (LibAccSatD.satB n' k M f) f).length (pw2 n')) + 1) + cFp (Found.Pnp3361.Qp (Found.Pnp3361.sumL (satMsQ n' k M (LibAccSatD.satB n' k M f) f)) (satSQ n' k M (LibAccSatD.satB n' k M f) f) (Found.Pnp3293.satLQ n' k M (LibAccSatD.satB n' k M f) f).length (pw2 n')) 0 (levsOf ((Found.Pnp3361.Qp (Found.Pnp3361.sumL (satMsQ n' k M (LibAccSatD.satB n' k M f) f)) (satSQ n' k M (LibAccSatD.satB n' k M f) f) (Found.Pnp3293.satLQ n' k M (LibAccSatD.satB n' k M f) f).length (pw2 n')) + 1 + 0) 0 (revN (satMsQ n' k M (LibAccSatD.satB n' k M f) f) [])) + 8) + 2) /\
      RunsI (fP Fp) n 0 x (374 + (12 + (Fp.length + 3))) y /\
      isNe (y 15) = Found.Pnp3293.satDecQ n' k M f :=
  have hp := Found.Pnp3361.params_ok (satMsQ n' k M (LibAccSatD.satB n' k M f) f) (satSQ n' k M (LibAccSatD.satB n' k M f) f) (Found.Pnp3293.satLQ n' k M (LibAccSatD.satB n' k M f) f).length n'
  Found.Pnp3295.dec_satDecQ (Found.Pnp3361.Qp (Found.Pnp3361.sumL (satMsQ n' k M (LibAccSatD.satB n' k M f) f)) (satSQ n' k M (LibAccSatD.satB n' k M f) f) (Found.Pnp3293.satLQ n' k M (LibAccSatD.satB n' k M f) f).length (pw2 n')) 0 n' k M (Found.Pnp3361.sumL (satMsQ n' k M (LibAccSatD.satB n' k M f) f)) f
    (rep (levsOf ((Found.Pnp3361.Qp (Found.Pnp3361.sumL (satMsQ n' k M (LibAccSatD.satB n' k M f) f)) (satSQ n' k M (LibAccSatD.satB n' k M f) f) (Found.Pnp3293.satLQ n' k M (LibAccSatD.satB n' k M f) f).length (pw2 n')) + 1 + 0) 0 (revN (satMsQ n' k M (LibAccSatD.satB n' k M f) f) [])).length false)
    hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 (Found.Pnp2903.len_rep _)
    (rep n' false) (rep n' false) x x50 x51 x53 x55 x57
    x21 x22 x23 x24 x25 x26 x27 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x52 x56 x58 x59 x60
    (Found.Pnp2903.len_rep n') (Found.Pnp2903.len_rep n') hp.2.2.2.2 h9 h11 h12 h13 h0 hx1 hx2 h3 h4 h5 h6 h7 h8 h10 h14 h15 h16

end Found.Pnp3363

#print axioms Found.Pnp3363.dec_front

/-
  T330 piece 2933. found/Pnp2933 -- cell 3, step C2e-8: the decided function is the SYM function of satF.
  The SYM function of the table (FF in AccSymClosedMD) is c |-> xb (majZ S (nest Ms c)) fl. ff_eq: when 2 t is
  S + 2 offs Ms + 1 or + 2, this is c |-> xb [t <= zS Ms c] fl (maj_z of Pnp2923 and thr_maj of Pnp2932). ff_loop
  reads it off the level loop, whose levels Ls carry Ms innermost first (lp_val, Pnp2928). dec_maj: the register
  program fP Fp of Pnp2932 decides anyF of xb (majZ S (nest Ms c)) fl over the zeta table, i.e. the table step of
  Williams' algorithm with the SYM function of acc_sym_closed.
    * anyF_congr, ff_eq, ff_loop, dec_maj.
  CIC dependence: none.
-/
import found.Pnp2932
namespace Found.Pnp2933
set_option autoImplicit false
open Found.Pnp20 (revApp)
open Found.Pnp2879 (RunsI)
open Found.Pnp2869 (rep)
open Found.Pnp2873 (val)
open Found.Pnp2893 (pw2)
open Found.Pnp2897 (mks)
open Found.Pnp2899 (tblM)
open Found.Pnp2912 (zB)
open Found.Pnp2913 (isNe)
open Found.Pnp2915 (fP)
open Found.Pnp2917 (notL)
open Found.Pnp2923 (zS offs AllPos maj_z)
open Found.Pnp2928 (Lev GoodAll encL fzL msOf revN lp_val)
open Found.Pnp2930 (Fp)
open Found.Pnp2932 (cFp dec_sat thr_maj)
open LibAccZetaTree (BT zeta insL)

theorem anyF_congr (F G : Nat -> Bool) (h : forall v, F v = G v) : forall (t : BT),
    LibAccSatTable.anyF F t = LibAccSatTable.anyF G t
  | .leaf v => h v
  | .node a b => by
    show (LibAccSatTable.anyF F a || LibAccSatTable.anyF F b) = (LibAccSatTable.anyF G a || LibAccSatTable.anyF G b)
    rw [anyF_congr F G h a, anyF_congr F G h b]

/-- **The SYM function as a threshold on the shifted value.** -/
theorem ff_eq (S t c : Nat) (Ms : List Nat) (fl : Bool) (h : AllPos Ms) (h1 : S + 2 * offs Ms < 2 * t)
    (h2 : 2 * t <= S + 2 * offs Ms + 2) :
    LibAccLayerC.xb (LibAccTopMaj.majZ S (LibAccDepthSeed.nest Ms (Int.ofNat c))) fl =
      LibAccLayerC.xb (Nat.ble t (zS Ms c)) fl := by
  rw [maj_z S c Ms h, thr_maj t (zS Ms c) _ h1 h2]

/-- **The SYM function read off the level loop.** -/
theorem ff_loop (Ls : List Lev) (S t c : Nat) (fl : Bool) (h : AllPos (revN (msOf Ls) []))
    (h1 : S + 2 * offs (revN (msOf Ls) []) < 2 * t) (h2 : 2 * t <= S + 2 * offs (revN (msOf Ls) []) + 2) :
    LibAccLayerC.xb (LibAccTopMaj.majZ S (LibAccDepthSeed.nest (revN (msOf Ls) []) (Int.ofNat c))) fl =
      LibAccLayerC.xb (Nat.ble t (fzL 0 Ls c)) fl := by
  rw [lp_val, ff_eq S t c _ fl h h1 h2]

/-- **The table step with the SYM function of acc_sym_closed as one register program.** -/
theorem dec_maj (w k k1 S : Nat) (L : List (List Nat)) (Ls : List Lev) (K T : List Bool) (fl : Bool)
    (hg : GoodAll (w + 1 + k1) 0 Ls) (hK : K.length = Ls.length) (hT : T.length = w + 1 + k1 + 1)
    (hTlt : val T < 2 ^ (w + 1 + k1)) (hP : AllPos (revN (msOf Ls) []))
    (h1 : S + 2 * offs (revN (msOf Ls) []) < 2 * val T) (h2 : 2 * val T <= S + 2 * offs (revN (msOf Ls) []) + 2)
    (c c2 : List Bool) (x : Nat -> List Bool)
    (x50 : x 50 = revApp (encL (w + 1 + k1) Ls []) []) (x51 : x 51 = revApp K []) (x53 : x 53 = [fl])
    (x55 : x 55 = revApp (notL T) []) (x57 : x 57 = rep (k1 + 1) false)
    (x21 : x 21 = []) (x22 : x 22 = []) (x23 : x 23 = []) (x24 : x 24 = []) (x25 : x 25 = []) (x26 : x 26 = []) (x27 : x 27 = []) (x29 : x 29 = []) (x30 : x 30 = []) (x31 : x 31 = []) (x32 : x 32 = []) (x33 : x 33 = []) (x34 : x 34 = []) (x35 : x 35 = []) (x36 : x 36 = []) (x37 : x 37 = []) (x38 : x 38 = []) (x39 : x 39 = []) (x40 : x 40 = []) (x41 : x 41 = []) (x42 : x 42 = []) (x43 : x 43 = []) (x44 : x 44 = []) (x45 : x 45 = []) (x46 : x 46 = []) (x52 : x 52 = []) (x56 : x 56 = []) (x58 : x 58 = []) (x59 : x 59 = []) (x60 : x 60 = [])
    (hc : c.length = k) (hc2 : c2.length = k) (hB : L.length * pw2 k < 2 ^ (w + 1))
    (h9 : x 9 = tblM [mks 0 k L] []) (h11 : x 11 = c) (h12 : x 12 = c2) (h13 : x 13 = rep (w + 1) true)
    (h0 : x 0 = []) (hx1 : x 1 = []) (hx2 : x 2 = []) (h3 : x 3 = []) (h4 : x 4 = []) (h5 : x 5 = [])
    (h6 : x 6 = []) (h7 : x 7 = []) (h8 : x 8 = []) (h10 : x 10 = []) (h14 : x 14 = []) (h15 : x 15 = [])
    (h16 : x 16 = []) :
    Exists fun n : Nat => Exists fun y : Nat -> List Bool =>
      n <= zB w k L.length + (pw2 k * (4 * (w + 1) + cFp w k1 Ls + 8) + 2) /\
      RunsI (fP Fp) n 0 x (374 + (12 + (Fp.length + 3))) y /\
      isNe (y 15) = LibAccSatTable.anyF
        (fun v => LibAccLayerC.xb (LibAccTopMaj.majZ S (LibAccDepthSeed.nest (revN (msOf Ls) []) (Int.ofNat v))) fl)
        (zeta (insL L k)) := by
  have ⟨n, y, hn, q, hy⟩ := dec_sat w k k1 L Ls K T fl hg hK hT hTlt c c2 x x50 x51 x53 x55 x57
    x21 x22 x23 x24 x25 x26 x27 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x52 x56 x58 x59 x60 hc hc2 hB h9 h11 h12 h13 h0 hx1 hx2 h3 h4 h5 h6 h7 h8 h10 h14 h15 h16
  refine ⟨n, y, hn, q, hy.trans (anyF_congr _ _ (fun v => (ff_loop Ls S (val T) v fl hP h1 h2).symm) _)⟩

end Found.Pnp2933

#print axioms Found.Pnp2933.anyF_congr
#print axioms Found.Pnp2933.ff_eq
#print axioms Found.Pnp2933.ff_loop
#print axioms Found.Pnp2933.dec_maj

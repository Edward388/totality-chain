/-
  T330 piece 2935. found/Pnp2935 -- cell 3, step C3-2: the table step for moduli given outermost first.
  The SYM function FF of AccSymClosedMD nests its moduli outermost first: c |-> xb (majZ S (nest Ms c)) fl. dec_ff
  runs dec_maj (Pnp2933) on the level list levsOf W 0 (revN Ms []) of Pnp2934 and the threshold word of
  tOf S Ms = (S + 2 offs Ms) / 2 + 1, so its only conditions on the constants are: all moduli positive, Fits for the
  width W = w + 1 + k1, and tOf S Ms < 2^W.
    * app_nil', revN_app, revN_rev, ms_rev, tOf, t_h1, t_h2, dec_ff.
  CIC dependence: none.
-/
import found.Pnp2933
import found.Pnp2934
namespace Found.Pnp2935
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
open Found.Pnp2923 (offs AllPos)
open Found.Pnp2928 (Lev GoodAll encL msOf revN)
open Found.Pnp2930 (Fp)
open Found.Pnp2932 (cFp)
open Found.Pnp2933 (dec_maj)
open Found.Pnp2934 (wd len_wd val_wd half_le Fits levsOf good_levs ms_levs)
open LibAccZetaTree (zeta insL)

theorem app_nil' : forall (l : List Nat), l ++ [] = l
  | [] => rfl
  | a :: l => congrArg (a :: ·) (app_nil' l)

theorem revN_app : forall (l a b : List Nat), revN (revN l a) b = revN a (l ++ b)
  | [], _, _ => rfl
  | m :: l, a, b => revN_app l (m :: a) b

theorem revN_rev (l : List Nat) : revN (revN l []) [] = l := (revN_app l [] []).trans (app_nil' l)

theorem ms_rev (W : Nat) (Ms : List Nat) (h : Fits W 0 (revN Ms [])) :
    revN (msOf (levsOf W 0 (revN Ms []))) [] = Ms := by
  rw [ms_levs W 0 _ h, revN_rev]

/-- the threshold: half of S + 2 offs, plus one. -/
def tOf (S : Nat) (Ms : List Nat) : Nat := LibMod.dv 2 (S + 2 * offs Ms) + 1

theorem t_h1 (S : Nat) (Ms : List Nat) : S + 2 * offs Ms < 2 * tOf S Ms := by
  have ⟨_, b⟩ := half_le (S + 2 * offs Ms)
  show S + 2 * offs Ms < 2 * (LibMod.dv 2 (S + 2 * offs Ms) + 1)
  rw [Nat.mul_succ]
  exact b

theorem t_h2 (S : Nat) (Ms : List Nat) : 2 * tOf S Ms <= S + 2 * offs Ms + 2 := by
  have ⟨a, _⟩ := half_le (S + 2 * offs Ms)
  show 2 * (LibMod.dv 2 (S + 2 * offs Ms) + 1) <= S + 2 * offs Ms + 2
  rw [Nat.mul_succ]
  exact Nat.add_le_add_right a 2

/-- **The table step of Williams' algorithm for the SYM function with moduli Ms, outermost first.** -/
theorem dec_ff (w k k1 S : Nat) (L : List (List Nat)) (Ms : List Nat) (K : List Bool) (fl : Bool)
    (hP : AllPos Ms) (hF : Fits (w + 1 + k1) 0 (revN Ms []))
    (hK : K.length = (levsOf (w + 1 + k1) 0 (revN Ms [])).length) (ht : tOf S Ms < 2 ^ (w + 1 + k1))
    (c c2 : List Bool) (x : Nat -> List Bool)
    (x50 : x 50 = revApp (encL (w + 1 + k1) (levsOf (w + 1 + k1) 0 (revN Ms [])) []) [])
    (x51 : x 51 = revApp K []) (x53 : x 53 = [fl])
    (x55 : x 55 = revApp (notL (wd (w + 1 + k1) (tOf S Ms))) []) (x57 : x 57 = rep (k1 + 1) false)
    (x21 : x 21 = []) (x22 : x 22 = []) (x23 : x 23 = []) (x24 : x 24 = []) (x25 : x 25 = []) (x26 : x 26 = []) (x27 : x 27 = []) (x29 : x 29 = []) (x30 : x 30 = []) (x31 : x 31 = []) (x32 : x 32 = []) (x33 : x 33 = []) (x34 : x 34 = []) (x35 : x 35 = []) (x36 : x 36 = []) (x37 : x 37 = []) (x38 : x 38 = []) (x39 : x 39 = []) (x40 : x 40 = []) (x41 : x 41 = []) (x42 : x 42 = []) (x43 : x 43 = []) (x44 : x 44 = []) (x45 : x 45 = []) (x46 : x 46 = []) (x52 : x 52 = []) (x56 : x 56 = []) (x58 : x 58 = []) (x59 : x 59 = []) (x60 : x 60 = [])
    (hc : c.length = k) (hc2 : c2.length = k) (hB : L.length * pw2 k < 2 ^ (w + 1))
    (h9 : x 9 = tblM [mks 0 k L] []) (h11 : x 11 = c) (h12 : x 12 = c2) (h13 : x 13 = rep (w + 1) true)
    (h0 : x 0 = []) (hx1 : x 1 = []) (hx2 : x 2 = []) (h3 : x 3 = []) (h4 : x 4 = []) (h5 : x 5 = [])
    (h6 : x 6 = []) (h7 : x 7 = []) (h8 : x 8 = []) (h10 : x 10 = []) (h14 : x 14 = []) (h15 : x 15 = [])
    (h16 : x 16 = []) :
    Exists fun n : Nat => Exists fun y : Nat -> List Bool =>
      n <= zB w k L.length + (pw2 k * (4 * (w + 1) + cFp w k1 (levsOf (w + 1 + k1) 0 (revN Ms [])) + 8) + 2) /\
      RunsI (fP Fp) n 0 x (374 + (12 + (Fp.length + 3))) y /\
      isNe (y 15) = LibAccSatTable.anyF
        (fun v => LibAccLayerC.xb (LibAccTopMaj.majZ S (LibAccDepthSeed.nest Ms (Int.ofNat v))) fl)
        (zeta (insL L k)) := by
  have e := ms_rev (w + 1 + k1) Ms hF
  have vT : val (wd (w + 1 + k1) (tOf S Ms)) = tOf S Ms := val_wd _ _ ht
  have hP' : AllPos (revN (msOf (levsOf (w + 1 + k1) 0 (revN Ms []))) []) := by rw [e]; exact hP
  have h1 : S + 2 * offs (revN (msOf (levsOf (w + 1 + k1) 0 (revN Ms []))) []) <
      2 * val (wd (w + 1 + k1) (tOf S Ms)) := by rw [e, vT]; exact t_h1 S Ms
  have h2 : 2 * val (wd (w + 1 + k1) (tOf S Ms)) <=
      S + 2 * offs (revN (msOf (levsOf (w + 1 + k1) 0 (revN Ms []))) []) + 2 := by rw [e, vT]; exact t_h2 S Ms
  have hTlt : val (wd (w + 1 + k1) (tOf S Ms)) < 2 ^ (w + 1 + k1) := by rw [vT]; exact ht
  have ⟨n, y, hn, q, hy⟩ := dec_maj w k k1 S L (levsOf (w + 1 + k1) 0 (revN Ms [])) K (wd (w + 1 + k1) (tOf S Ms)) fl
    (good_levs (w + 1 + k1) 0 _ hF) hK (len_wd _ _) hTlt hP' h1 h2 c c2 x x50 x51 x53 x55 x57
    x21 x22 x23 x24 x25 x26 x27 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x52 x56 x58 x59 x60 hc hc2 hB h9 h11 h12 h13 h0 hx1 hx2 h3 h4 h5 h6 h7 h8 h10 h14 h15 h16
  rw [e] at hy
  exact ⟨n, y, hn, q, hy⟩

end Found.Pnp2935

#print axioms Found.Pnp2935.app_nil'
#print axioms Found.Pnp2935.revN_app
#print axioms Found.Pnp2935.revN_rev
#print axioms Found.Pnp2935.ms_rev
#print axioms Found.Pnp2935.t_h1
#print axioms Found.Pnp2935.t_h2
#print axioms Found.Pnp2935.dec_ff

/-
  T330 piece 3604. found/Pnp3604 -- H67 route (i), step 8f-7j (path P6): one shifted hit is a test.
  The innermost check of the Lautemann form reads Z = enc (enc (enc x ss) g) u: the input x (carrying the fields of
  the counter's question HitL of Pnp2676, the seed-part length k and the seed length lw), the shift string ss, the
  point g and an offset u. It takes the window blk = tk lw (dp |u| ss), forms h = g xor blk through the hash rT
  (rT_xor of Owf238), and asks HitL on the honest query hIn' x (tk k h) (dp k h); it also checks the window fits
  (|u| + lw <= |ss|). Under NP_RM in P_RM (a theorem hypothesis, never an axiom) this check W0 is a test (bf_W0), and
  hIn' rebuilds hIn of Pnp2676 from the fields of x (hIn_fld).
    * fld, fld_enc0, fld_enc1, cf_fld, cf_rTc, hIn', cf_hIn', xU, xG, xS, xX, win, hx, W0, bf_W0, hIn_fld.
  CIC dependence: none.
-/
import found.Pnp3603
import found.Pnp2676
import found.Pnp3122
namespace Found.Pnp3604
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf20 (rT)
open Found.Owf37 (tk dp)
open Found.Owf219 (CompF cf_comp cf_ext)
open Found.Pnp1010 (BF)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp965 (sET sET_enc cf_sET)
open Found.Pnp266 (wR wR_enc cf_wR)
open Found.Pnp267 (T)
open Found.Pnp2676 (HitL hIn)

/-- field i of a right-nested encoding. -/
def fld : Nat -> List Bool -> List Bool
  | 0, x => fET x
  | i + 1, x => fld i (sET x)

theorem fld_enc0 (a b : List Bool) : fld 0 (enc a b) = a := fET_enc a b

theorem fld_enc1 (i : Nat) (a b : List Bool) : fld (i + 1) (enc a b) = fld i b := by
  show fld i (sET (enc a b)) = fld i b
  rw [sET_enc]

theorem cf_fld : forall (i : Nat) (X : List Bool -> List Bool), CompF T X -> CompF T (fun z => fld i (X z))
  | 0, X, cX => cf_comp T T X fET cX cf_fET (fun _ _ => True.intro)
  | i + 1, X, cX => cf_fld i (fun z => sET (X z)) (cf_comp T T X sET cX cf_sET (fun _ _ => True.intro))

/-- the hash rT on computed arguments. -/
theorem cf_rTc (M W S : List Bool -> List Bool) (cM : CompF T M) (cW : CompF T W) (cS : CompF T S) :
    CompF T (fun z => rT (M z).length (W z) (S z)) := by
  have cIn : CompF T (fun z => enc (tr (M z).length) (enc (W z) (enc (S z) []))) :=
    Found.Owf274.cf_cons2 T _ _ (Found.Pnp1057.cf_len M cM)
      (Found.Owf274.cf_cons2 T _ _ cW (Found.Owf274.cf_cons2 T _ _ cS (Found.Pnp271.cf_const T [])))
  have cR := cf_comp T Found.Owf224.IsRT _ _ cIn Found.Owf224.cf_rT (fun z _ => ⟨_, _, _, rfl⟩)
  exact cf_ext T _ _ cR (fun z _ => by
    show rT (M z).length (W z) (S z) = rT (Found.Owf219.fE (enc (tr (M z).length) _)).length
      (Found.Owf219.fE (Found.Owf219.sE (enc (tr (M z).length) (enc (W z) (enc (S z) [])))))
      (Found.Owf219.fE (Found.Owf219.sE (Found.Owf219.sE (enc (tr (M z).length) (enc (W z) (enc (S z) []))))))
    rw [Found.Owf219.sE_enc (tr (M z).length) (enc (W z) (enc (S z) [])), Found.Owf219.sE_enc (W z) (enc (S z) []),
      Found.Owf219.fE_enc (tr (M z).length), Found.Owf219.fE_enc (W z), Found.Owf219.fE_enc (S z), Found.Owf147.tr_len])

/-- the query of HitL rebuilt from the fields of x. -/
def hIn' (x s t : List Bool) : List Bool :=
  enc (fld 0 x) (enc (fld 1 x) (enc (fld 2 x) (enc (fld 3 x) (enc (fld 4 x) (enc s (enc t []))))))

theorem cf_hIn' (X S Tt : List Bool -> List Bool) (cX : CompF T X) (cS : CompF T S) (cT : CompF T Tt) :
    CompF T (fun z => hIn' (X z) (S z) (Tt z)) :=
  Found.Owf274.cf_cons2 T _ _ (cf_fld 0 X cX) (Found.Owf274.cf_cons2 T _ _ (cf_fld 1 X cX)
    (Found.Owf274.cf_cons2 T _ _ (cf_fld 2 X cX) (Found.Owf274.cf_cons2 T _ _ (cf_fld 3 X cX)
      (Found.Owf274.cf_cons2 T _ _ (cf_fld 4 X cX) (Found.Owf274.cf_cons2 T _ _ cS
        (Found.Owf274.cf_cons2 T _ _ cT (Found.Pnp271.cf_const T [])))))))

def xU (Z : List Bool) : List Bool := wR Z
def xG (Z : List Bool) : List Bool := wR (fET Z)
def xS (Z : List Bool) : List Bool := wR (fET (fET Z))
def xX (Z : List Bool) : List Bool := fET (fET (fET Z))

/-- the window of ss at offset |u|. -/
def win (Z : List Bool) : List Bool := tk (fld 6 (xX Z)).length (dp (xU Z).length (xS Z))

/-- the shifted point g xor window, through the hash. -/
def hx (Z : List Bool) : List Bool := rT (xG Z).length [true, true] (xG Z ++ win Z)

/-- the innermost check of the Lautemann form. -/
def W0 (Z : List Bool) : Bool :=
  Nat.ble ((xU Z).length + (fld 6 (xX Z)).length) (xS Z).length &&
    HitL (hIn' (xX Z) (tk (fld 5 (xX Z)).length (hx Z)) (dp (fld 5 (xX Z)).length (hx Z)))

theorem bf_W0 (hp : Found.Pnp3035.NPinP) : BF T W0 := by
  have c1 : CompF T fET := cf_fET
  have cX2 : CompF T (fun Z => fET (fET Z)) := cf_comp T T fET fET c1 cf_fET (fun _ _ => True.intro)
  have cX : CompF T xX := cf_comp T T _ fET cX2 cf_fET (fun _ _ => True.intro)
  have cU : CompF T xU := cf_wR
  have cG : CompF T xG := cf_comp T T fET wR c1 cf_wR (fun _ _ => True.intro)
  have cS : CompF T xS := cf_comp T T _ wR cX2 cf_wR (fun _ _ => True.intro)
  have c6 : CompF T (fun Z => fld 6 (xX Z)) := cf_fld 6 xX cX
  have c5 : CompF T (fun Z => fld 5 (xX Z)) := cf_fld 5 xX cX
  have cD : CompF T (fun Z => dp (xU Z).length (xS Z)) :=
    Found.Owf275.cf_dp2 T _ _ (Found.Pnp1057.cf_len xU cU) cS (fun Z => (xU Z).length) (fun _ _ => rfl)
  have cW : CompF T win :=
    Found.Owf275.cf_tk2 T _ _ (Found.Pnp1057.cf_len _ c6) cD (fun Z => (fld 6 (xX Z)).length) (fun _ _ => rfl)
  have cH : CompF T hx :=
    cf_rTc xG (fun _ => [true, true]) (fun Z => xG Z ++ win Z) cG (Found.Pnp271.cf_const T [true, true])
      (Found.Owf274.cf_app2 T _ _ cG cW)
  have cTk : CompF T (fun Z => tk (fld 5 (xX Z)).length (hx Z)) :=
    Found.Owf275.cf_tk2 T _ _ (Found.Pnp1057.cf_len _ c5) cH (fun Z => (fld 5 (xX Z)).length) (fun _ _ => rfl)
  have cDp : CompF T (fun Z => dp (fld 5 (xX Z)).length (hx Z)) :=
    Found.Owf275.cf_dp2 T _ _ (Found.Pnp1057.cf_len _ c5) cH (fun Z => (fld 5 (xX Z)).length) (fun _ _ => rfl)
  have cQ := cf_hIn' xX _ _ cX cTk cDp
  have bH := Found.Pnp3035.hit_bf hp _ cQ
  have cA : CompF T (fun Z => tr ((xU Z).length + (fld 6 (xX Z)).length)) :=
    cf_ext T _ _ (Found.Owf274.cf_app2 T _ _ (Found.Pnp1057.cf_len xU cU) (Found.Pnp1057.cf_len _ c6))
      (fun Z _ => (Found.Owf195.tr_app (xU Z).length (fld 6 (xX Z)).length).symm)
  have bL := Found.Pnp1010.bf_ble T (fun Z => (xU Z).length + (fld 6 (xX Z)).length) (fun Z => (xS Z).length) cA
    (Found.Pnp1057.cf_len xS cS)
  exact Found.Pnp1010.bf_and T _ _ bL bH

/-- **on an honest x, hIn' is the query hIn of Pnp2676.** -/
theorem hIn_fld (l L n m : Nat) (Q D R s t : List Bool) :
    hIn' (enc (tr (l * L)) (enc (tr l) (enc (enc (tr (n + 1)) (enc (tr L) Q)) (enc D (enc (tr m) R))))) s t =
      hIn l L n m Q D s t := by
  unfold hIn'
  rw [fld_enc0, fld_enc1, fld_enc0, fld_enc1, fld_enc1, fld_enc0, fld_enc1, fld_enc1, fld_enc1, fld_enc0,
    fld_enc1, fld_enc1, fld_enc1, fld_enc1, fld_enc0]
  rfl

end Found.Pnp3604

#print axioms Found.Pnp3604.fld_enc0
#print axioms Found.Pnp3604.fld_enc1
#print axioms Found.Pnp3604.cf_fld
#print axioms Found.Pnp3604.cf_rTc
#print axioms Found.Pnp3604.cf_hIn'
#print axioms Found.Pnp3604.bf_W0
#print axioms Found.Pnp3604.hIn_fld

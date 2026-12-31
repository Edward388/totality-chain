/-
  T330 piece 3218. found/Pnp3218 -- chain 3, step C3-7 s4 (TLA9f-18p-1): one width for the seed table and its element
  list together. WT adds to Wsd (Pnp3209) the four code constants cLL, cPN, cQQ, cQL that vb_elsT (Pnp3203) asks for, so
  every constant either value bound needs is at most WT (le_WT and the tail lemmas). vb_elsW is vb_elsT and vb_seedWT is
  vb_seedT (Pnp3205) at the width WT, both without constant side conditions; WTPE gives WT as a polynomial expression
  (pe_WT).
    * WT, le_WT, w_hLL, w_hPN, w_hQQ, w_hQL, vb_elsW, vb_seedWT, WTPE, pe_WT.
  CIC dependence: none.
-/
import found.Pnp3209
import found.Pnp3203
namespace Found.Pnp3218
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp3 (PE pe)
open Found.Pnp3001 (VB)
open Found.Pnp3005 (cL allB)
open Found.Pnp3007 (cLL)
open Found.Pnp3017 (pb)
open Found.Pnp3055 (mapMd)
open Found.Pnp3057 (mulL)
open Found.Pnp3152 (seedT elsT)
open Found.Pnp3200 (cPN)
open Found.Pnp3201 (cQQ)
open Found.Pnp3202 (cQL)
open Found.Pnp3204 (Bd)
open Found.Pnp3205 (vb_seedT)
open Found.Pnp3203 (vb_elsT)
open Found.Pnp3209 (Wsd WsdPE pe_wsd w_h8 w_h3 w_hW w_hP w_hPP w_hS w_hSP w_hcI w_hE w_hL w_hPr w_hTu w_hTL w_hPL
  w_hIn w_hOut eL eP lin a3 m6)

/-- the joint width: Wsd and the four element-list constants. -/
def WT (M N B T K : Nat) : Nat := Wsd M N B T K + (cLL M B K + (cPN M B K + (cQQ M B K + (cQL M B K + 0))))

theorem le_WT {M N B T K a : Nat} (h : a <= Wsd M N B T K) : a <= WT M N B T K := Nat.le_trans h (Nat.le_add_right _ _)
theorem w_hLL (M N B T K : Nat) : cLL M B K <= WT M N B T K := pb _ _ _ (Nat.le_add_right _ _)
theorem w_hPN (M N B T K : Nat) : cPN M B K <= WT M N B T K := pb _ _ _ (pb _ _ _ (Nat.le_add_right _ _))
theorem w_hQQ (M N B T K : Nat) : cQQ M B K <= WT M N B T K := pb _ _ _ (pb _ _ _ (pb _ _ _ (Nat.le_add_right _ _)))
theorem w_hQL (M N B T K : Nat) : cQL M B K <= WT M N B T K :=
  pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (Nat.le_add_right _ _))))

/-- **the element list at the joint width.** -/
theorem vb_elsW {G : List Ty} (q g0 M N B T K : Nat) (g : List Nat)
    (hAA : q + q * q <= M) (hq2 : q + q <= M) (hq1 : Nat.lt (q + 1) M) (hDN : g.length + 1 + 1 <= N)
    (hDB : g.length + 1 <= B)
    (E ng : Tm G (.list .nat)) (p d n : Tm G .nat) (r : Env G)
    (vE : VB (WT M N B T K) E r) (vng : VB (WT M N B T K) ng r) (vp : VB (WT M N B T K) p r)
    (vd : VB (WT M N B T K) d r) (vn : VB (WT M N B T K) n r)
    (hp : den p r = q + 1) (hng : den ng r = mapMd (q + 1) (mulL q (g0 :: g))) (hd : den d r = g.length + 1)
    (hgB : allB q (den ng r)) (hgN : (den ng r).length <= N)
    (hEB : allB q (den E r)) (hE1 : 1 <= (den E r).length) (hEN : (den E r).length <= B)
    (hnB : Nat.le (den n r) B) (hnN : Nat.le (den n r) N) (hEK : Nat.le (Nat.pow (den E r).length (den n r)) K) :
    VB (WT M N B T K) (elsT E ng p d n) r :=
  vb_elsT q g0 M N B K (WT M N B T K) g (le_WT (w_h8 M N B T K)) (le_WT (w_h3 M N B T K)) (le_WT (w_hW M N B T K))
    (le_WT (w_hP M N B T K)) (le_WT (w_hS M N B T K)) hAA hq2 hq1 hDN (le_WT (w_hL M N B T K)) (w_hLL M N B T K)
    (w_hPN M N B T K) (w_hQQ M N B T K) (w_hQL M N B T K) hDB E ng p d n r vE vng vp vd vn hp hng hd hgB hgN hEB hE1
    hEN hnB hnN hEK

/-- **the seed table at the joint width.** -/
theorem vb_seedWT {G : List Ty} (q g0 M N B T K : Nat) (g : List Nat) (hNM : N <= M)
    (hAA : q + q * q <= M) (hq2 : q + q <= M) (hq1 : Nat.lt (q + 1) M)
    (hDM : g.length + 1 <= M) (hN2 : g.length + 1 + (g.length + 1) + 1 <= N) (hDB : g.length + 1 <= B)
    (ng : Tm G (.list .nat)) (els' : Tm G (.list (.list .nat))) (p d E n t : Tm G .nat) (r : Env G)
    (vng : VB (WT M N B T K) ng r) (vels : VB (WT M N B T K) els' r) (vp : VB (WT M N B T K) p r)
    (vd : VB (WT M N B T K) d r) (vE : VB (WT M N B T K) E r) (vn : VB (WT M N B T K) n r)
    (vt : VB (WT M N B T K) t r)
    (hp : den p r = q + 1) (hng : den ng r = mapMd (q + 1) (mulL q (g0 :: g))) (hd : den d r = g.length + 1)
    (hX : Bd q (g.length + 1) (den els' r)) (hX1 : 1 <= (den els' r).length)
    (hXX : Nat.le ((den els' r).length * (den els' r).length) K)
    (hK : Nat.le (Nat.pow ((den els' r).length * (den els' r).length) (den t r)) K)
    (htT : Nat.le (den t r) T) (hnM : Nat.le (den n r) M) (hnN : Nat.le (den n r) N) (hnB : Nat.le (den n r) B) :
    VB (WT M N B T K) (seedT ng els' p d E n t) r :=
  vb_seedT q g0 M N B T K (WT M N B T K) g (le_WT (w_h8 M N B T K)) (le_WT (w_h3 M N B T K)) (le_WT (w_hW M N B T K)) (le_WT (w_hP M N B T K)) (le_WT (w_hPP M N B T K)) (le_WT (w_hS M N B T K)) (le_WT (w_hSP M N B T K)) (le_WT (w_hcI M N B T K)) (le_WT (w_hE M N B T K)) hNM hAA hq2 hq1 hDM hN2 hDB
    (le_WT (w_hL M N B T K)) (le_WT (w_hPr M N B T K)) (le_WT (w_hTu M N B T K)) (le_WT (w_hTL M N B T K)) (le_WT (w_hPL M N B T K)) (le_WT (w_hIn M N B T K)) (le_WT (w_hOut M N B T K)) ng els' p d E n t r vng vels vp vd vE vn vt hp hng hd hX hX1 hXX hK htT hnM hnN hnB

/-- WT as a polynomial expression. -/
def eLL (a c e : PE) : PE := .add (.mul e (.add (.add (eL a c) (eL a c)) (.c 2))) (.c 2)
def WTPE (a b c d e : PE) : PE :=
  .add (WsdPE a b c d e) (.add (eLL a c e) (.add (a3 (eLL a c e) (eLL a c e) (m6 a))
    (.add (a3 (eLL a c e) (eLL a c e) (eLL a c e)) (.add (a3 (eLL a c e) (eLL a c e) (eL a c)) (.c 0)))))

theorem pe_WT (a b c d e : PE) (k : Nat) :
    pe (WTPE a b c d e) k = WT (pe a k) (pe b k) (pe c k) (pe d k) (pe e k) := rfl

end Found.Pnp3218

#print axioms Found.Pnp3218.le_WT
#print axioms Found.Pnp3218.w_hLL
#print axioms Found.Pnp3218.w_hPN
#print axioms Found.Pnp3218.w_hQQ
#print axioms Found.Pnp3218.w_hQL
#print axioms Found.Pnp3218.vb_elsW
#print axioms Found.Pnp3218.vb_seedWT
#print axioms Found.Pnp3218.pe_WT

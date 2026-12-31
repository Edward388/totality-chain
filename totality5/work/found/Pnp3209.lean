/-
  T330 piece 3209. found/Pnp3209 -- chain 3, step C3-7 s4 (TLA9f-18l): one width for the seed table. Wsd M N B T K is
  the sum of the sixteen code constants that vb_seedT (Pnp3205) asks to be at most the width, so each of them is at most
  Wsd (w_h8 ... w_hOut) and vb_seedW states vb_seedT with the width Wsd and none of those sixteen side conditions.
  WsdPE gives the same width as a polynomial expression: pe (WsdPE a b c d e) n = Wsd (pe a n) ... (pe e n) (pe_wsd),
  which is how the width enters cf_of_VB (Pnp3047).
    * Wsd, w_h8 ... w_hOut, vb_seedW, WsdPE, pe_wsd.
  CIC dependence: none.
-/
import found.Pnp3205
import found.Pnp3017
namespace Found.Pnp3209
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp3 (PE pe)
open Found.Pnp3001 (VB)
open Found.Pnp3005 (cL)
open Found.Pnp3006 (cP)
open Found.Pnp3055 (mapMd)
open Found.Pnp3057 (mulL)
open Found.Pnp3152 (seedT)
open Found.Pnp3171 (cS)
open Found.Pnp3179 (cPP)
open Found.Pnp3188 (cSP c4 c3 cNN)
open Found.Pnp3196 (cE)
open Found.Pnp3197 (cI)
open Found.Pnp3204 (cPr cTu cTL Bd)
open Found.Pnp3205 (cIn cOut vb_seedT)
open Found.Pnp3017 (pb)

/-- the width of the seed table: the sum of the sixteen code constants. -/
def Wsd (M N B T K : Nat) : Nat :=
  8 + ((3 * (6 * M + 2) + 2) + ((cL M N + cL M N + 2 + (6 * M + 2)) + (cP M N + (cPP M N + (cS M N + (cSP M N + (cI M N + (cE M N + (cL M B + (cPr M B + (cTu M B T + (cTL M B T K + ((K * (2 * cPr M B + 2) + 2) + (cIn M B T + (cOut M B T K + (0))))))))))))))))

theorem w_h8 (M N B T K : Nat) : 8 <= Wsd M N B T K := Nat.le_add_right _ _
theorem w_h3 (M N B T K : Nat) : (3 * (6 * M + 2) + 2) <= Wsd M N B T K := pb _ _ _ (Nat.le_add_right _ _)
theorem w_hW (M N B T K : Nat) : (cL M N + cL M N + 2 + (6 * M + 2)) <= Wsd M N B T K := pb _ _ _ (pb _ _ _ (Nat.le_add_right _ _))
theorem w_hP (M N B T K : Nat) : cP M N <= Wsd M N B T K := pb _ _ _ (pb _ _ _ (pb _ _ _ (Nat.le_add_right _ _)))
theorem w_hPP (M N B T K : Nat) : cPP M N <= Wsd M N B T K := pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (Nat.le_add_right _ _))))
theorem w_hS (M N B T K : Nat) : cS M N <= Wsd M N B T K := pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (Nat.le_add_right _ _)))))
theorem w_hSP (M N B T K : Nat) : cSP M N <= Wsd M N B T K := pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (Nat.le_add_right _ _))))))
theorem w_hcI (M N B T K : Nat) : cI M N <= Wsd M N B T K := pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (Nat.le_add_right _ _)))))))
theorem w_hE (M N B T K : Nat) : cE M N <= Wsd M N B T K := pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (Nat.le_add_right _ _))))))))
theorem w_hL (M N B T K : Nat) : cL M B <= Wsd M N B T K := pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (Nat.le_add_right _ _)))))))))
theorem w_hPr (M N B T K : Nat) : cPr M B <= Wsd M N B T K := pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (Nat.le_add_right _ _))))))))))
theorem w_hTu (M N B T K : Nat) : cTu M B T <= Wsd M N B T K := pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (Nat.le_add_right _ _)))))))))))
theorem w_hTL (M N B T K : Nat) : cTL M B T K <= Wsd M N B T K := pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (Nat.le_add_right _ _))))))))))))
theorem w_hPL (M N B T K : Nat) : (K * (2 * cPr M B + 2) + 2) <= Wsd M N B T K := pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (Nat.le_add_right _ _)))))))))))))
theorem w_hIn (M N B T K : Nat) : cIn M B T <= Wsd M N B T K := pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (Nat.le_add_right _ _))))))))))))))
theorem w_hOut (M N B T K : Nat) : cOut M B T K <= Wsd M N B T K := pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (pb _ _ _ (Nat.le_add_right _ _)))))))))))))))

/-- **the seed table bounded by the one width Wsd.** -/
theorem vb_seedW {G : List Ty} (q g0 M N B T K : Nat) (g : List Nat) (hNM : N <= M)
    (hAA : q + q * q <= M) (hq2 : q + q <= M) (hq1 : Nat.lt (q + 1) M)
    (hDM : g.length + 1 <= M) (hN2 : g.length + 1 + (g.length + 1) + 1 <= N) (hDB : g.length + 1 <= B)
    (ng : Tm G (.list .nat)) (els' : Tm G (.list (.list .nat))) (p d E n t : Tm G .nat) (r : Env G)
    (vng : VB (Wsd M N B T K) ng r) (vels : VB (Wsd M N B T K) els' r) (vp : VB (Wsd M N B T K) p r)
    (vd : VB (Wsd M N B T K) d r) (vE : VB (Wsd M N B T K) E r) (vn : VB (Wsd M N B T K) n r)
    (vt : VB (Wsd M N B T K) t r)
    (hp : den p r = q + 1) (hng : den ng r = mapMd (q + 1) (mulL q (g0 :: g))) (hd : den d r = g.length + 1)
    (hX : Bd q (g.length + 1) (den els' r)) (hX1 : 1 <= (den els' r).length)
    (hXX : Nat.le ((den els' r).length * (den els' r).length) K)
    (hK : Nat.le (Nat.pow ((den els' r).length * (den els' r).length) (den t r)) K)
    (htT : Nat.le (den t r) T) (hnM : Nat.le (den n r) M) (hnN : Nat.le (den n r) N) (hnB : Nat.le (den n r) B) :
    VB (Wsd M N B T K) (seedT ng els' p d E n t) r :=
  vb_seedT q g0 M N B T K (Wsd M N B T K) g (w_h8 M N B T K) (w_h3 M N B T K) (w_hW M N B T K) (w_hP M N B T K)
    (w_hPP M N B T K) (w_hS M N B T K) (w_hSP M N B T K) (w_hcI M N B T K) (w_hE M N B T K) hNM hAA hq2 hq1 hDM hN2 hDB
    (w_hL M N B T K) (w_hPr M N B T K) (w_hTu M N B T K) (w_hTL M N B T K) (w_hPL M N B T K) (w_hIn M N B T K)
    (w_hOut M N B T K) ng els' p d E n t r vng vels vp vd vE vn vt hp hng hd hX hX1 hXX hK htT hnM hnN hnB

/-! The same width as a polynomial expression. -/

def m6 (a : PE) : PE := .add (.mul (.c 6) a) (.c 2)
def a3 (u v w : PE) : PE := .add (.add (.add u v) (.c 2)) w
def lin (k u : PE) : PE := .add (.mul k (.add (.mul (.c 2) u) (.c 2))) (.c 2)
def eL (a b : PE) : PE := .add (.mul b (.add (.add (m6 a) (m6 a)) (.c 2))) (.c 2)
def eP (a b : PE) : PE := a3 (eL a b) (eL a b) (eL a b)
def eNN (a : PE) : PE := a3 (m6 a) (m6 a) (m6 a)
def e3 (a b : PE) : PE := a3 (eL a b) (eL a b) (eNN a)
def e4 (a b : PE) : PE := a3 (eL a b) (eL a b) (e3 a b)
def eS (a b : PE) : PE := a3 (eL a b) (eL a b) (a3 (eL a b) (eL a b) (m6 a))
def eSP (a b : PE) : PE := a3 (eL a b) (eL a b) (e4 a b)
def eI (a b : PE) : PE := a3 (m6 a) (m6 a) (e4 a b)
def eE (a b : PE) : PE := a3 (.c 8) (.c 8) (eL a b)
def eTu (a c d : PE) : PE := lin d (eP a c)
def eTL (a c d e : PE) : PE := lin e (eTu a c d)
def eIn (a c d : PE) : PE := lin d (eL a c)
def eOut (a c d e : PE) : PE := lin e (eIn a c d)

/-- the width Wsd as a polynomial expression in the expressions for M N B T K. -/
def WsdPE (a b c d e : PE) : PE :=
  .add (.c 8) (.add (.add (.mul (.c 3) (m6 a)) (.c 2)) (.add (a3 (eL a b) (eL a b) (m6 a)) (.add (eP a b) (.add (eP a b)
  (.add (eS a b) (.add (eSP a b) (.add (eI a b) (.add (eE a b) (.add (eL a c) (.add (eP a c) (.add (eTu a c d)
  (.add (eTL a c d e) (.add (lin e (eP a c)) (.add (eIn a c d) (.add (eOut a c d e) (.c 0))))))))))))))))

theorem pe_wsd (a b c d e : PE) (k : Nat) :
    pe (WsdPE a b c d e) k = Wsd (pe a k) (pe b k) (pe c k) (pe d k) (pe e k) := rfl

end Found.Pnp3209

#print axioms Found.Pnp3209.w_h8
#print axioms Found.Pnp3209.w_h3
#print axioms Found.Pnp3209.w_hW
#print axioms Found.Pnp3209.w_hP
#print axioms Found.Pnp3209.w_hPP
#print axioms Found.Pnp3209.w_hS
#print axioms Found.Pnp3209.w_hSP
#print axioms Found.Pnp3209.w_hcI
#print axioms Found.Pnp3209.w_hE
#print axioms Found.Pnp3209.w_hL
#print axioms Found.Pnp3209.w_hPr
#print axioms Found.Pnp3209.w_hTu
#print axioms Found.Pnp3209.w_hTL
#print axioms Found.Pnp3209.w_hPL
#print axioms Found.Pnp3209.w_hIn
#print axioms Found.Pnp3209.w_hOut
#print axioms Found.Pnp3209.vb_seedW
#print axioms Found.Pnp3209.pe_wsd

/-
  T330 piece 2174. found/Pnp2174 -- the program of the front test (route (a)-2, concrete checker H10 step
  (v), part (E6) F6d). FrontL is the whole front test as one list: the supplies (SetupL, Pnp2165), the head
  dispatcher (HeadAtL, Pnp2164), the header branch (HdrBrL, Pnp2166), the last-toucher branch (LckSelL,
  Pnp2170), the cone branch (DecBAtL, LtCpAtL, ScanAtL of Pnp2164, OBAtL of Pnp2173, the increment scan
  IncAt_Pnp2146L of Pnp2164) and the clearing of the registers 1 .. 35 (ClrsAtL, Pnp1925). Every start
  label is the end of what comes before (fD, fHb, fL, fCo, fB, fS, fA). front_of_code: a program holding
  FrontL at oF has the front layout FrontAt (Pnp2161) at oF, with end label fA + 35.

  setupL_len, hdrL_len, lckselL_len, prL_len, obL_len, fD, fHb, fL, fCo, fB, fS, fA, FrontL, front_of_code.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2173

namespace Found.Pnp2174

set_option autoImplicit false

open Found.Pnp774 (IIns binV)
open Found.Pnp779 (onesL)
open Found.Pnp1921 (CodeAt)
open Found.Pnp1929 (code_app code_eq PushesL_len)
open Found.Pnp2151 (aB hdrL)
open Found.Pnp2165 (sO SetupL setup_of_code)
open Found.Pnp2166 (zEnd HdrBrL hdr_of_code zlist_len)
open Found.Pnp2167 (USelL uselS_len)
open Found.Pnp2170 (trS teS LckSelL lcksel_of_code segS_len)
open Found.Pnp2172 (cp0 PrAtL cells_len)
open Found.Pnp2173 (OBAtL ob_of_code)
open Found.Pnp2164 (HeadAtL HeadAtL_len HeadAt_of_code DecBAtL DecBAtL_len DecBAt_of_code LtCpAtL LtCpAtL_len LtCpAt_of_code
  ScanAtL ScanAtL_len ScanAt_of_code IncAt_Pnp2146L IncAt_Pnp2146L_len IncAt_Pnp2146_of_code AnyAtL_len)

theorem fld_len (o k S G D : Nat) : (Found.Pnp1926.FldAtSL o k S G D).length = 25 := rfl
theorem clr_len (o a e : Nat) : (Found.Pnp1922.ClrAtL o a e).length = 1 := rfl
theorem bu_len (o s t u v e : Nat) : (Found.Pnp1922.BUAtL o s t u v e).length = 19 := rfl

theorem setupL_len (o k W s N : Nat) (pj : List Bool) : o + (SetupL o k W s N pj).length = sO o W s N pj + 26 + 19 := by
  unfold SetupL sO
  rw [Found.Pnp668.len_app, PushesL_len, Found.Pnp668.len_app, PushesL_len, Found.Pnp668.len_app, PushesL_len,
    Found.Pnp668.len_app, PushesL_len, Found.Pnp668.len_app, PushesL_len, Found.Pnp668.len_app, PushesL_len,
    Found.Pnp668.len_app, fld_len, Found.Pnp668.len_app, clr_len, bu_len]
  generalize (onesL W).length = a
  generalize (onesL s).length = b
  generalize (onesL (N + 3)).length = c
  generalize (aB (N + 1)).length = d
  generalize (aB (binV pj)).length = e
  lib_nat

theorem hdrL_len (o k G D Nj Ss Sw K s W Acc Rej : Nat) (psK Ps : Nat -> List Bool) (ps pj : List Bool) :
    o + (HdrBrL o k G D Nj Ss Sw K s W Acc Rej psK Ps ps pj).length =
      zEnd (hdrL psK Ps ps s W Ss Sw K) o + 2 + ((aB (binV pj + 0 * W)).length + 27) := by
  unfold HdrBrL
  rw [Found.Pnp668.len_app, <- Nat.add_assoc, zlist_len, Found.Pnp2168.len_cons, Found.Pnp2168.len_cons, Found.Pnp2164.ZFAtL_len]
  generalize zEnd (hdrL psK Ps ps s W Ss Sw K) o = a
  generalize (aB (binV pj + 0 * W)).length = b
  lib_nat

theorem lckselL_len (o K k k2 pp Sw Ss G J P U Nr Jk H T Wr Acc Rej : Nat) (psK Wps : Nat -> List Bool) :
    o + (LckSelL o K k k2 pp Sw Ss G J P U Nr Jk H T Wr Acc Rej psK Wps).length = trS o K psK Wps K := by
  unfold LckSelL
  rw [Found.Pnp668.len_app, <- Nat.add_assoc]
  have e0 : o + (USelL o k2 pp (G + 2) K (trS o K psK Wps) Acc).length = trS o K psK Wps 0 := by
    unfold USelL
    rw [Found.Pnp668.len_app, uselS_len]
    rfl
  rw [e0, segS_len]

theorem prL_len (o k S G V Xr D P T Z K Yes No : Nat) (Wps : Nat -> List Bool) :
    o + (PrAtL o k S G V Xr D P T Z K Yes No Wps).length = cp0 o Wps K := by
  unfold PrAtL
  rw [Found.Pnp668.len_app, LtCpAtL_len, Found.Pnp668.len_app, Found.Pnp2171.HdAtL_len, <- Nat.add_assoc, <- Nat.add_assoc]
  exact cells_len o K k S G V Xr D P T Yes No Wps K

theorem obL_len (o k k2 Sw S G D Cc Z Pt Nj P T Jr X0 pp C H K Yes No : Nat) (Wps : Nat -> List Bool) :
    o + (OBAtL o k k2 Sw S G D Cc Z Pt Nj P T Jr X0 pp C H K Yes No Wps).length = cp0 (o + 464) Wps K := by
  unfold OBAtL
  rw [Found.Pnp668.len_app, Found.Pnp2171.EqCpAtL_len, Found.Pnp668.len_app, Found.Pnp2172.jtest_len, Found.Pnp668.len_app,
    AnyAtL_len, Found.Pnp668.len_app, Found.Pnp2172.jtest_len, <- prL_len (o + 464) k S G (H + 3) X0 D P T Z K (o + 238 + 57) (o + 238 + 53) Wps]
  generalize (PrAtL (o + 464) k S G (H + 3) X0 D P T Z K (o + 238 + 57) (o + 238 + 53) Wps).length = a
  lib_nat

def fD (oF W s N : Nat) (pj : List Bool) : Nat := sO oF W s N pj + 26 + 19
def fHb (oF W s N : Nat) (pj : List Bool) : Nat := fD oF W s N pj + 25
def fL (oF K s W N : Nat) (psK Ps : Nat -> List Bool) (ps pj : List Bool) : Nat :=
  zEnd (hdrL psK Ps ps s W 3 1 K) (fHb oF W s N pj) + 2 + ((aB (binV pj + 0 * W)).length + 27)
def fCo (oF K s W N : Nat) (psK Ps Wps : Nat -> List Bool) (ps pj : List Bool) : Nat :=
  trS (fL oF K s W N psK Ps ps pj) K psK Wps K
def fB (oF K s W N : Nat) (psK Ps Wps : Nat -> List Bool) (ps pj : List Bool) : Nat := fCo oF K s W N psK Ps Wps ps pj + 28 + 36 + 30
def fS (oF K s W N : Nat) (psK Ps Wps : Nat -> List Bool) (ps pj : List Bool) : Nat := cp0 (fB oF K s W N psK Ps Wps ps pj + 464) Wps K
def fA (oF K s W N : Nat) (psK Ps Wps : Nat -> List Bool) (ps pj : List Bool) : Nat := fS oF K s W N psK Ps Wps ps pj + 96

def FrontL (oF k k2 Rej K s W N : Nat) (psK Ps Wps : Nat -> List Bool) (ps pj : List Bool) : List IIns :=
  SetupL oF k W s N pj ++
  (HeadAtL (fD oF W s N pj) k2 15 16 (fHb oF W s N pj) (fL oF K s W N psK Ps ps pj) (fCo oF K s W N psK Ps Wps ps pj) ++
  (HdrBrL (fHb oF W s N pj) k 10 8 7 3 1 K s W (fA oF K s W N psK Ps Wps ps pj) Rej psK Ps ps pj ++
  (LckSelL (fL oF K s W N psK Ps ps pj) K k k2 15 1 3 10 17 18 19 20 21 22 23 24 (fA oF K s W N psK Ps Wps ps pj) Rej psK Wps ++
  (DecBAtL (fCo oF K s W N psK Ps Wps ps pj) k2 15 27 12 (fCo oF K s W N psK Ps Wps ps pj + 28) ++
  (LtCpAtL (fCo oF K s W N psK Ps Wps ps pj + 28) 27 5 11 14 12 (fCo oF K s W N psK Ps Wps ps pj + 28 + 36) (fA oF K s W N psK Ps Wps ps pj) ++
  (ScanAtL (fCo oF K s W N psK Ps Wps ps pj + 28 + 36) k2 4 15 28 34 (fB oF K s W N psK Ps Wps ps pj) Rej ++
  (OBAtL (fB oF K s W N psK Ps Wps ps pj) k k2 1 2 10 8 25 26 6 7 18 23 27 28 15 4 29 K (fS oF K s W N psK Ps Wps ps pj)
      (fA oF K s W N psK Ps Wps ps pj) Wps ++
  (IncAt_Pnp2146L (fS oF K s W N psK Ps Wps ps pj) k2 15 4 29 28 10 (fCo oF K s W N psK Ps Wps ps pj + 28 + 36 + 29)
      (fA oF K s W N psK Ps Wps ps pj) ++
  Found.Pnp1925.ClrsAtL (fA oF K s W N psK Ps Wps ps pj) (fun m => m + 1) 35))))))))

def front_of_code (q : List IIns) (oF k k2 Rej K s W N : Nat) (psK Ps Wps : Nat -> List Bool) (ps pj : List Bool)
    (h : CodeAt q oF (FrontL oF k k2 Rej K s W N psK Ps Wps ps pj)) :
    Found.Pnp2161.FrontAt q oF k k2 (fA oF K s W N psK Ps Wps ps pj + 35) Rej K s W N psK Ps Wps ps pj :=
  have s1 := code_app q _ _ _ h
  have r1 := code_eq q _ (fD oF W s N pj) _ (setupL_len oF k W s N pj) s1.2
  have s2 := code_app q _ _ _ r1
  have r2 := code_eq q _ (fHb oF W s N pj) _ (by rw [HeadAtL_len]; rfl) s2.2
  have s3 := code_app q _ _ _ r2
  have r3 := code_eq q _ (fL oF K s W N psK Ps ps pj) _ (hdrL_len _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) s3.2
  have s4 := code_app q _ _ _ r3
  have r4 := code_eq q _ (fCo oF K s W N psK Ps Wps ps pj) _ (lckselL_len _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) s4.2
  have s5 := code_app q _ _ _ r4
  have r5 := code_eq q _ (fCo oF K s W N psK Ps Wps ps pj + 28) _ (by rw [DecBAtL_len]) s5.2
  have s6 := code_app q _ _ _ r5
  have r6 := code_eq q _ (fCo oF K s W N psK Ps Wps ps pj + 28 + 36) _ (by rw [LtCpAtL_len]) s6.2
  have s7 := code_app q _ _ _ r6
  have r7 := code_eq q _ (fB oF K s W N psK Ps Wps ps pj) _ (by rw [ScanAtL_len]; rfl) s7.2
  have s8 := code_app q _ _ _ r7
  have r8 := code_eq q _ (fS oF K s W N psK Ps Wps ps pj) _ (obL_len _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) s8.2
  have s9 := code_app q _ _ _ r8
  have r9 := code_eq q _ (fA oF K s W N psK Ps Wps ps pj) _ (by rw [IncAt_Pnp2146L_len]; rfl) s9.2
  { o1 := _, o2 := _, o3 := _, o4 := _, o5 := _, o6 := _, o7 := _, oD := fD oF W s N pj,
    su := setup_of_code q oF k W s N pj s1.1,
    oHb := fHb oF W s N pj, oL := fL oF K s W N psK Ps ps pj, oCo := fCo oF K s W N psK Ps Wps ps pj,
    Acc := fA oF K s W N psK Ps Wps ps pj,
    hd := HeadAt_of_code q _ k2 15 16 _ _ _ s2.1,
    h1 := _, hb := hdr_of_code q _ k 10 8 7 3 1 K s W _ Rej psK Ps ps pj s3.1,
    Tr := _, Te := _, lk := lcksel_of_code q _ K k k2 15 1 3 10 17 18 19 20 21 22 23 24 _ Rej psK Wps s4.1,
    c1 := _, c2 := _, oB := fB oF K s W N psK Ps Wps ps pj, oC := _, a := _,
    cd := DecBAt_of_code q _ k2 15 27 12 _ s5.1,
    cl := LtCpAt_of_code q _ 27 5 11 14 12 _ _ s6.1,
    cs := ScanAt_of_code q _ k2 4 15 28 34 _ Rej s7.1,
    iS := fS oF K s W N psK Ps Wps ps pj, b1 := _, b2 := _, bB := _, bC := _, bE := _, bO := _, d1 := _, d2 := _, d3 := _, d4 := _,
    ob := ob_of_code q _ k k2 1 2 10 8 25 26 6 7 18 23 27 28 15 4 29 K _ _ Wps s8.1,
    ic := IncAt_Pnp2146_of_code q _ k2 15 4 29 28 10 _ _ s9.1,
    cr := Found.Pnp1925.ClrsAt_of_code q _ (fun m => m + 1) 35 r9,
    eH := rfl }

end Found.Pnp2174

#print axioms Found.Pnp2174.setupL_len
#print axioms Found.Pnp2174.hdrL_len
#print axioms Found.Pnp2174.lckselL_len
#print axioms Found.Pnp2174.prL_len
#print axioms Found.Pnp2174.obL_len
#print axioms Found.Pnp2174.FrontL
#print axioms Found.Pnp2174.front_of_code
#print axioms Found.Pnp2174.fld_len
#print axioms Found.Pnp2174.clr_len
#print axioms Found.Pnp2174.bu_len

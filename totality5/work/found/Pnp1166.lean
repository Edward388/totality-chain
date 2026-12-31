/-
  T330 piece 1166. found/Pnp1166 -- the diagonal simulator runs within a |x| + c steps (route (a)-2,
  PNP_MAP note 91 (c): Pnp1164 diag_runP with the size parameters chosen as functions of the input
  length L = |x|: T' = c' + a L, Pf = (T' + 1)(w + 2), cf = 6 Pf + 9 (Pnp1036 inc_cost with
  J = Pf < 2^Pf), M = sB w K a (c' + 1) L and Sx the sum of its two lower bounds; every piece is
  affine-bounded (Pnp1165) by the linear forms of Pnp1160, so for a fixed simulated program
  (header w K a (c' + 1), body P', register cost cb) there are alpha and beta with every run on an
  input x within alpha |x| + beta steps).

  Tf, Pff, cfF, Ff, Mf, Ff2, Sxf, Uf, Bf: the parameters. e_*: identities with atoms. lin_*:
  affine bounds. lin_B, diag_lin.
    * lin_B, diag_lin.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1164
import found.Pnp1165
import found.Pnp1160
import found.Pnp1036
import found.Pnp310

namespace Found.Pnp1166

set_option autoImplicit false

open Found.Pnp774 (IIns binV)
open Found.Pnp795 (encLog)
open Found.Pnp805 (nthS)
open Found.Pnp810 (trs)
open Found.Pnp822 (encP)
open Found.Pnp850 (DupAt)
open Found.Pnp885 (LoopAt Valid)
open Found.Pnp927 (cs20)
open Found.Pnp933 (UPre)
open Found.Pnp951 (LInv)
open Found.Pnp957 (FmtStageAt decL)
open Found.Pnp961 (InP)
open Found.Pnp967 (RStageAt)
open Found.Pnp973 (FmtC)
open Found.Pnp981 (GlueAt)
open Found.Pnp987 (StartOk)
open Found.Pnp988 (Pc0At inp_lt)
open Found.Pnp991 (LastAt)
open Found.Pnp1011 (StageSpecB)
open Found.Pnp1048 (rS)
open Found.Pnp1072 (jK qK)
open Found.Pnp1084 (fB)
open Found.Pnp779 (lead)
open Found.Pnp9 (pow2)

open Found.Pnp1088 (fullB)
open Found.Pnp1092 (UPreL)
open Found.Pnp1034 (cR)
open Found.Pnp1028 (cCore)
open Found.Pnp997 (RGlueAt)
open Found.Pnp934 (RegStageAt)
open Found.Pnp925 (RdAgree)
open Found.Pnp828 (passE)
open Found.Pnp1000 (efP)

open Found.Pnp1088 (fullB)
open Found.Pnp1092 (UPreL)
open Found.Pnp1028 (cCore)
open Found.Pnp925 (RdAgree)
open Found.Pnp828 (passE)
open Found.Pnp1000 (efP)
open Found.Pnp1095 (rgB)
open Found.Pnp1158 (fullP)
open Found.Pnp1159 (univP)
open Found.Pnp1132 (cRest cCoreP)
open Found.Pnp1162 (uq uq_S)
open Found.Pnp1124 (sB sim_gen)
open Found.Pnp778 (emp)
open Found.Pnp799 (IRuns)

open Found.Pnp1164 (diag_runP)
open Found.Pnp1165 (LinB lin_aff lin_const lin_add lin_smul lin_le)
open Found.Pnp1037 (cF)
open Found.Pnp1124 (sB)
open Found.Pnp1143 (cP)
open Found.Pnp1148 (cOk)
open Found.Pnp1072 (qK)

section
variable (P : List IIns) (w K a c' cb : Nat)

def Tf (L : Nat) : Nat := c' + a * L
def Pff (L : Nat) : Nat := (Tf a c' L + 1) * (w + 2)
def cfF (L : Nat) : Nat := 6 * Pff w a c' L + 9
def Ff (L : Nat) : Nat := cF w (cfF w a c' L)
def Mf (L : Nat) : Nat := sB w K a (c' + 1) L
def Ful (L : Nat) : Nat := fullP P (Tf a c' L) w (cfF w a c' L) (Mf w K a c' L) 0
def Sxf (L : Nat) : Nat :=
  (Tf a c' L + 1) * (cb + 2) + 1 + (Tf a c' L + 1) +
    (Mf w K a c' L + Ful P w K a c' L + rgB (Mf w K a c' L) (Ful P w K a c' L) K)
def Uf (L : Nat) : Nat := univP P (Tf a c' L) w (cfF w a c' L) 0 (Mf w K a c' L) K cb (Sxf P w K a c' cb L)
def Bf (L : Nat) : Nat := 1 + Mf w K a c' L + Uf P w K a c' cb L + (Mf w K a c' L + Uf P w K a c' cb L + 3)

end

theorem e_cf (a c' w L : Nat) : 6 * ((c' + a * L + 1) * (w + 2)) + 9 = (6 * (w + 2) * a) * L + (6 * ((c' + 1) * (w + 2)) + 9) := by
  lib_nat

theorem e_cF (w c : Nat) : 7 * w + 2 + (w + 1) * (c + 3) + (2 * c + 2) = (w + 3) * c + (10 * w + 7) := by lib_nat

theorem e_sB (C a c L : Nat) : C + (a * (24 * L + 4) + C + 1 + (3 * c + 1) + (7 * (c + a * L) + 2)) =
    (31 * a) * L + (C + C + 4 * a + 10 * c + 4) := by lib_nat

theorem e_full (p o q w T M F : Nat) :
    12 * p + 4 * o + q + 13 * w + 78 * T + 14 * T * p + 4 * T * o + T * q + 11 * M + 4 * 0 + 12 * F + 131 =
    (78 + 14 * p + 4 * o + q) * T + 11 * M + 12 * F + (12 * p + 4 * o + q + 13 * w + 131) := by lib_nat

theorem e_sx (T M Fu cb K : Nat) :
    (T + 1) * (cb + 2) + 1 + (T + 1) + (M + Fu + (((M + Fu) + 1) + ((M + Fu) + 1) + (7 * K + 2))) =
    (cb + 3) * T + 3 * M + 3 * Fu + (cb + 7 * K + 8) := by lib_nat

theorem e_Ug (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 p o q w K cb T M Sx F : Nat) :
    a1 * p + a2 * o + a3 * q + a4 * w + a5 * K + K * cb + a6 * K * T + K * T * cb + a7 * K * Sx + a8 * T + a9 * T * p + a2 * T * o + a3 * T * q + a10 * M + a2 * 0 + a1 * F + a11 =
    (a6 * K + K * cb + a8 + a9 * p + a2 * o + a3 * q) * T + a10 * M + (a7 * K) * Sx + a1 * F +
      (a1 * p + a2 * o + a3 * q + a4 * w + a5 * K + K * cb + a11) := by lib_nat

theorem e_U (p o q w K cb T M Sx F : Nat) :
    180 * p + 60 * o + 15 * q + 195 * w + 53 * K + K * cb + 9 * K * T + K * T * cb + 3 * K * Sx + 1170 * T + 210 * T * p + 60 * T * o + 15 * T * q + 179 * M + 60 * 0 + 180 * F + 1990 =
    (9 * K + K * cb + 1170 + 210 * p + 60 * o + 15 * q) * T + 179 * M + (3 * K) * Sx + 180 * F +
      (180 * p + 60 * o + 15 * q + 195 * w + 53 * K + K * cb + 1990) :=
  e_Ug 180 60 15 195 53 9 3 1170 210 179 1990 p o q w K cb T M Sx F

theorem e_B (M U : Nat) : 1 + M + U + (M + U + 3) = 2 * M + 2 * U + 4 := by lib_nat

theorem lin3 (f g h : Nat -> Nat) (hf : LinB f) (hg : LinB g) (hh : LinB h) (c1 c2 c3 d : Nat) :
    LinB (fun L => c1 * f L + c2 * g L + c3 * h L + d) :=
  lin_add _ _ (lin_add _ _ (lin_add _ _ (lin_smul c1 f hf) (lin_smul c2 g hg)) (lin_smul c3 h hh)) (lin_const d)

theorem lin4 (f g h k : Nat -> Nat) (hf : LinB f) (hg : LinB g) (hh : LinB h) (hk : LinB k) (c1 c2 c3 c4 d : Nat) :
    LinB (fun L => c1 * f L + c2 * g L + c3 * h L + c4 * k L + d) :=
  lin_add _ _ (lin_add _ _ (lin_add _ _ (lin_add _ _ (lin_smul c1 f hf) (lin_smul c2 g hg)) (lin_smul c3 h hh))
    (lin_smul c4 k hk)) (lin_const d)

section
variable (P : List IIns) (w K a c' cb : Nat)

theorem lin_T : LinB (Tf a c') :=
  lin_le _ _ (fun L => Nat.le_of_eq (Nat.add_comm c' (a * L))) (lin_aff a c')

theorem lin_cf : LinB (cfF w a c') :=
  lin_le _ _ (fun L => Nat.le_of_eq (e_cf a c' w L)) (lin_aff _ _)

theorem lin_F : LinB (Ff w a c') :=
  lin_le _ _ (fun L => Nat.le_of_eq (e_cF w (cfF w a c' L))) (lin_add _ _ (lin_smul (w + 3) _ (lin_cf w a c')) (lin_const _))

theorem lin_M : LinB (Mf w K a c') :=
  lin_le _ _ (fun L => Nat.le_of_eq (e_sB _ a (c' + 1) L)) (lin_aff _ _)

theorem lin_Ful : LinB (Ful P w K a c') :=
  lin_le _ _ (fun L => Nat.le_of_eq ((Found.Pnp1160.fullP_eq P (Tf a c' L) w (cfF w a c' L) (Mf w K a c' L) 0).trans
      (e_full (cP w) (cOk P w) (qK P w) w (Tf a c' L) (Mf w K a c' L) (Ff w a c' L))))
    (lin3 _ _ _ (lin_T a c') (lin_M w K a c') (lin_F w a c') _ _ _ _)

theorem lin_Sx : LinB (Sxf P w K a c' cb) :=
  lin_le _ _ (fun L => Nat.le_of_eq (e_sx (Tf a c' L) (Mf w K a c' L) (Ful P w K a c' L) cb K))
    (lin3 _ _ _ (lin_T a c') (lin_M w K a c') (lin_Ful P w K a c') _ _ _ _)

theorem lin_U : LinB (Uf P w K a c' cb) :=
  lin_le _ _ (fun L => Nat.le_of_eq ((Found.Pnp1160.univP_eq P (Tf a c' L) w (cfF w a c' L) 0 (Mf w K a c' L) K cb
      (Sxf P w K a c' cb L)).trans (e_U (cP w) (cOk P w) (qK P w) w K cb (Tf a c' L) (Mf w K a c' L) (Sxf P w K a c' cb L) (Ff w a c' L))))
    (lin4 _ _ _ _ (lin_T a c') (lin_M w K a c') (lin_Sx P w K a c' cb) (lin_F w a c') _ _ _ _ _)

theorem lin_B : LinB (Bf P w K a c' cb) :=
  lin_le _ _ (fun L => Nat.le_of_eq (e_B (Mf w K a c' L) (Uf P w K a c' cb L)))
    (lin_add _ _ (lin_add _ _ (lin_smul 2 _ (lin_M w K a c')) (lin_smul 2 _ (lin_U P w K a c' cb))) (lin_const 4))

end

theorem diag_lin (w K a c' cb : Nat) (P' : List IIns) (P : List IIns) (hP : P = .rdx w K 1 1 1 :: .rdx a (c' + 1) 2 2 2 :: P') :
    Exists fun al : Nat => Exists fun be : Nat =>
    forall (xs : List (List Bool)) (s : List Bool) (_hs : nthS xs 3 = some s) (sP : List Bool)
    (_hk2 : nthS xs 0 = some (encP P sP)) (_hPw : P.length <= w)
    (xsim : List (List Bool)) (_hRd : forall p1 ins p2, P = p1 ++ ins :: p2 -> RdAgree xs xsim 0 1 2 5 ins) (S0 : Nat)
    (_hE : forall p1 ins p2 sP', nthS xs 0 = some (encP (p1 ++ ins :: p2) sP') -> Found.Pnp1025.eF ins <= S0)
    (_hcbK : forall t, t < K -> forall t' p1 ins p2 sP' m, t' < (c' + a * (encP P sP).length) + 1 -> nthS xs 0 = some (encP (p1 ++ ins :: p2) sP') ->
    (decL w s t').pc = p1.length -> w = (decL w s t').pc + m ->
      cCoreP S0 m (decL w s t').pc p1 ins t + 15 * (S0 + w + 1 + cRest S0 p1 ins t + 1) <= cb),
    (((((FmtC xs 3 w ((c' + a * (encP P sP).length) + 1) s /\ forall u, u < (c' + a * (encP P sP).length) + 1 -> InP (decL w s) P w u) /\ (decL w s (c' + a * (encP P sP).length)).pc = 2) /\
        ((decL w s 0).pc = 0 /\ Valid (decL w s) P w ((c' + a * (encP P sP).length) + 1))) /\
        forall r, r < K -> (passE xsim (fun _ => []) (decL w s) (efP P (decL w s)) r ((c' + a * (encP P sP).length) + 1)).2 = true) -> Exists fun N => Exists fun y =>
      N <= al * (encP P sP).length + be /\ IRuns xs uq N 0 emp 2139 y /\ Found.Owf4.outBit (y 16) = false) /\
    ((((((FmtC xs 3 w ((c' + a * (encP P sP).length) + 1) s /\ forall u, u < (c' + a * (encP P sP).length) + 1 -> InP (decL w s) P w u) /\ (decL w s (c' + a * (encP P sP).length)).pc = 2) /\
        ((decL w s 0).pc = 0 /\ Valid (decL w s) P w ((c' + a * (encP P sP).length) + 1))) /\
        forall r, r < K -> (passE xsim (fun _ => []) (decL w s) (efP P (decL w s)) r ((c' + a * (encP P sP).length) + 1)).2 = true) -> False) -> Exists fun N => Exists fun y =>
      N <= al * (encP P sP).length + be /\ IRuns xs uq N 0 emp 2139 y /\ Found.Owf4.outBit (y 16) = true)  := by
  obtain ⟨al, be, hb⟩ := lin_B P w K a c' cb
  refine ⟨al, be, fun xs s hs sP hk2 hPw xsim hRd S0 hE hcbK => ?_⟩
  have D := diag_runP xs w K s hs P sP hk2 hPw a c' P' hP (Pff w a c' (encP P sP).length) (cfF w a c' (encP P sP).length)
    (fun l hl => Found.Pnp1036.inc_cost _ l (Nat.lt_trans hl (Found.Pnp310.lt_pow2 _))) (Nat.le_refl _)
    xsim hRd (Mf w K a c' (encP P sP).length) S0 cb (Sxf P w K a c' cb (encP P sP).length) (Nat.le_refl _) hE
    (Nat.le_add_right _ _) hcbK (Nat.le_add_left _ _)
  refine ⟨fun hc => ?_, fun hn => ?_⟩
  · obtain ⟨N, y, b, R, o⟩ := D.1 hc
    exact ⟨N, y, Nat.le_trans b (hb _), R, o⟩
  · obtain ⟨N, y, b, R, o⟩ := D.2 hn
    exact ⟨N, y, Nat.le_trans b (hb _), R, o⟩

end Found.Pnp1166

#print axioms Found.Pnp1166.lin_B
#print axioms Found.Pnp1166.diag_lin
#print axioms Found.Pnp1166.e_cf
#print axioms Found.Pnp1166.e_cF
#print axioms Found.Pnp1166.e_sB
#print axioms Found.Pnp1166.e_full
#print axioms Found.Pnp1166.e_sx
#print axioms Found.Pnp1166.e_Ug
#print axioms Found.Pnp1166.e_U
#print axioms Found.Pnp1166.e_B
#print axioms Found.Pnp1166.lin3
#print axioms Found.Pnp1166.lin4
#print axioms Found.Pnp1166.lin_T
#print axioms Found.Pnp1166.lin_cf
#print axioms Found.Pnp1166.lin_F
#print axioms Found.Pnp1166.lin_M
#print axioms Found.Pnp1166.lin_Ful
#print axioms Found.Pnp1166.lin_Sx
#print axioms Found.Pnp1166.lin_U

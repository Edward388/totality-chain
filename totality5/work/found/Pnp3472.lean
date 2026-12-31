/-
  T330 piece 3472. found/Pnp3472 -- chain 3, step 18t-11h-20x(c5d-5d-3): the slot-list bound as a polynomial.
  Every size function behind Wsl (Pnp3470) is built from +, * and constants, so it has a companion polynomial term PE
  (Pnp3) whose value is the function: wBp, gBp, sBp, capBp, TCp, TpFp, BsFp, BpFp, cFp, MFp, WbFp, TBp, SBp, iBp, siBp.
  The only list argument, the period list in TC, enters through its length, given by a hypothesis (pe_TC). With the
  period list replicate s 0 (length s, len_repN) the polynomial WslP has value Wsl s at s (pe_Wsl), and Wsl is
  monotone (Wsl_mono, from Pnp3 pe_mono). This is the polynomial QW that cf_of_VB (Pnp3047) asks for.
    * n6, wBp, gBp, sBp, capBp, tMainp, TCp, TpFp, BsFp, BpFp, cFp, MFp, WbFp, TBp, SBp, iBp, siBp, Mup, WbUp, PMup,
      TWup, WslP, pe_TC, pe_TpF, pe_cF, pe_MF, pe_WbU, pe_Wsl, Wsl_mono.
  CIC dependence: none.
-/
import found.Pnp3470
namespace Found.Pnp3472
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp3470 (Wsl WbU PMu TWu Mu len_repN)
open Found.Pnp3443 (WbF cF MF BsF BpF TpF)
open Found.Pnp3402 (TC)
open Found.Pnp3450 (SB TB)
open Found.Pnp3464 (siB iB)
open Found.Pnp3383 (wB gB sB)
open Found.Pnp3428 (capB)

def n6 (B : PE) : PE := .add (.mul (.c 6) B) (.c 2)

def wBp (B : PE) : PE :=
  .add (.add (.add (.add (.add (.add (n6 B) (n6 B)) (.c 2)) (.c 8)) (.add (.add (.add (n6 B) (n6 B)) (.c 2)) (.c 8))) (.c 2)) (.c 8)

def gBp (G : PE) : PE :=
  .add (.add (.add (n6 G) (n6 G)) (.c 2)) (.add (.add (.add (n6 G) (n6 G)) (.c 2)) (n6 G))

def sBp (T G B k : PE) : PE :=
  .add (.add (.add (n6 T) (n6 T)) (.c 2))
    (.add (.add (.add (gBp G) (gBp G)) (.c 2)) (.add (.mul k (.add (.mul (.c 2) (wBp B)) (.c 2))) (.c 2)))

def capBp (T G B K Sc Kw D : PE) : PE :=
  .add (.add (.add (.add (.mul Sc (.add (.mul (.c 2) (sBp T G B K)) (.c 2))) (.c 2))
      (.add (.mul Sc (.add (.mul (.c 2) (sBp T G B K)) (.c 2))) (.c 2))) (.c 2))
    (.add (.add (.add (.add (.mul Kw (.add (.mul (.c 2) (wBp B)) (.c 2))) (.c 2))
      (.add (.mul Kw (.add (.mul (.c 2) (wBp B)) (.c 2))) (.c 2))) (.c 2)) (n6 D))

def tMainp (R h : PE) : PE := .mul (.add R (.c 1)) h

def TCp (D R L : PE) : PE := .add (.add (.mul (.add R (.c 1)) D) L) (.c 1)

def TpFp (D R L : PE) : PE := .add (TCp D R L) (tMainp R (.add D (.c 1)))

def BsFp (n A Z Mx : PE) : PE := .add (.add (.mul Z (.add A (.c 1))) n) Mx

def BpFp (n A Z Mx : PE) : PE := .add (.add (.mul Z (.add A (.c 1))) (BsFp n A Z Mx)) A

def cFp (G1 K A D Z n Mx R L : PE) : PE :=
  capBp (TpFp D R L) G1 (BpFp n A Z Mx) (.add (.add K (.c 1)) A)
    (.add (.add (.mul Z (.add A (.c 1))) (.mul Z (.add A (.c 1)))) (.add A (.c 1)))
    (.add (.add K (.c 1)) (.add K (.c 1))) (.add D (.c 1))

def MFp (G1 A D Z n Mx R P1 L : PE) : PE :=
  .add (.mul (.add R (.c 1)) (.add D (.c 1))) (.add (BpFp n A Z Mx) (.add G1 (.add (TpFp D R L) P1)))

def WbFp (nt c M Bs Ss : PE) : PE :=
  .add (.add (.mul (.add nt (.c 1)) (.add (.mul (.c 2) c) (.c 2))) (.c 2))
    (.add c (.add (.add (.mul (.c 3) (n6 M)) (.c 2))
      (.add (wBp M) (.add (n6 Ss) (.add (.add (.mul (.c 6) Bs) (.c 80)) (.c 8))))))

def TBp (M : PE) : PE := .add (.add (.add (n6 M) (n6 M)) (.c 2)) (n6 M)

def SBp (M K : PE) : PE :=
  .add (.add (.add (n6 M) (n6 M)) (.c 2))
    (.add (.add (.add (n6 M) (n6 M)) (.c 2)) (.add (.mul K (.add (.mul (.c 2) (TBp M)) (.c 2))) (.c 2)))

def iBp (B : PE) : PE := .add (.add (.add (n6 B) (n6 B)) (.c 2)) (.c 8)

def siBp (T G B k : PE) : PE :=
  .add (.add (.add (n6 T) (n6 T)) (.c 2))
    (.add (.add (.add (gBp G) (gBp G)) (.c 2)) (.add (.mul k (.add (.mul (.c 2) (iBp B)) (.c 2))) (.c 2)))

def Mup : PE := .add .x (.add .x (.mul .x (.add .x (.c 1))))

def WbUp : PE :=
  WbFp .x (cFp .x .x .x .x .x .x .x .x .x) (MFp .x .x .x .x .x .x .x .x .x) (BsFp .x .x .x .x) (.mul .x (.add .x (.c 1)))

def PMup : PE := .add (.add (.add (n6 Mup) (n6 Mup)) (.c 2)) (.c 8)

def TWup : PE :=
  .add (.mul (.add .x (.mul .x (.add .x (.c 1))))
    (.add (.mul (.c 2) (siBp (.add (.add (.mul (.add .x (.c 1)) .x) .x) (.c 1)) .x Mup .x)) (.c 2))) (.c 2)

/-- **the polynomial of the slot-list bound.** -/
def WslP : PE := .add WbUp (.add .x (.add (n6 .x) (.add (SBp .x .x) (.add PMup (.add TWup (.c 14))))))

theorem pe_TC (D R L : PE) (v : Nat) (ps : List Nat) (hL : pe L v = ps.length) :
    pe (TCp D R L) v = TC (pe D v) (pe R v) ps := by
  show (pe R v + 1) * pe D v + pe L v + 1 = _
  rw [hL]; rfl

theorem pe_TpF (D R L : PE) (v : Nat) (ps : List Nat) (hL : pe L v = ps.length) :
    pe (TpFp D R L) v = TpF (pe D v) (pe R v) ps := by
  show pe (TCp D R L) v + pe (tMainp R (.add D (.c 1))) v = _
  rw [pe_TC D R L v ps hL]; rfl

theorem pe_cF (G1 K A D Z n Mx R L : PE) (v : Nat) (ps : List Nat) (hL : pe L v = ps.length) :
    pe (cFp G1 K A D Z n Mx R L) v = cF (pe G1 v) (pe K v) (pe A v) (pe D v) (pe Z v) (pe n v) (pe Mx v) (pe R v) ps := by
  show capB (pe (TpFp D R L) v) (pe G1 v) (pe (BpFp n A Z Mx) v) (pe K v + 1 + pe A v)
    (pe Z v * (pe A v + 1) + pe Z v * (pe A v + 1) + (pe A v + 1)) ((pe K v + 1) + (pe K v + 1)) (pe D v + 1) = _
  rw [pe_TpF D R L v ps hL]; rfl

theorem pe_MF (G1 A D Z n Mx R P1 L : PE) (v : Nat) (ps : List Nat) (hL : pe L v = ps.length) :
    pe (MFp G1 A D Z n Mx R P1 L) v = MF (pe G1 v) (pe A v) (pe D v) (pe Z v) (pe n v) (pe Mx v) (pe R v) (pe P1 v) ps := by
  show (pe R v + 1) * (pe D v + 1) + (pe (BpFp n A Z Mx) v + (pe G1 v + (pe (TpFp D R L) v + pe P1 v))) = _
  rw [pe_TpF D R L v ps hL]; rfl

theorem pe_WbU (s : Nat) : pe WbUp s = WbU s := by
  have hL : pe PE.x s = (List.replicate s (0 : Nat)).length := (len_repN s).symm
  show WbF s (pe (cFp .x .x .x .x .x .x .x .x .x) s) (pe (MFp .x .x .x .x .x .x .x .x .x) s) (pe (BsFp .x .x .x .x) s)
    (s * (s + 1)) = _
  rw [pe_cF .x .x .x .x .x .x .x .x .x s _ hL, pe_MF .x .x .x .x .x .x .x .x .x s _ hL]; rfl

/-- **the polynomial WslP has value Wsl s.** -/
theorem pe_Wsl (s : Nat) : pe WslP s = Wsl s := by
  show pe WbUp s + (s + ((6 * s + 2) + (pe (SBp .x .x) s + (pe PMup s + (pe TWup s + 14))))) = _
  rw [pe_WbU]; rfl

theorem Wsl_mono (a b : Nat) (h : a <= b) : Wsl a <= Wsl b := by
  rw [← pe_Wsl a, ← pe_Wsl b]; exact Found.Pnp3.pe_mono a b h WslP

end Found.Pnp3472

#print axioms Found.Pnp3472.pe_TC
#print axioms Found.Pnp3472.pe_TpF
#print axioms Found.Pnp3472.pe_cF
#print axioms Found.Pnp3472.pe_MF
#print axioms Found.Pnp3472.pe_WbU
#print axioms Found.Pnp3472.pe_Wsl
#print axioms Found.Pnp3472.Wsl_mono

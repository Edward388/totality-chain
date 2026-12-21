/-
  T330 piece 2161. found/Pnp2161 -- the front test from the empty state (route (a)-2, concrete checker H10
  step (v), part (E6) F6c). FrontAt is the layout of the whole front test: the supplies (SetupAt, Pnp2155),
  the head dispatcher with the three branches (Pnp2159), and on the accepting exit the clearing of the
  registers 1 .. 35 (ClrsAt, Pnp880). front_all: from oF with every register empty, if the front value of
  chkT on the test name z2 (read at position 0 of string k2) is true, the run reaches oH with every
  register empty (IRuns form, as sound_accF6 asks), and if it is false the run reaches the rejecting pc.

  sup_hs, irun_at, FrontAt, front_all.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2160

namespace Found.Pnp2161

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV irun)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp1305 (nb_gt)
open Found.Pnp1430 (fN)
open Found.Pnp2108 (ZT chkT)
open Found.Pnp2114 (DecBAt Pos)
open Found.Pnp2116 (HeadAt)
open Found.Pnp2118 (dZ3)
open Found.Pnp2123 (tB LtCpAt)
open Found.Pnp2130 (LckSelAt)
open Found.Pnp2132 (ScanAt)
open Found.Pnp2144 (OBAt)
open Found.Pnp2146 (IncAt)
open Found.Pnp2152 (HdrBrAt)
open Found.Pnp2155 (SetupAt SupS setup_run)
open Found.Pnp2156 (HS Out0)
open Found.Pnp2159 (front_plug)
open Found.Pnp880 (ClrsAt clrs_run)

theorem sup_hs (W s N nJ : Nat) (pj : List Bool) (y : Nat -> List Bool) (h : SupS W s N nJ pj y) : HS W s N nJ pj y :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    fun i a b c d e f g _ => h.2.2.2.2.2.2.2 i a b c d e f g⟩

/-- A run in IRuns form gives the configuration equation at its end pc. -/
theorem irun_at (xs : List (List Bool)) (q : List IIns) (n o e : Nat) (x y : Nat -> List Bool) (R : IRuns xs q n o x e y) :
    Exists fun z : Nat -> List Bool => irun xs q n (Cfg.mk o x) = Cfg.mk e z := by
  refine ⟨(irun xs q n (Cfg.mk o x)).regs, ?_⟩
  have p := R.1
  revert p
  cases irun xs q n (Cfg.mk o x) with
  | mk pc rg =>
    intro p
    show Cfg.mk pc rg = Cfg.mk e rg
    rw [show pc = e from p]

structure FrontAt (q : List IIns) (oF k k2 oH Rej K s W N : Nat) (psK Ps Wps : Nat -> List Bool) (ps pj : List Bool) where
  o1 : Nat
  o2 : Nat
  o3 : Nat
  o4 : Nat
  o5 : Nat
  o6 : Nat
  o7 : Nat
  oD : Nat
  su : SetupAt q oF o1 o2 o3 o4 o5 o6 o7 oD k W s N pj
  oHb : Nat
  oL : Nat
  oCo : Nat
  Acc : Nat
  hd : HeadAt q oD k2 15 16 oHb oL oCo
  h1 : Nat
  hb : HdrBrAt q oHb k 10 8 7 3 1 K s W h1 Acc Rej psK Ps ps pj
  Tr : Nat -> Nat
  Te : Nat -> Nat -> Nat
  lk : LckSelAt q oL k k2 15 1 3 10 17 18 19 20 21 22 23 24 K Acc Rej psK Wps Tr Te
  c1 : Nat
  c2 : Nat
  oB : Nat
  oC : Nat
  a : Nat -> Nat -> Nat
  cd : DecBAt q oCo k2 15 27 12 c1
  cl : LtCpAt q c1 27 5 11 14 12 c2 Acc
  cs : ScanAt q c2 k2 4 15 28 34 oB oC Rej
  iS : Nat
  b1 : Nat
  b2 : Nat
  bB : Nat
  bC : Nat
  bE : Nat
  bO : Nat
  d1 : Nat
  d2 : Nat
  d3 : Nat
  d4 : Nat
  ob : OBAt q oB k k2 1 2 10 8 25 26 6 7 18 23 27 28 15 4 29 K iS Acc a Wps
  ic : IncAt q iS k2 15 4 29 28 10 oC Acc b1 b2 bB bC bE bO d1 d2 d3 d4
  cr : ClrsAt q Acc (fun m => m + 1) 35
  eH : oH = Acc + 35

theorem front_all (xs : List (List Bool)) (q : List IIns) (oF k k2 oH Rej K s W N : Nat) (psK Ps Wps : Nat -> List Bool)
    (ps pj : List Bool) (he : FrontAt q oF k k2 oH Rej K s W N psK Ps Wps ps pj)
    (L : Nat) (hL : forall r e, (Wps (2 * r + e)).length <= L) (z2 : List Bool) (hP : Pos xs k2 0 z2) :
    (chkT xs k psK Ps Wps ps pj s W K N (binV (fN xs k 0 W 0)) (dZ3 (N + 3) z2) = true ->
      Exists fun n => IRuns xs q n oF (fun _ => []) oH (fun _ => [])) /\
    (chkT xs k psK Ps Wps ps pj s W K N (binV (fN xs k 0 W 0)) (dZ3 (N + 3) z2) = false ->
      Exists fun n => Exists fun y : Nat -> List Bool => irun xs q n (Cfg.mk oF (fun _ => [])) = Cfg.mk Rej y) := by
  obtain ⟨N0, y0, R0, S0⟩ := setup_run xs q oF he.o1 he.o2 he.o3 he.o4 he.o5 he.o6 he.o7 he.oD k W s N pj he.su
  have p0 : y0 15 = [] := S0.2.2.2.2.2.2.2 15 rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨N1, y1, R1, P1⟩ := front_plug xs q he.oD k k2 he.oHb he.oL he.oCo K he.Acc Rej psK Ps Wps ps pj s W N
    (binV (fN xs k 0 W 0)) he.hd he.h1 he.hb he.Tr he.Te he.lk he.c1 he.c2 he.oB he.oC he.a he.cd he.cl he.cs he.iS
    he.b1 he.b2 he.bB he.bC he.bE he.bO he.d1 he.d2 he.d3 he.d4 he.ob he.ic L hL y0 (sup_hs _ _ _ _ _ _ S0) [] p0 z2 hP
  have R01 := iruns_seq xs q _ _ _ _ _ _ _ _ R0 R1
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · rw [hc] at R01
    have O := P1 hc
    obtain ⟨N2, y2, R2, c2, k2'⟩ := clrs_run xs q 35 he.Acc (fun m => m + 1) y1 he.cr
      (fun m m' _ _ h => nb_gt (m + 1) (m' + 1) (Nat.succ_lt_succ h))
    rw [<- he.eH] at R2
    have all : forall i, y2 i = [] := fun i => by
      cases i with
      | zero => rw [k2' 0 (fun m _ => rfl)]; exact O 0 (Or.inl rfl)
      | succ j =>
        cases Found.Pnp2092.lt_or_ge' j 35 with
        | inl h => exact c2 j h
        | inr h =>
          have g : 36 <= j + 1 := Nat.succ_le_succ h
          rw [k2' (j + 1) (fun m hm => nb_gt (j + 1) (m + 1) (Nat.lt_of_lt_of_le (Nat.succ_lt_succ hm) g))]
          exact O (j + 1) (Or.inr g)
    have R := iruns_seq xs q _ _ _ _ _ _ _ _ R01 R2
    exact ⟨_, R.1, fun i => (R.2 i).trans (all i)⟩
  · rw [hc] at R01
    exact ⟨_, irun_at xs q _ oF Rej _ y1 R01⟩

end Found.Pnp2161

#print axioms Found.Pnp2161.sup_hs
#print axioms Found.Pnp2161.irun_at
#print axioms Found.Pnp2161.front_all

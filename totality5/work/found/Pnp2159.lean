/-
  T330 piece 2159. found/Pnp2159 -- the whole front test with the front registers (route (a)-2, concrete
  checker H10 step (v), part (E6) F6b). front_plug joins the head dispatcher (HeadAt, Pnp2116) with the three
  branches of Pnp2156 - Pnp2158 on the front registers (position 15, head 16): from a branch entry state
  (HS) whose position register points at the test name z2, the run ends at tB of chkT on dZ3 (N + 3) z2,
  and on Acc in a state where every register outside 1 .. 35 is empty. hs_keep: the dispatcher keeps the
  branch entry state.

  hs_keep, front_plug.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2158

namespace Found.Pnp2159

set_option autoImplicit false

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL Keep)
open Found.Pnp2108 (ZT chkT)
open Found.Pnp2114 (DecBAt Pos)
open Found.Pnp2116 (HeadAt head_hdr head_two)
open Found.Pnp2118 (dZ3)
open Found.Pnp2123 (tB LtCpAt)
open Found.Pnp2125 (split)
open Found.Pnp2130 (LckSelAt)
open Found.Pnp2132 (ScanAt)
open Found.Pnp2144 (OBAt)
open Found.Pnp2146 (IncAt)
open Found.Pnp2152 (HdrBrAt)
open Found.Pnp2154 (chk_front)
open Found.Pnp2156 (HS Out0 hdr_plug)
open Found.Pnp2157 (lck_plug)
open Found.Pnp2158 (cone_plug)

theorem hs_keep (W s N nJ : Nat) (pj : List Bool) (x y : Nat -> List Bool) (hx : HS W s N nJ pj x)
    (hk : Keep 15 16 x y) (ht : y 16 = []) : HS W s N nJ pj y := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, ae⟩ := hx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hk 1 rfl rfl]; exact a1
  · rw [hk 2 rfl rfl]; exact a2
  · rw [hk 3 rfl rfl]; exact a3
  · rw [hk 4 rfl rfl]; exact a4
  · rw [hk 5 rfl rfl]; exact a5
  · rw [hk 6 rfl rfl]; exact a6
  · rw [hk 7 rfl rfl]; exact a7
  · intro i c1 c2 c3 c4 c5 c6 c7 c15
    refine split i 16 (fun e => by rw [e]; exact ht) (fun d16 => ?_)
    rw [hk i c15 d16]
    exact ae i c1 c2 c3 c4 c5 c6 c7 c15

theorem front_plug (xs : List (List Bool)) (q : List IIns) (o k k2 oH oL oCo K Acc Rej : Nat)
    (psK Ps Wps : Nat -> List Bool) (ps pj : List Bool) (s W N nJ : Nat)
    (hH : HeadAt q o k2 15 16 oH oL oCo)
    (o1 : Nat) (eH : HdrBrAt q oH k 10 8 7 3 1 K s W o1 Acc Rej psK Ps ps pj)
    (Tr : Nat -> Nat) (Te : Nat -> Nat -> Nat) (eL : LckSelAt q oL k k2 15 1 3 10 17 18 19 20 21 22 23 24 K Acc Rej psK Wps Tr Te)
    (c1 c2 oB oC : Nat) (a : Nat -> Nat -> Nat)
    (hd : DecBAt q oCo k2 15 27 12 c1) (hl : LtCpAt q c1 27 5 11 14 12 c2 Acc) (hs : ScanAt q c2 k2 4 15 28 34 oB oC Rej)
    (iS b1 b2 bB bC bE bO d1 d2 d3 d4 : Nat) (hob : OBAt q oB k k2 1 2 10 8 25 26 6 7 18 23 27 28 15 4 29 K iS Acc a Wps)
    (hin : IncAt q iS k2 15 4 29 28 10 oC Acc b1 b2 bB bC bE bO d1 d2 d3 d4)
    (L : Nat) (hL : forall r e, (Wps (2 * r + e)).length <= L)
    (x : Nat -> List Bool) (hx : HS W s N nJ pj x) (l : List Bool) (hp : x 15 = l) (z2 : List Bool)
    (hP : Pos xs k2 (binV l) z2) :
    Exists fun Nn => Exists fun y => IRuns xs q Nn o x (tB (chkT xs k psK Ps Wps ps pj s W K N nJ (dZ3 (N + 3) z2)) Acc Rej) y /\
      (chkT xs k psK Ps Wps ps pj s W K N nJ (dZ3 (N + 3) z2) = true -> Out0 y) := by
  have ht : x 16 = [] := hx.2.2.2.2.2.2.2 16 rfl rfl rfl rfl rfl rfl rfl rfl
  rw [chk_front xs k psK Ps Wps ps pj s W K N nJ (N + 3) z2]
  have hdr : (z2 = [] \/ (Exists fun z => z2 = false :: z) \/ z2 = [true]) ->
      Exists fun Nn => Exists fun y => IRuns xs q Nn o x (tB (chkT xs k psK Ps Wps ps pj s W K N nJ ZT.hdr) Acc Rej) y /\
        (chkT xs k psK Ps Wps ps pj s W K N nJ ZT.hdr = true -> Out0 y) := by
    intro hz
    obtain ⟨N1, y1, _, R1, t1, k1⟩ := head_hdr xs q o k2 15 16 oH oL oCo hH rfl (l.length + 2) z2 x l hp ht hP (Nat.le_refl _) hz
    obtain ⟨N2, y2, R2, P2⟩ := hdr_plug xs q oH K s W o1 Acc Rej psK Ps Wps ps pj k eH N nJ y1 (hs_keep W s N nJ pj x y1 hx k1 t1)
    exact ⟨N1 + N2, y2, iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2, P2⟩
  cases z2 with
  | nil => exact hdr (Or.inl rfl)
  | cons b z =>
    cases b with
    | false => exact hdr (Or.inr (Or.inl ⟨z, rfl⟩))
    | true =>
      cases z with
      | nil => exact hdr (Or.inr (Or.inr rfl))
      | cons c z =>
        obtain ⟨N1, y1, _, R1, p1, P1, _, t1, k1⟩ := head_two xs q o k2 15 16 oH oL oCo hH rfl (l.length + 2) c z x l hp ht hP (Nat.le_refl _)
        have hy1 := hs_keep W s N nJ pj x y1 hx k1 t1
        cases c with
        | false =>
          obtain ⟨N2, y2, R2, P2⟩ := lck_plug xs q oL k k2 K Acc Rej psK Ps Wps ps pj Tr Te eL s W N nJ (N + 3) _ z _ y1 hy1 p1 P1 (Nat.le_refl _)
          exact ⟨N1 + N2, y2, iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2, P2⟩
        | true =>
          obtain ⟨N2, y2, R2, P2⟩ := cone_plug xs q oCo c1 c2 k k2 K oB oC Acc Rej a psK Ps Wps ps pj hd hl hs iS b1 b2 bB bC bE bO
            d1 d2 d3 d4 hob hin s W N nJ _ L hL z _ y1 hy1 p1 P1 (Nat.le_refl _)
          exact ⟨N1 + N2, y2, iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2, P2⟩

end Found.Pnp2159

#print axioms Found.Pnp2159.hs_keep
#print axioms Found.Pnp2159.front_plug

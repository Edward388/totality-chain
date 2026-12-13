/-
  T330 piece 1427. found/Pnp1427 -- the window record check with its work area emptied (route (a)-2,
  step (viii), PNP_MAP note 91 progress 85): after an accepted window record check (Pnp1424, ending at
  Y) the 47 registers R + 16 .. R + 62 of the window check on B = R + 16 are emptied by the loop of
  Pnp880, so the registers are ready for the next record: WinRecCAt is WinRecAt followed by ClrsAt at Y.
  winrecC_run: the run ends at the no label when a claim entry is refused or the window check fails,
  and otherwise at Y + 47 with R + 1 .. R + 15 and the field group as in WinOut, the field position
  moved by 8 W, R + 16 .. R + 62 empty and every register below R or from R + 68 on kept).

  WinRecCAt, wTgC, WinOutC; mid_lt, split16, tgS, winrecC_run.
    * WinRecCAt, WinOutC; winrecC_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1424
import found.Pnp880

namespace Found.Pnp1427

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1357 (fixC fldC)
open Found.Pnp1410 (winZ)
open Found.Pnp1422 (tg2)
open Found.Pnp1424 (WinRecAt WinOut wTg winrec_run fW)
open Found.Pnp880 (ClrsAt clrs_run)

structure WinRecCAt (q : List IIns) (o k R e1 e2 Y Nn : Nat) (ps0 ps1 ps2 c0 c1 h : List Bool) : Prop where
  w : WinRecAt q o k R e1 e2 Y Nn ps0 ps1 ps2 c0 c1 h
  c : ClrsAt q Y (fun m => R + 16 + m) 47

/-- The end of the cleaned window record check. -/
def wTgC (xs : List (List Bool)) (k Y Nn s W : Nat) (p l : List Bool) (ps0 ps1 ps2 c0 c1 h : List Bool) : Nat :=
  wTg xs k (Y + 47) Nn s W p l ps0 ps1 ps2 c0 c1 h

/-- The work registers after an accepted and cleaned window record check. -/
structure WinOutC (R W s : Nat) (p l : List Bool) (x y : Nat -> List Bool) : Prop where
  o : WinOut R W s p l x y
  e : forall c, Nat.ble 16 c = true -> Nat.ble (c + 1) 63 = true -> y (R + c) = []

theorem mid_lt (R c m : Nat) (h : c < 16 \/ 63 <= c) (hm : m < 47) : Nat.beq (R + c) (R + 16 + m) = false := by
  cases h with
  | inl u => exact Found.Pnp1305.nb_lt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left u R) (Nat.le_add_right _ m))
  | inr u =>
    have v : R + 16 + m < R + c := by
      rw [Nat.add_assoc]; exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hm 16) u) R
    exact Found.Pnp1305.nb_gt _ _ v

theorem split16 (c : Nat) (h : 16 <= c) : Exists fun m => c = 16 + m := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    obtain ⟨m, hm⟩ := ih
    exact ⟨m + 1, by rw [hm]; rfl⟩

theorem tgS (b : Bool) (Y Z Nn : Nat) (o0 o1 : Option (List Bool)) :
    (tg2 (Found.Pnp70.bsel b Y Nn) Nn o0 o1 = Nn /\ tg2 (Found.Pnp70.bsel b Z Nn) Nn o0 o1 = Nn) \/
    (tg2 (Found.Pnp70.bsel b Y Nn) Nn o0 o1 = Y /\ tg2 (Found.Pnp70.bsel b Z Nn) Nn o0 o1 = Z /\
      (Exists fun f0 => o0 = some f0) /\ (Exists fun f1 => o1 = some f1)) := by
  cases o0 with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some f0 =>
    cases o1 with
    | none => exact Or.inl ⟨rfl, rfl⟩
    | some f1 =>
      cases b with
      | false => exact Or.inl ⟨rfl, rfl⟩
      | true => exact Or.inr ⟨rfl, rfl, ⟨f0, rfl⟩, ⟨f1, rfl⟩⟩

theorem winrecC_run (xs : List (List Bool)) (q : List IIns) (o k R e1 e2 Y Nn : Nat) (ps0 ps1 ps2 c0 c1 h : List Bool)
    (he : WinRecCAt q o k R e1 e2 Y Nn ps0 ps1 ps2 c0 c1 h) (hYN : Nat.beq (Y + 47) Nn = false) (s W : Nat) (p l : List Bool)
    (x : Nat -> List Bool)
    (g1 : x (R + 1) = []) (g2 : x (R + 2) = []) (g3 : x (R + 3) = []) (g4 : x (R + 4) = [])
    (h5 : x (R + 5) = onesL W) (h6 : x (R + 6) = p) (h7 : x (R + 7) = []) (h8 : x (R + 8) = [])
    (h9 : x (R + 9) = []) (h10 : x (R + 10) = []) (h11 : x (R + 11) = []) (h12 : x (R + 12) = onesL s)
    (h13 : x (R + 13) = []) (h14 : x (R + 14) = []) (h15 : x (R + 15) = [])
    (hB : forall c, Nat.ble 16 c = true -> Nat.ble (c + 1) 63 = true -> x (R + c) = [])
    (f0 : x (R + 63 + 0) = onesL W) (f1 : x (R + 63 + 1) = []) (f2 : x (R + 63 + 2) = []) (f3 : x (R + 63 + 3) = l)
    (f4 : x (R + 63 + 4) = []) :
    Exists fun N => Exists fun y => IRuns xs q N o x (wTgC xs k Y Nn s W p l ps0 ps1 ps2 c0 c1 h) y /\
      (wTgC xs k Y Nn s W p l ps0 ps1 ps2 c0 c1 h = Y + 47 -> WinOutC R W s p l x y) := by
  obtain ⟨N1, y1, R1, O1⟩ := winrec_run xs q o k R e1 e2 Y Nn ps0 ps1 ps2 c0 c1 h he.w s W p l x
    g1 g2 g3 g4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 hB f0 f1 f2 f3 f4
  unfold wTgC
  unfold wTg at R1 |-
  cases tgS (winZ (rdL xs k (binV (rA c0 p)) W []) (fW xs k l W 4) (rdL xs k (binV (rA c1 p)) W []) (fW xs k l W 5)
      (rdL xs k (binV (rA ps0 p)) s []) (rdL xs k (binV (rA ps1 p)) W [])
      (rdL xs k (binV (rA h (fldC (fixC (rdL xs k (binV (rA c0 p)) W []))))) W [])
      (rdL xs k (binV (rA h (fldC (fixC (rdL xs k (binV (rA c1 p)) W []))))) W [])
      (fW xs k l W 0) (fW xs k l W 2) (fW xs k l W 1) (fW xs k l W 3) (fW xs k l W 6) (fW xs k l W 7)
      (rdL xs k (binV (rA ps2 p)) W [])) Y (Y + 47) Nn
      (fixC (rdL xs k (binV (rA c0 p)) W [])) (fixC (rdL xs k (binV (rA c1 p)) W [])) with
  | inl t =>
    rw [t.1] at R1
    rw [t.2]
    refine ⟨N1, y1, R1, fun h' => ?_⟩
    rw [h'] at hYN
    rw [Found.Pnp20.beq_refl' (Y + 47)] at hYN
    exact Bool.noConfusion hYN
  | inr t =>
    obtain ⟨t1, t2, ⟨g0', hg0⟩, ⟨g1', hg1⟩⟩ := t
    rw [t1] at R1
    rw [t2]
    have Wo := O1 g0' g1' hg0 hg1
    obtain ⟨N2, y2, R2, ce, ck⟩ := clrs_run xs q 47 Y (fun m => R + 16 + m) y1 he.c
      (fun m m' _ _ hm => Found.Pnp1305.nb_gt _ _ (Nat.add_lt_add_left hm _))
    have KI : forall c, (c < 16 \/ 63 <= c) -> y2 (R + c) = y1 (R + c) := fun c hc =>
      ck _ (fun m hm => mid_lt R c m hc hm)
    have KO : forall i, (i < R \/ R + 68 <= i) -> y2 i = y1 i := fun i hi => ck _ (fun m hm => by
      cases hi with
      | inl u => exact Found.Pnp1305.nb_lt _ _ (Nat.lt_of_lt_of_le u (Nat.le_trans (Nat.le_add_right R 16) (Nat.le_add_right _ m)))
      | inr u =>
        have v : R + 16 + m < i := by
          rw [Nat.add_assoc]
          exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hm 16) (Nat.le_of_ble_eq_true rfl : 63 <= 68)) R) u
        exact Found.Pnp1305.nb_gt _ _ v)
    have L16 : forall c, Nat.ble (c + 1) 16 = true -> (c < 16 \/ 63 <= c) := fun c hc => Or.inl (Nat.le_of_ble_eq_true hc)
    have G : forall j, y2 (R + 63 + j) = y1 (R + 63 + j) := fun j => by
      rw [Nat.add_assoc]; exact KI (63 + j) (Or.inr (Nat.le_add_right 63 j))
    refine ⟨_, y2, iruns_seq xs q _ _ _ _ _ _ _ _ R1 R2, fun _ => ?_⟩
    exact {
      o := {
        lo := fun c a b d e f => by rw [KI c (L16 c b)]; exact Wo.lo c a b d e f
        s5 := by rw [KI 5 (L16 5 rfl)]; exact Wo.s5
        s6 := by rw [KI 6 (L16 6 rfl)]; exact Wo.s6
        s12 := by rw [KI 12 (L16 12 rfl)]; exact Wo.s12
        g0 := (G 0).trans Wo.g0
        g1 := (G 1).trans Wo.g1
        g2 := (G 2).trans Wo.g2
        g3 := by rw [G 3]; exact Wo.g3
        g4 := (G 4).trans Wo.g4
        fr := fun i hi => (KO i hi).trans (Wo.fr i hi) }
      e := fun c a b => by
        obtain ⟨m, hm⟩ := split16 c (Nat.le_of_ble_eq_true a)
        have u : m + 1 + 16 <= 47 + 16 := by
          rw [Nat.add_comm (m + 1) 16, Nat.add_comm 47 16, <- Nat.add_assoc, <- hm]; exact Nat.le_of_ble_eq_true b
        rw [hm, <- Nat.add_assoc]
        exact ce m (Found.Owf117.cancel_r (m + 1) 47 16 u) }

end Found.Pnp1427

#print axioms Found.Pnp1427.mid_lt
#print axioms Found.Pnp1427.split16
#print axioms Found.Pnp1427.tgS
#print axioms Found.Pnp1427.winrecC_run

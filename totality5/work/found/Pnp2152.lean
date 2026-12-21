/-
  T330 piece 2152. found/Pnp2152 -- the header branch of the front test (route (a)-2, concrete checker H10
  step (v), part (E6) F3). The header value of chkT (Pnp2108) is hdrB && (0 < nJ && allF (jE xs k (binV
  pj) W 0)). HdrBrAt runs the zero list of hdrL (Pnp2150, Pnp2151), then pops the supply Nj = onesL nJ
  (empty fails) and pushes the bit back, then one more zero field at the address binV pj (ZFAt, Pnp2149).
  hdr_br_run: the run ends at Acc exactly when the header value is true, at Rej otherwise, within the
  stated steps, and on Acc every register is as it was. sup_hdr and dis_hdr give the supply and
  distinctness facts of the list from those of the two supplies.

  sup_app, dis_app, sup_hdr, dis_hdr, HdrBrAt, hdr_br_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2151

namespace Found.Pnp2152

set_option autoImplicit false

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns binV inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_push irun1_pop_nil irun1_pop_cons)
open Found.Pnp779 (onesL)
open Found.Pnp1289 (rdL hcd')
open Found.Pnp1294 (rA)
open Found.Pnp1354 (allF)
open Found.Pnp1385 (bitsW)
open Found.Pnp2104 (hdrB)
open Found.Pnp2123 (tB)
open Found.Pnp2125 (split)
open Found.Pnp2149 (ZFAt zfB zf_run)
open Found.Pnp2150 (ZIt allZ ZListAt SupOk DisOk zlB sup_congr zl_run)
open Found.Pnp2151 (aB aB_spec rowL hdrLs hdrL hdr_eq)

theorem sup_app (x : Nat -> List Bool) : forall a b : List ZIt, SupOk x a -> SupOk x b -> SupOk x (a ++ b)
  | [], _, _, hb => hb
  | _ :: a, b, ha, hb => ⟨ha.1, sup_app x a b ha.2 hb⟩

theorem dis_app (G D : Nat) : forall a b : List ZIt, DisOk G D a -> DisOk G D b -> DisOk G D (a ++ b)
  | [], _, _, hb => hb
  | _ :: a, b, ha, hb => ⟨ha.1, dis_app G D a b ha.2 hb⟩

theorem sup_hdr (x : Nat -> List Bool) (psK Ps : Nat -> List Bool) (ps : List Bool) (s W Ss Sw : Nat)
    (hs : x Ss = onesL s) (hw : x Sw = onesL W) : forall K, SupOk x (hdrL psK Ps ps s W Ss Sw K) := by
  have row : forall r, SupOk x (rowL psK Ps s W Ss Sw r) := fun _ => ⟨hs, hw, hw, hs, hw, hw, hw, hw, trivial⟩
  have ls : forall K, SupOk x (hdrLs psK Ps s W Ss Sw K) := by
    intro K
    induction K with
    | zero => exact trivial
    | succ K ih => exact sup_app x _ _ ih (row K)
  intro K
  exact sup_app x _ _ (ls K) ⟨hw, hw, trivial⟩

theorem dis_hdr (G D : Nat) (psK Ps : Nat -> List Bool) (ps : List Bool) (s W Ss Sw : Nat)
    (ds : Nat.beq Ss D = false /\ forall j, 1 <= j -> j <= 4 -> Nat.beq Ss (G + j) = false)
    (dw : Nat.beq Sw D = false /\ forall j, 1 <= j -> j <= 4 -> Nat.beq Sw (G + j) = false) :
    forall K, DisOk G D (hdrL psK Ps ps s W Ss Sw K) := by
  have row : forall r, DisOk G D (rowL psK Ps s W Ss Sw r) := fun _ => ⟨ds, dw, dw, ds, dw, dw, dw, dw, trivial⟩
  have ls : forall K, DisOk G D (hdrLs psK Ps s W Ss Sw K) := by
    intro K
    induction K with
    | zero => exact trivial
    | succ K ih => exact dis_app G D _ _ ih (row K)
  intro K
  exact dis_app G D _ _ (ls K) ⟨dw, dw, trivial⟩

/-- The header branch: from o, exits Acc and Rej. -/
structure HdrBrAt (q : List IIns) (o k G D Nj Ss Sw K s W o1 Acc Rej : Nat) (psK Ps : Nat -> List Bool) (ps pj : List Bool) : Prop where
  zl : ZListAt q k G D o1 Rej (hdrL psK Ps ps s W Ss Sw K) o
  p1 : inthI q o1 = some (.base (.pop Nj Rej Rej (o1 + 1)))
  p2 : inthI q (o1 + 1) = some (.base (.push Nj true))
  zj : ZFAt q (o1 + 2) k Sw G D (aB (binV pj + 0 * W)) Acc Rej

theorem hdr_br_run (xs : List (List Bool)) (q : List IIns) (o k G D Nj Ss Sw K s W o1 Acc Rej : Nat)
    (psK Ps : Nat -> List Bool) (ps pj : List Bool) (he : HdrBrAt q o k G D Nj Ss Sw K s W o1 Acc Rej psK Ps ps pj)
    (hD : forall j, 1 <= j -> j <= 4 -> Nat.beq D (G + j) = false)
    (ds : Nat.beq Ss D = false /\ forall j, 1 <= j -> j <= 4 -> Nat.beq Ss (G + j) = false)
    (dw : Nat.beq Sw D = false /\ forall j, 1 <= j -> j <= 4 -> Nat.beq Sw (G + j) = false)
    (nJ : Nat) (x : Nat -> List Bool) (hs : x Ss = onesL s) (hw : x Sw = onesL W) (hN : x Nj = onesL nJ)
    (h1 : x (G + 1) = []) (h2 : x (G + 2) = []) (h3 : x (G + 3) = []) (h4 : x (G + 4) = []) (h0 : x D = []) :
    Exists fun N => Exists fun y => N <= zlB (hdrL psK Ps ps s W Ss Sw K) + (2 + zfB (aB (binV pj + 0 * W)).length W) /\
      IRuns xs q N o x (tB (hdrB xs k psK Ps ps s W K && (Found.Pnp2098.ltB 0 nJ &&
        allF (Found.Pnp1446.jE xs k (binV pj) W 0))) Acc Rej) y /\
      ((hdrB xs k psK Ps ps s W K && (Found.Pnp2098.ltB 0 nJ && allF (Found.Pnp1446.jE xs k (binV pj) W 0))) = true ->
        forall i, y i = x i) := by
  have l1 : 1 <= 1 := Nat.le_refl 1
  have l2 : 1 <= 2 := Nat.le_of_ble_eq_true rfl
  have l3 : 1 <= 3 := Nat.le_of_ble_eq_true rfl
  have l4 : 1 <= 4 := Nat.le_of_ble_eq_true rfl
  have u2 : 2 <= 4 := Nat.le_of_ble_eq_true rfl
  have u3 : 3 <= 4 := Nat.le_of_ble_eq_true rfl
  have u4 : 4 <= 4 := Nat.le_refl 4
  rw [hdr_eq xs k psK Ps ps s W Ss Sw K]
  obtain ⟨N1, y1, b1, R1, e1⟩ := zl_run xs q k G D o1 Rej hD (hdrL psK Ps ps s W Ss Sw K) o x he.zl
    (sup_hdr x psK Ps ps s W Ss Sw hs hw K) (dis_hdr G D psK Ps ps s W Ss Sw ds dw K) h1 h2 h3 h4 h0
  have bd : forall N2, N2 <= 2 + zfB (aB (binV pj + 0 * W)).length W ->
      N1 + N2 <= zlB (hdrL psK Ps ps s W Ss Sw K) + (2 + zfB (aB (binV pj + 0 * W)).length W) :=
    fun _ h => Nat.add_le_add b1 h
  cases cz : allZ xs k (hdrL psK Ps ps s W Ss Sw K) with
  | false =>
    rw [cz] at R1
    exact ⟨N1 + 0, y1, bd 0 (Nat.zero_le _), R1, fun h => Bool.noConfusion h⟩
  | true =>
    rw [cz] at R1
    have f1 := e1 cz
    cases nJ with
    | zero =>
      have s2 := irun1_pop_nil xs q o1 Nj Rej Rej (o1 + 1) he.p1 y1 (by rw [f1]; exact hN)
      exact ⟨N1 + 1, y1, bd 1 (Nat.le_trans (Nat.le_succ 1) (Nat.le_add_right 2 _)), iruns_seq xs q N1 1 _ _ _ _ _ _ R1 s2, fun h => Bool.noConfusion h⟩
    | succ m =>
      have s2 := irun1_pop_cons xs q o1 Nj Rej Rej (o1 + 1) he.p1 y1 true (onesL m) (by rw [f1]; exact hN)
      have s3 := irun1_push xs q (o1 + 1) Nj true he.p2 (upd y1 Nj (onesL m))
      rw [upd_same] at s3
      let y3 := upd (upd y1 Nj (onesL m)) Nj (true :: onesL m)
      have f3 : forall i, y3 i = x i := fun i => split i Nj (fun e => by
          rw [e]; show upd (upd y1 Nj (onesL m)) Nj (true :: onesL m) Nj = x Nj; rw [upd_same, hN]; rfl)
        (fun c => by
          show upd (upd y1 Nj (onesL m)) Nj (true :: onesL m) i = x i
          rw [upd_other _ _ _ _ c, upd_other _ _ _ _ c, f1])
      have fG : forall j, 1 <= j -> j <= 4 -> y3 (G + j) = [] := fun j lj uj => by
        rw [f3]
        cases j with
          | zero => exact absurd lj (Nat.not_succ_le_zero 0)
          | succ j => cases j with
            | zero => exact h1
            | succ j => cases j with
              | zero => exact h2
              | succ j => cases j with
                | zero => exact h3
                | succ j => cases j with
                  | zero => exact h4
                  | succ j => exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ
                      (Nat.le_of_succ_le_succ uj)))) (Nat.not_succ_le_zero j)
      obtain ⟨N4, y4, b4, R4, e4⟩ := zf_run xs q (o1 + 2) k Sw G D (aB (binV pj + 0 * W)) Acc Rej he.zj hD (hcd' _ _ (hcd' _ _ dw.1))
        dw.2 W y3 (by rw [f3]; exact hw) (fG 1 l1 l4) (fG 2 l2 u2) (fG 3 l3 u3) (fG 4 l4 u4) (by rw [f3]; exact h0)
      rw [aB_spec] at R4 e4
      have R := iruns_seq xs q N1 (1 + (1 + N4)) _ _ _ _ _ _ R1 (iruns_seq xs q 1 (1 + N4) _ _ _ _ _ _ s2
        (iruns_seq xs q 1 N4 _ _ _ _ _ _ s3 R4))
      refine ⟨N1 + (1 + (1 + N4)), y4, bd _ (by
        have e : 1 + (1 + N4) = 2 + N4 := by rw [<- Nat.add_assoc]
        rw [e]; exact Nat.add_le_add_left b4 2), R, fun h i => by rw [e4 h i, f3 i]⟩

end Found.Pnp2152

#print axioms Found.Pnp2152.sup_app
#print axioms Found.Pnp2152.dis_app
#print axioms Found.Pnp2152.sup_hdr
#print axioms Found.Pnp2152.dis_hdr
#print axioms Found.Pnp2152.hdr_br_run

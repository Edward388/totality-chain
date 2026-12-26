/-
  T330 piece 2915. found/Pnp2915 -- cell 3, step C2d-2b: the zeta program followed by the scan.
  fP Fp runs zP (Pnp2908) at 0 and the scan sP Fp (Pnp2913) at 374. dec_all: from the mask table of the AND terms L,
  with any decider Fp for F that costs at most C steps on w + 1 bit words, fP Fp stops with register 15 non-empty
  exactly when anyF F (zeta (insL L k)) holds, after at most zB w k |L| + 2^k (4 (w + 1) + C + 8) + 2 steps.
    * len_mapV, bc_le, scN_le, len_ws, fP, fZ, fS', dec_all.
  CIC dependence: none.
-/
import found.Pnp2912
import found.Pnp2913
import lib.Semi
namespace Found.Pnp2915
set_option autoImplicit false
open Found.Pnp20 (Ins revApp)
open Found.Pnp2879 (RunsI runsI_seq)
open Found.Pnp2882 (shiftL)
open Found.Pnp2883 (FragAt fragAt_head fragAt_skip runsI_fragI len_revApp)
open Found.Pnp2869 (rep)
open Found.Pnp2873 (val)
open Found.Pnp2874 (flat)
open Found.Pnp2889 (tbl)
open Found.Pnp2891 (mapV)
open Found.Pnp2893 (pw2)
open Found.Pnp2897 (mks)
open Found.Pnp2899 (tblM)
open Found.Pnp2908 (zP len_flat pw2_pow)
open Found.Pnp2912 (zB zeta_allB)
open Found.Pnp2913 (sP scan_run accT isNe read_tree scN wc pcW poN bc len_shiftL)
open Found.Pnp2914 (WdB)
open LibAccZetaTree (zeta insL full_insL full_zeta nl_full)

theorem len_mapV : forall (ws : List (List Bool)), (mapV ws).length = ws.length
  | [] => rfl
  | _ :: ws => congrArg (fun t => t + 1) (len_mapV ws)

theorem bc_le : forall (b : Bool), bc b <= 2
  | true => Nat.le_refl 2
  | false => Nat.zero_le 2

/-- **The scan costs at most 4 (w + 1) + C + 8 steps per word.** -/
theorem scN_le (F : Nat -> Bool) (cF : List Bool -> Nat) (w C : Nat) (hC : forall s : List Bool, s.length = w + 1 -> cF s <= C) :
    forall (ws : List (List Bool)), WdB w ws -> scN F cF ws <= ws.length * (4 * (w + 1) + C + 8) + 2
  | [], _ => by
    show 1 + 1 <= 0 * (4 * (w + 1) + C + 8) + 2
    rw [Nat.zero_mul]
    exact Nat.le_refl 2
  | [] :: _, h => Nat.noConfusion h.1
  | (b :: l) :: ws, h => by
    have hl : (b :: l).length = w + 1 := h.1
    have hr : (revApp (b :: l) []).length = w + 1 := by rw [len_revApp]; exact hl
    show (1 + 1 + 1 + (4 * (b :: l).length + 2)) + (cF (revApp (b :: l) []) + 1 + bc (F (val (revApp (b :: l) [])))) +
      scN F cF ws <= (ws.length + 1) * (4 * (w + 1) + C + 8) + 2
    rw [hl]
    have hA : cF (revApp (b :: l) []) + 1 + bc (F (val (revApp (b :: l) []))) <= C + 1 + 2 :=
      Nat.add_le_add (Nat.add_le_add_right (hC _ hr) 1) (bc_le _)
    have hS := scN_le F cF w C hC ws h.2
    have s : 1 + 1 + 1 + (4 * (w + 1) + 2) + (cF (revApp (b :: l) []) + 1 + bc (F (val (revApp (b :: l) [])))) +
        scN F cF ws <= 1 + 1 + 1 + (4 * (w + 1) + 2) + (C + 1 + 2) + (ws.length * (4 * (w + 1) + C + 8) + 2) :=
      Nat.add_le_add (Nat.add_le_add_left hA _) hS
    refine Nat.le_trans s (Nat.le_of_eq ?_)
    generalize ws.length = n
    lib_nat

theorem len_ws (k : Nat) (L : List (List Nat)) (ws : List (List Bool)) (hv : mapV ws = flat (zeta (insL L k))) :
    ws.length = pw2 k := by
  rw [← len_mapV, hv, len_flat, nl_full k _ (full_zeta k _ (full_insL k L)), pw2_pow]

/-- the zeta program followed by the scan. -/
def fP (Fp : List Ins) : List Ins := shiftL 0 zP ++ (shiftL 374 (sP Fp) ++ [])

theorem fZ (Fp : List Ins) : Found.Pnp21.Frag (fP Fp) 0 zP := (fragAt_head 0 zP _ : FragAt (fP Fp) 0 0 _)

set_option maxRecDepth 8000 in
theorem fS' (Fp : List Ins) : Found.Pnp21.Frag (fP Fp) 374 (sP Fp) := by
  have f := fragAt_skip (shiftL 0 zP) _ 0 374 (sP Fp) (fragAt_head 374 (sP Fp) [])
  have e : (shiftL 0 zP).length + 0 = 374 := by
    rw [len_shiftL]
    rfl
  rw [e] at f
  exact f

/-- **Williams' table step as one register program.** -/
theorem dec_all (w k C : Nat) (L : List (List Nat)) (F : Nat -> Bool) (cF : List Bool -> Nat) (Fp : List Ins)
    (hF : forall (s : List Bool) (x : Nat -> List Bool), x 14 = s -> x 16 = [] ->
      Exists fun y : Nat -> List Bool => RunsI Fp (cF s) 0 x Fp.length y /\ y 14 = [] /\ y 16 = [F (val s)] /\
        (forall i, Nat.beq i 14 = false -> Nat.beq i 16 = false -> y i = x i))
    (hC : forall s : List Bool, s.length = w + 1 -> cF s <= C)
    (c c2 : List Bool) (x : Nat -> List Bool)
    (hc : c.length = k) (hc2 : c2.length = k) (hB : L.length * pw2 k < 2 ^ (w + 1))
    (h9 : x 9 = tblM [mks 0 k L] []) (h11 : x 11 = c) (h12 : x 12 = c2) (h13 : x 13 = rep (w + 1) true)
    (h0 : x 0 = []) (h1 : x 1 = []) (h2 : x 2 = []) (h3 : x 3 = []) (h4 : x 4 = []) (h5 : x 5 = [])
    (h6 : x 6 = []) (h7 : x 7 = []) (h8 : x 8 = []) (h10 : x 10 = []) (h14 : x 14 = []) (h15 : x 15 = [])
    (h16 : x 16 = []) :
    Exists fun n : Nat => Exists fun y : Nat -> List Bool =>
      n <= zB w k L.length + (pw2 k * (4 * (w + 1) + C + 8) + 2) /\
      RunsI (fP Fp) n 0 x (374 + (12 + (Fp.length + 3))) y /\
      isNe (y 15) = LibAccSatTable.anyF F (zeta (insL L k)) := by
  have ⟨n1, y1, ws, hn1, r1, a9, av, aw, ao⟩ :=
    zeta_allB w k L c c2 x hc hc2 hB h9 h11 h12 h13 h0 h1 h2 h3 h4 h5 h6 h7 h8 h10
  have q1 : RunsI (fP Fp) n1 0 x 374 y1 := runsI_fragI (fP Fp) 0 zP (fZ Fp) n1 0 374 x y1 r1
  have ⟨y, r2, _, b15, _, _, _⟩ := scan_run F cF Fp hF ws (tbl [] []) [] y1 a9
    ((ao 14 (Nat.le_refl 14)).trans h14) ((ao 16 (Nat.le_succ 15 |> Nat.le_trans (Nat.le_succ 14) |> fun h => h)).trans h16)
    ((ao 15 (Nat.le_succ 14)).trans h15)
  have q2 : RunsI (fP Fp) (scN F cF ws) 374 y1 (374 + (12 + (Fp.length + 3))) y :=
    runsI_fragI (fP Fp) 374 (sP Fp) (fS' Fp) _ 0 _ y1 y r2
  refine ⟨n1 + scN F cF ws, y, ?_, runsI_seq _ _ _ 0 374 _ x y1 y q1 q2, ?_⟩
  · have s := scN_le F cF w C hC ws aw
    rw [len_ws k L ws av] at s
    exact Nat.add_le_add hn1 s
  · rw [b15]
    exact read_tree F ws _ av

end Found.Pnp2915

#print axioms Found.Pnp2915.len_mapV
#print axioms Found.Pnp2915.bc_le
#print axioms Found.Pnp2915.scN_le
#print axioms Found.Pnp2915.len_ws
#print axioms Found.Pnp2915.fZ
#print axioms Found.Pnp2915.fS'
#print axioms Found.Pnp2915.dec_all

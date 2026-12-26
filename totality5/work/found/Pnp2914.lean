/-
  T330 piece 2914. found/Pnp2914 -- cell 3, step C2d-2a: after the zeta rounds the table is one block of w + 1 bit words.
  The rounds keep the word width (tbl_passN), so after k rounds on 2^k one-word blocks the table is one block (iter_tbl)
  whose words all have w + 1 bits (blk_wd). zeta_rmW is Pnp2894.zeta_rm with this shape: register 9 ends as
  tbl [c] [] with mapV c = flat (zeta t) and every word of c of w + 1 bits; this is what the scan of Pnp2913 needs for its
  step count.
    * iter_tbl, WdB, blk_wd, tbl1, zeta_rmW.
  CIC dependence: none.
-/
import found.Pnp2894
namespace Found.Pnp2914
set_option autoImplicit false
open LibAccZetaTree (BT Full zeta)
open Found.Pnp2874 (flat)
open Found.Pnp2875 (fz subsD mapL zeta_passes)
open Found.Pnp2879 (RunsI)
open Found.Pnp2889 (tbl BlkW)
open Found.Pnp2891 (mapV mapT)
open Found.Pnp2892 (TblN LeT tbl_passN)
open Found.Pnp2893 (loopP pw2 OkB iterP loopN loop_run iter_rounds)
open Found.Pnp2894 (ok_of)

theorem iter_tbl (w : Nat) : forall (j m : Nat) (bl : List (List (List Bool))), TblN w m (pw2 j) bl ->
    Exists fun M : Nat => TblN w M 1 (iterP j bl)
  | 0, m, _, h => ⟨m, h⟩
  | j + 1, m, bl, h => iter_tbl w j (m + m) (Found.Pnp2889.passBL bl) (tbl_passN w m (pw2 j) bl h)

/-- every word has w + 1 bits. -/
def WdB (w : Nat) : List (List Bool) -> Prop
  | [] => True
  | a :: as => a.length = w + 1 /\ WdB w as

theorem blk_wd (w : Nat) : forall (m : Nat) (c : List (List Bool)), BlkW w m c -> WdB w c
  | 0, [], _ => True.intro
  | 0, _ :: _, h => nomatch h
  | _ + 1, [], h => nomatch h
  | m + 1, _ :: c, h => And.intro h.1 (blk_wd w m c h.2)

theorem tbl1 (w M : Nat) : forall (bl : List (List (List Bool))), TblN w M 1 bl ->
    Exists fun c : List (List Bool) => bl = [c] /\ WdB w c
  | [], h => nomatch h
  | [c], h => ⟨c, rfl, blk_wd w M c h.1⟩
  | _ :: _ :: _, h => nomatch h.2

/-- **Pnp2894.zeta_rm with the shape of the result.** -/
theorem zeta_rmW (w k B0 : Nat) (t : BT) (ht : Full k t) (bl : List (List (List Bool))) (c : List Bool)
    (x : Nat -> List Bool) (hc : c.length = k) (hb : TblN w (0 + 1) (pw2 k) bl) (hl : LeT B0 bl)
    (hB : B0 * pw2 k < 2 ^ (w + 1)) (hv : mapT bl = mapL fz (subsD k t))
    (h11 : x 11 = c) (h9 : x 9 = tbl bl []) (h10 : x 10 = [])
    (h0 : x 0 = []) (h1 : x 1 = []) (h2 : x 2 = []) (h3 : x 3 = []) (h4 : x 4 = []) (h5 : x 5 = [])
    (h6 : x 6 = []) (h7 : x 7 = []) (h8 : x 8 = []) :
    Exists fun y : Nat -> List Bool => Exists fun ws : List (List Bool) =>
      RunsI loopP (loopN k bl) 0 x 187 y /\ y 9 = tbl [ws] [] /\ mapV ws = flat (zeta t) /\ WdB w ws /\
      (forall i, 11 < i -> y i = x i) := by
  have hok := ok_of w k B0 hB
  have ⟨y, r, y9, _, yo⟩ := loop_run w k 0 B0 bl c x hc hb hl hok h11 h9 h10 h0 h1 h2 h3 h4 h5 h6 h7 h8
  have ⟨M, hM⟩ := iter_tbl w k (0 + 1) bl hb
  have ⟨ws, e, hw⟩ := tbl1 w M (iterP k bl) hM
  have hm : mapT (iterP k bl) = [flat (zeta t)] := by
    rw [iter_rounds w k 0 B0 bl hb hl hok, hv]
    exact zeta_passes k t ht
  rw [e] at y9 hm
  exact ⟨y, ws, r, y9, (List.cons.inj hm).1, hw, yo⟩

end Found.Pnp2914

#print axioms Found.Pnp2914.iter_tbl
#print axioms Found.Pnp2914.blk_wd
#print axioms Found.Pnp2914.tbl1
#print axioms Found.Pnp2914.zeta_rmW

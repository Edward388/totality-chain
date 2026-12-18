/-
  T330 piece 1707. found/Pnp1707 -- the honest record list with read high chunks (route (a)-2, PNP_MAP
  note 91 progress 356, completeness step H6s-7h): recs_hon (Pnp1705) with the source high chunks
  H0 i, H1 i given as any lists that equal the high chunk skHi of the window start at the claimed node
  whenever there is a claim (recs_honR). With no claim the record checks do not look at them, so the
  honest string may hold anything there; the completeness proof takes H0 i, H1 i to be the cells the
  check reads through the high chunk slot at the decoded claim (node 0 for no claim).

  recs_honR.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1705

namespace Found.Pnp1707

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp1179 (pw)
open Found.Pnp1249 (beta)
open Found.Pnp1653 (nthL AllW)
open Found.Pnp1702 (clmB)
open Found.Pnp1703 (skLo skHi)
open Found.Pnp1705 (cl0 cl1 optF clmR clm_split)

theorem recs_honR (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b s W T : Nat) (c : Cfg) (w V : Nat)
    (lb : Nat -> List Bool) (hb : b <= pw 2 s) (h1 : 1 <= pw 2 s) (hW : s + 2 <= W) (hS : pw 2 s < pw 2 W)
    (hB : forall i v, beta mw xw p b (pw 2 s) c i v < pw 2 (s + W))
    (hL : forall i, i < T -> binV (lb i) <= pw 2 s) (H0 H1 : Nat -> List Bool)
    (e0 : forall i w', cl0 mw xw p b (pw 2 s) c w i = some w' -> H0 i = skHi s W (beta mw xw p b (pw 2 s) c i w'))
    (e1 : forall i w', cl1 mw xw p b (pw 2 s) c w i = some w' -> H1 i = skHi s W (beta mw xw p b (pw 2 s) c i w')) :
    Exists fun recs : List (List Bool) => recs.length = 8 * T /\ AllW W recs /\
      forall i, i < T -> Found.Pnp1676.RecOk (clmB V (cl0 mw xw p b (pw 2 s) c w i)) (clmB V (cl1 mw xw p b (pw 2 s) c w i))
        (H0 i) (skHi s W (beta mw xw p b (pw 2 s) c i w))
        (H1 i) (skLo s W (beta mw xw p b (pw 2 s) c i w)) (lb i)
        (fun j => nthL recs (8 * i + j)) := by
  have E := Found.Pnp1676.recs_all W T (fun i => optF (cl0 mw xw p b (pw 2 s) c w i))
    (fun i => optF (cl1 mw xw p b (pw 2 s) c w i))
    (fun i => clmR V (cl0 mw xw p b (pw 2 s) c w i)) (fun i => clmR V (cl1 mw xw p b (pw 2 s) c w i))
    H0 (fun i => skHi s W (beta mw xw p b (pw 2 s) c i w))
    H1 (fun i => skLo s W (beta mw xw p b (pw 2 s) c i w)) lb
    (fun i _ => by rw [Found.Pnp1703.len_skLo]; exact hW)
    (fun i _ => by rw [Found.Pnp1703.len_skLo]; exact hS)
    (fun i hi => by rw [Found.Pnp1703.len_skLo]; exact hL i hi)
    (fun i _ hf => by
      show Exists fun d => (skHi s W (beta mw xw p b (pw 2 s) c i w)).length =
        (H0 i).length /\
        binV (skHi s W (beta mw xw p b (pw 2 s) c i w)) = binV (H0 i) + _
      cases e : cl0 mw xw p b (pw 2 s) c w i with
      | none => rw [e] at hf; exact nomatch hf
      | some w' =>
        obtain ⟨d, hd⟩ := Found.Pnp1669.src_first mw xw p b (pw 2 s) c i w w' hb h1 e
        rw [e0 i w' e]
        exact ⟨d, Found.Pnp1704.rec_h0 s W _ _ d (hB i w) (hB i w') h1 hd⟩)
    (fun i _ hf => by
      show _ \/ Found.Pnp1371.incB (H1 i)
        (skHi s W (beta mw xw p b (pw 2 s) c i w)) = true
      cases e : cl1 mw xw p b (pw 2 s) c w i with
      | none => rw [e] at hf; exact nomatch hf
      | some w'' =>
        rw [e1 i w'' e]
        exact Found.Pnp1704.rec_h1 s W _ _ (hB i w) (hB i w'') h1
          (Found.Pnp1669.src_second mw xw p b (pw 2 s) c i w w'' hb h1 e))
  obtain ⟨recs, hl, hw, hr⟩ := E
  refine ⟨recs, hl, hw, fun i hi => ?_⟩
  rw [clm_split V (cl0 mw xw p b (pw 2 s) c w i), clm_split V (cl1 mw xw p b (pw 2 s) c w i)]
  exact hr i hi

end Found.Pnp1707

#print axioms Found.Pnp1707.recs_honR

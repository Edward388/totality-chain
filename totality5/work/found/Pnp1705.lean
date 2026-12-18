/-
  T330 piece 1705. found/Pnp1705 -- the honest record list of the true run (route (a)-2, PNP_MAP note
  91 progress 354, completeness step H6s-7f): at node w, register i has window start beta i w (Pnp1249)
  and two claims, the last nodes before w that touched the segments segI beta and segI beta + 1 (cl0,
  cl1). The claim cell clmB (Pnp1702) is the flag optF of the claim followed by clmR (clm_split). hiC
  is the high chunk skHi (Pnp1703) of the window start at the claimed node (of 0 with no claim). With
  every window start below 2^(s + W), b <= sz = 2^s, s + 2 <= W, 2^s < 2^W and window lengths lb i
  with binV lb i <= 2^s, recs_all (Pnp1676) gives one record field list on which every record of the
  item accepts (recs_hon); the facts h0 and h1 are src_first and src_second (Pnp1669) through rec_h0
  and rec_h1 (Pnp1704).

  optF, clmR, cl0, cl1, hiC, clm_split, recs_hon.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1669
import found.Pnp1676
import found.Pnp1702
import found.Pnp1704

namespace Found.Pnp1705

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp1179 (pw)
open Found.Pnp692 (lastB)
open Found.Pnp707 (segI)
open Found.Pnp1245 (touchS)
open Found.Pnp1249 (beta)
open Found.Pnp1385 (bitsW)
open Found.Pnp1349 (zsL)
open Found.Pnp1653 (nthL AllW)
open Found.Pnp1702 (clmB)
open Found.Pnp1703 (skLo skHi)

def optF : Option Nat -> Bool
  | some _ => true
  | none => false

def clmR (V : Nat) : Option Nat -> List Bool
  | some w => bitsW V w
  | none => zsL V

theorem clm_split (V : Nat) : forall o : Option Nat, clmB V o = optF o :: clmR V o
  | some _ => rfl
  | none => rfl

/-- The first claim of register i at node w. -/
def cl0 (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (w i : Nat) : Option Nat :=
  lastB (touchS mw xw p b sz c i (segI sz (beta mw xw p b sz c i w))) w

/-- The second claim of register i at node w. -/
def cl1 (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (w i : Nat) : Option Nat :=
  lastB (touchS mw xw p b sz c i (segI sz (beta mw xw p b sz c i w) + 1)) w

/-- The high chunk of the window start at the claimed node. -/
def hiC (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b s W : Nat) (c : Cfg) (i : Nat) : Option Nat -> List Bool
  | some w' => skHi s W (beta mw xw p b (pw 2 s) c i w')
  | none => skHi s W 0

theorem recs_hon (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b s W T : Nat) (c : Cfg) (w V : Nat)
    (lb : Nat -> List Bool) (hb : b <= pw 2 s) (h1 : 1 <= pw 2 s) (hW : s + 2 <= W) (hS : pw 2 s < pw 2 W)
    (hB : forall i v, beta mw xw p b (pw 2 s) c i v < pw 2 (s + W))
    (hL : forall i, i < T -> binV (lb i) <= pw 2 s) :
    Exists fun recs : List (List Bool) => recs.length = 8 * T /\ AllW W recs /\
      forall i, i < T -> Found.Pnp1676.RecOk (clmB V (cl0 mw xw p b (pw 2 s) c w i)) (clmB V (cl1 mw xw p b (pw 2 s) c w i))
        (hiC mw xw p b s W c i (cl0 mw xw p b (pw 2 s) c w i)) (skHi s W (beta mw xw p b (pw 2 s) c i w))
        (hiC mw xw p b s W c i (cl1 mw xw p b (pw 2 s) c w i)) (skLo s W (beta mw xw p b (pw 2 s) c i w)) (lb i)
        (fun j => nthL recs (8 * i + j)) := by
  have E := Found.Pnp1676.recs_all W T (fun i => optF (cl0 mw xw p b (pw 2 s) c w i))
    (fun i => optF (cl1 mw xw p b (pw 2 s) c w i))
    (fun i => clmR V (cl0 mw xw p b (pw 2 s) c w i)) (fun i => clmR V (cl1 mw xw p b (pw 2 s) c w i))
    (fun i => hiC mw xw p b s W c i (cl0 mw xw p b (pw 2 s) c w i)) (fun i => skHi s W (beta mw xw p b (pw 2 s) c i w))
    (fun i => hiC mw xw p b s W c i (cl1 mw xw p b (pw 2 s) c w i)) (fun i => skLo s W (beta mw xw p b (pw 2 s) c i w)) lb
    (fun i _ => by rw [Found.Pnp1703.len_skLo]; exact hW)
    (fun i _ => by rw [Found.Pnp1703.len_skLo]; exact hS)
    (fun i hi => by rw [Found.Pnp1703.len_skLo]; exact hL i hi)
    (fun i _ hf => by
      show Exists fun d => (skHi s W (beta mw xw p b (pw 2 s) c i w)).length =
        (hiC mw xw p b s W c i (cl0 mw xw p b (pw 2 s) c w i)).length /\
        binV (skHi s W (beta mw xw p b (pw 2 s) c i w)) = binV (hiC mw xw p b s W c i (cl0 mw xw p b (pw 2 s) c w i)) + _
      cases e : cl0 mw xw p b (pw 2 s) c w i with
      | none => rw [e] at hf; exact nomatch hf
      | some w' =>
        obtain ⟨d, hd⟩ := Found.Pnp1669.src_first mw xw p b (pw 2 s) c i w w' hb h1 e
        exact ⟨d, Found.Pnp1704.rec_h0 s W _ _ d (hB i w) (hB i w') h1 hd⟩)
    (fun i _ hf => by
      show _ \/ Found.Pnp1371.incB (hiC mw xw p b s W c i (cl1 mw xw p b (pw 2 s) c w i))
        (skHi s W (beta mw xw p b (pw 2 s) c i w)) = true
      cases e : cl1 mw xw p b (pw 2 s) c w i with
      | none => rw [e] at hf; exact nomatch hf
      | some w'' =>
        exact Found.Pnp1704.rec_h1 s W _ _ (hB i w) (hB i w'') h1
          (Found.Pnp1669.src_second mw xw p b (pw 2 s) c i w w'' hb h1 e))
  obtain ⟨recs, hl, hw, hr⟩ := E
  refine ⟨recs, hl, hw, fun i hi => ?_⟩
  rw [clm_split V (cl0 mw xw p b (pw 2 s) c w i), clm_split V (cl1 mw xw p b (pw 2 s) c w i)]
  exact hr i hi

end Found.Pnp1705

#print axioms Found.Pnp1705.clm_split
#print axioms Found.Pnp1705.recs_hon

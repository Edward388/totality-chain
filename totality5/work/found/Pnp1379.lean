/-
  T330 piece 1379. found/Pnp1379 -- the skip of a segment without source does not matter (route (a)-2,
  step (viii), PNP_MAP note 91 progress 69, way (b)): when no earlier block touched segment d of
  register r (srcV = none), its source list srcL is empty and dropping any number of cells from it
  gives the empty list (drop_irrel). So load_winQ is Pnp1348.load_winP with the skip hypotheses
  weakened to "no source, or the skip is the one of the skeleton": the checker needs to check a skip
  field only when the claim flag says there is a source. drop_nil: dropping from the empty list).

  drop_nil, drop_irrel, load_winQ.
    * drop_irrel, load_winQ.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1378
import found.Pnp1348

namespace Found.Pnp1379

open Found.Pnp20 (Cfg)
open Found.Pnp774 (binV)
open Found.Pnp1294 (rA)
open Found.Pnp1318 (dropC decL)
open Found.Pnp1346 (nN appO)
open Found.Pnp743 (Val)
open Found.Pnp740 (nthP)
open Found.Pnp707 (segI)
open Found.Pnp1320 (srcV srcL srcK)

theorem drop_nil : forall k : Nat, dropC k [] = []
  | 0 => rfl
  | _ + 1 => rfl

theorem drop_irrel (b : Nat) (H : Nat -> List (Prod Nat Nat)) (vals : List Val) (w r d k k' : Nat)
    (h : srcV b H w r d = none \/ k = k') : dropC k (srcL b H vals w r d) = dropC k' (srcL b H vals w r d) := by
  cases h with
  | inl hn =>
    have e : srcL b H vals w r d = [] := by
      show (match srcV b H w r d with | none => [] | some _ => _) = []; rw [hn]
    rw [e, drop_nil, drop_nil]
  | inr he => rw [he]

/-- load_winP with the skips checked only for segments that have a source. -/
theorem load_winQ (c : Cfg) (b : Nat) (hb : 1 <= b) (H : Nat -> List (Prod Nat Nat)) (vals : List Val) (w r : Nat)
    (hc : c.regs r = []) (k0 n1 k1 n2 : List Bool) (l0 l1 : List (Option Bool)) (j0 j1 : Nat)
    (hk0 : srcV b H w r 0 = none \/ binV k0 = (nthP (H w) r).1 - srcK b H w r 0)
    (hk1 : srcV b H w r 1 = none \/ binV k1 = (segI b (nthP (H w) r).1 + 1) * b - srcK b H w r 1)
    (hl0 : l0 = appO (srcL b H vals w r 0) (nN j0)) (hl1 : l1 = appO (srcL b H vals w r 1) (nN j1))
    (hn : binV n1 + binV n2 = (nthP (H w) r).2)
    (h1 : (nthP (H w) r).1 + binV n1 <= (segI b (nthP (H w) r).1 + 1) * b)
    (h2 : 0 < binV n2 -> (nthP (H w) r).1 + binV n1 = (segI b (nthP (H w) r).1 + 1) * b) (h3 : binV n2 <= b) :
    rA (decL (binV n2) (dropC (binV k1) l1)) (rA (decL (binV n1) (dropC (binV k0) l0)) []) =
      (Found.Pnp746.winCfg c b H vals w).regs r := by
  rw [hl0, hl1, Found.Pnp1348.dec_pad, Found.Pnp1348.dec_pad, drop_irrel b H vals w r 0 _ _ hk0,
    drop_irrel b H vals w r 1 _ _ hk1]
  show _ = Found.Pnp738.mkL (fun e => Found.Pnp743.rdC c b H vals w r ((nthP (H w) r).1 + e)) (nthP (H w) r).2
  rw [<- hn, Found.Pnp1322.win_reg c b hb H vals w r hc (binV n1) (binV n2) h1 h2 h3]

end Found.Pnp1379

#print axioms Found.Pnp1379.drop_nil
#print axioms Found.Pnp1379.drop_irrel
#print axioms Found.Pnp1379.load_winQ

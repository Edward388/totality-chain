/-
  T330 piece 1348. found/Pnp1348 -- the window load does not see the slot padding (route (a)-2, step
  (viii), PNP_MAP note 91 progress 48, part (i)): a slot of fixed width holds the source list followed
  by none cells, and decoding reads a missing cell and a none cell both as false, so the decodes of
  Pnp1322 are the same with or without the padding (dec_pad: decL n (dropC k (appO l (nN j))) =
  decL n (dropC k l)). load_winP: Pnp1328.load_win for padded source lists).

  dec_nN, dec_app, dec_drop_nN, dec_pad, load_winP.
    * dec_pad, load_winP.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1347
import found.Pnp1328

namespace Found.Pnp1348

open Found.Pnp20 (Cfg)
open Found.Pnp774 (binV)
open Found.Pnp1294 (rA)
open Found.Pnp1318 (dropC decL)
open Found.Pnp1346 (nN appO)
open Found.Pnp743 (Val)

theorem dec_nN : forall (n j : Nat), decL n (nN j) = decL n []
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | n + 1, j + 1 => by
    show false :: decL n (nN j) = false :: decL n []
    rw [dec_nN n j]

theorem dec_app : forall (n : Nat) (l : List (Option Bool)) (j : Nat), decL n (appO l (nN j)) = decL n l
  | 0, _, _ => rfl
  | n + 1, [], j => dec_nN (n + 1) j
  | n + 1, c :: l, j => by
    show Found.Pnp738.oB c :: decL n (appO l (nN j)) = Found.Pnp738.oB c :: decL n l
    rw [dec_app n l j]

theorem dec_drop_nN : forall (n k j : Nat), decL n (dropC k (nN j)) = decL n []
  | n, 0, j => dec_nN n j
  | _, _ + 1, 0 => rfl
  | n, k + 1, j + 1 => dec_drop_nN n k j

/-- Decoding does not see the padding. -/
theorem dec_pad : forall (n k : Nat) (l : List (Option Bool)) (j : Nat),
    decL n (dropC k (appO l (nN j))) = decL n (dropC k l)
  | n, 0, l, j => dec_app n l j
  | n, k + 1, [], j => dec_drop_nN n (k + 1) j
  | n, k + 1, _ :: l, j => dec_pad n k l j

/-- The loaded register is the window register, for padded source lists. -/
theorem load_winP (c : Cfg) (b : Nat) (hb : 1 <= b) (H : Nat -> List (Prod Nat Nat)) (vals : List Val) (w r : Nat)
    (hc : c.regs r = []) (k0 n1 k1 n2 : List Bool) (l0 l1 : List (Option Bool)) (j0 j1 : Nat)
    (hk0 : binV k0 = (Found.Pnp740.nthP (H w) r).1 - Found.Pnp1320.srcK b H w r 0)
    (hk1 : binV k1 = (Found.Pnp707.segI b (Found.Pnp740.nthP (H w) r).1 + 1) * b - Found.Pnp1320.srcK b H w r 1)
    (hl0 : l0 = appO (Found.Pnp1320.srcL b H vals w r 0) (nN j0))
    (hl1 : l1 = appO (Found.Pnp1320.srcL b H vals w r 1) (nN j1))
    (hn : binV n1 + binV n2 = (Found.Pnp740.nthP (H w) r).2)
    (h1 : (Found.Pnp740.nthP (H w) r).1 + binV n1 <= (Found.Pnp707.segI b (Found.Pnp740.nthP (H w) r).1 + 1) * b)
    (h2 : 0 < binV n2 -> (Found.Pnp740.nthP (H w) r).1 + binV n1 =
      (Found.Pnp707.segI b (Found.Pnp740.nthP (H w) r).1 + 1) * b) (h3 : binV n2 <= b) :
    rA (decL (binV n2) (dropC (binV k1) l1)) (rA (decL (binV n1) (dropC (binV k0) l0)) []) =
      (Found.Pnp746.winCfg c b H vals w).regs r := by
  rw [hl0, hl1, dec_pad, dec_pad]
  exact Found.Pnp1328.load_win c b hb H vals w r hc k0 n1 k1 n2 _ _ hk0 hk1 rfl rfl hn h1 h2 h3

end Found.Pnp1348

#print axioms Found.Pnp1348.dec_nN
#print axioms Found.Pnp1348.dec_app
#print axioms Found.Pnp1348.dec_drop_nN
#print axioms Found.Pnp1348.dec_pad
#print axioms Found.Pnp1348.load_winP

/-
  T330 piece 1873. found/Pnp1873 -- the last-contact conjuncts of the table fact (route (a)-2, PNP_MAP
  note 91 progress 533, completeness step H9d1e25-8n): the checker's universal claim check (hall of
  chk_honC, Pnp1763) gives, at every block v and for every register r below the claim count and slot
  e < 2, LCk of the table predicate tp sz H r e v with the claim Cof at v. When the table skeleton H is
  the true skeleton at v and below, this is LCk of the run predicate touchS ... (segI (beta) + e)
  (lck_true, Pnp1825). So both last-contact conjuncts of TF v (Pnp1870), for slot 0 and slot 1 of every
  register i < T, follow (lck_node).

  lck_node.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1825
import found.Pnp1471

namespace Found.Pnp1873

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns)
open Found.Pnp707 (segI)
open Found.Pnp1254 (skT)
open Found.Pnp1287 (tp)
open Found.Pnp1286 (LCk)
open Found.Pnp1471 (Cof)
open Found.Pnp1245 (touchS)
open Found.Pnp1249 (beta)

theorem lck_node (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (K T kc : Nat)
    (xs : List (List Bool)) (k W Wc : Nat) (psC : Nat -> List Bool) (H : Nat -> List (Prod Nat Nat)) (v : Nat)
    (hTK : T <= K) (hTc : T <= kc)
    (hall : forall r e w', r < kc -> e < 2 -> LCk (tp sz H r e v) v (Cof xs k W Wc psC v r e).1 (Cof xs k W Wc psC v r e).2 w')
    (hH : forall u, u <= v -> H u = skT mw xw p b sz c K u) :
    (forall i, i < T -> forall w',
      LCk (touchS mw xw p b sz c i (segI sz (beta mw xw p b sz c i v))) v
        (Cof xs k W Wc psC v i 0).1 (Cof xs k W Wc psC v i 0).2 w') /\
    (forall i, i < T -> forall w',
      LCk (touchS mw xw p b sz c i (segI sz (beta mw xw p b sz c i v) + 1)) v
        (Cof xs k W Wc psC v i 1).1 (Cof xs k W Wc psC v i 1).2 w') :=
  ⟨fun i hi => Found.Pnp1825.lck_true mw xw p b sz c K i 0 v (Nat.lt_of_lt_of_le hi hTK) H (hH v (Nat.le_refl v))
      (fun u hu => hH u (Nat.le_of_lt hu)) _ _ (fun w' => hall i 0 w' (Nat.lt_of_lt_of_le hi hTc) (Nat.zero_lt_succ 1)),
    fun i hi => Found.Pnp1825.lck_true mw xw p b sz c K i 1 v (Nat.lt_of_lt_of_le hi hTK) H (hH v (Nat.le_refl v))
      (fun u hu => hH u (Nat.le_of_lt hu)) _ _ (fun w' => hall i 1 w' (Nat.lt_of_lt_of_le hi hTc) (Nat.lt_succ_self 1))⟩

end Found.Pnp1873

#print axioms Found.Pnp1873.lck_node

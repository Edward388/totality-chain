/-
  T330 piece 2275. found/Pnp2275 -- the block tests read the oracle only at points of the oracle length.

  The self-correcting read scr evaluates the oracle at the points q + t h of a line, which have the length
  of the direction h (len_affL). So two oracles that agree at all points of length n give the same
  self-corrected value along any direction of length n (scr_congr), the same clause polynomial at every
  point (clQ_congrF) and the same block test (oA_congr; the sum-check verifier depends on the polynomial
  only through its values, accS_congrW). This is what lets the verifier read the oracle from the proof bit
  string, where it is only written at points of length n.
    * len_affL, map_eqF, scr_congr, clQ_congrF, accS_congrW, oA_congr.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2274

namespace Found.Pnp2275

set_option autoImplicit false

open DetChain
open Found.Pnp2231 (accS)
open Found.Pnp2240 (Wb)
open Found.Pnp2245 (clQ)
open Found.Pnp2252 (affL)
open Found.Pnp2253 (scr)
open Found.Pnp2267 (oA)

variable {R : Type} (K : CRing R)

theorem len_affL (c : R) : forall q h : List R, (affL K c q h).length = h.length
  | _, [] => rfl
  | [], _ :: hs => congrArg Nat.succ (len_affL c [] hs)
  | _ :: bs, _ :: hs => congrArg Nat.succ (len_affL c bs hs)

theorem map_eqF {α β : Type} (F G : α -> β) (h : forall a, F a = G a) : forall l : List α, l.map F = l.map G
  | [] => rfl
  | a :: l => by
    show F a :: l.map F = G a :: l.map G
    rw [h a, map_eqF F G h l]

theorem scr_congr (n : Nat) (inv : R -> R) (O O' : List R -> R) (hO : forall x, x.length = n -> O x = O' x)
    (q h ts : List R) (hh : h.length = n) : scr K inv O q h ts = scr K inv O' q h ts := by
  show LibPoly.ev K (Found.Pnp2237.interp K inv (ts.map (fun t => (t, O (affL K t q h))))) K.zero =
    LibPoly.ev K (Found.Pnp2237.interp K inv (ts.map (fun t => (t, O' (affL K t q h))))) K.zero
  rw [map_eqF (fun t => (t, O (affL K t q h))) (fun t => (t, O' (affL K t q h)))
    (fun t => by rw [hO _ (by rw [len_affL]; exact hh)]) ts]

theorem clQ_congrF (Q Q' : List R -> R) (hQ : forall z, Q z = Q' z) :
    forall (cs : List ((List R -> R) × List (List R -> R))) (x : List R), clQ K Q cs x = clQ K Q' cs x
  | [], _ => rfl
  | l :: c, x => by
    show K.mul (Found.Pnp2236.litS K (l.1 x) (Q (l.2.map (fun g => g x)))) (clQ K Q c x) =
      K.mul (Found.Pnp2236.litS K (l.1 x) (Q' (l.2.map (fun g => g x)))) (clQ K Q' c x)
    rw [hQ, clQ_congrF Q Q' hQ c x]

theorem accS_congrW (deq : R -> Bool) (d : Nat) : forall (m : Nat) (W W' : List R -> R) (P : List R -> List R) (c : R)
    (rs : List R), (forall xs, W xs = W' xs) -> accS K deq d m W P c rs = accS K deq d m W' P c rs
  | 0, W, W', _, c, _, h => by
    show deq (K.add c (K.neg (W []))) = deq (K.add c (K.neg (W' [])))
    rw [h []]
  | _ + 1, _, _, _, _, [], _ => rfl
  | m + 1, W, W', P, c, r :: rs, h => by
    show ((Nat.ble (P []).length (d + 1) &&
        deq (K.add (K.add (LibPoly.ev K (P []) K.zero) (LibPoly.ev K (P []) K.one)) (K.neg c))) &&
      accS K deq d m (fun xs => W (r :: xs)) (fun pre => P (r :: pre)) (LibPoly.ev K (P []) r) rs) =
      ((Nat.ble (P []).length (d + 1) &&
        deq (K.add (K.add (LibPoly.ev K (P []) K.zero) (LibPoly.ev K (P []) K.one)) (K.neg c))) &&
      accS K deq d m (fun xs => W' (r :: xs)) (fun pre => P (r :: pre)) (LibPoly.ev K (P []) r) rs)
    rw [accS_congrW deq d m (fun xs => W (r :: xs)) (fun xs => W' (r :: xs)) _ _ rs (fun xs => h (r :: xs))]

/-- Oracles that agree at all points of length n give the same block test along directions of length n. -/
theorem oA_congr (n : Nat) (deq : R -> Bool) (inv : R -> R) (O O' : List R -> R) (hO : forall x, x.length = n -> O x = O' x)
    (ts : List R) (dv m : Nat) (cs : List ((List R -> R) × List (List R -> R))) (Pv : List R -> List R -> List R)
    (beta rs h : List R) (hh : h.length = n) :
    oA K deq inv O ts dv m cs Pv beta rs h = oA K deq inv O' ts dv m cs Pv beta rs h := by
  show accS K deq dv m (Wb K (clQ K (fun z => scr K inv O z h ts) cs) beta) (Pv beta) K.zero rs =
    accS K deq dv m (Wb K (clQ K (fun z => scr K inv O' z h ts) cs) beta) (Pv beta) K.zero rs
  refine accS_congrW K deq dv m _ _ _ _ rs (fun xs => ?_)
  show K.mul (Found.Pnp2227.eqL K beta xs) (clQ K (fun z => scr K inv O z h ts) cs xs) =
    K.mul (Found.Pnp2227.eqL K beta xs) (clQ K (fun z => scr K inv O' z h ts) cs xs)
  rw [clQ_congrF K _ _ (fun z => scr_congr K n inv O O' hO z h ts hh) cs xs]

end Found.Pnp2275

#print axioms Found.Pnp2275.len_affL
#print axioms Found.Pnp2275.map_eqF
#print axioms Found.Pnp2275.scr_congr
#print axioms Found.Pnp2275.clQ_congrF
#print axioms Found.Pnp2275.accS_congrW
#print axioms Found.Pnp2275.oA_congr

/-
  T330 piece 2279. found/Pnp2279 -- a block test depends only on the queried oracle points and prover prefixes.

  The sum-check verifier evaluates the polynomial only at the full random point rs and reads the prover
  lists only at the prefixes tkR j rs, j < m (accS_congrR). The polynomial at rs is the clause product,
  whose literals read the self-corrected oracle along the lines through the clause points (qpts: for each
  clause and each interpolation point t, the point affL t z h). So two oracles that agree at the queried
  points and two prover tables that agree at the prefixes give the same block test (oA_agree). This is the
  non-adaptive query set of one block.
    * mem_app_l, mem_app_r, mem_map_of, accS_congrR, qpts, clQ_agree, oA_agree.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2278

namespace Found.Pnp2279

set_option autoImplicit false

open DetChain
open Found.Pnp2231 (accS)
open Found.Pnp2240 (Wb)
open Found.Pnp2245 (clQ)
open Found.Pnp2252 (affL)
open Found.Pnp2253 (scr map_congr')
open Found.Pnp2264 (tkR)
open Found.Pnp2267 (oA)

theorem mem_app_l {X : Type} (x : X) (B : List X) : forall A : List X, x ∈ A -> x ∈ A ++ B
  | _ :: _, List.Mem.head _ => List.Mem.head _
  | _ :: A, List.Mem.tail _ h => List.Mem.tail _ (mem_app_l x B A h)

theorem mem_app_r {X : Type} (x : X) (B : List X) (hB : x ∈ B) : forall A : List X, x ∈ A ++ B
  | [] => hB
  | _ :: A => List.Mem.tail _ (mem_app_r x B hB A)

theorem mem_map_of {X Y : Type} (F : X -> Y) (t : X) : forall l : List X, t ∈ l -> F t ∈ l.map F
  | _ :: _, List.Mem.head _ => List.Mem.head _
  | _ :: l, List.Mem.tail _ h => List.Mem.tail _ (mem_map_of F t l h)

variable {R : Type} (K : CRing R)

/-- The sum-check verifier reads the polynomial only at rs and the prover lists only at prefixes of rs. -/
theorem accS_congrR (deq : R -> Bool) (d : Nat) : forall (m : Nat) (W W' : List R -> R) (P P' : List R -> List R) (c : R)
    (rs : List R), rs.length = m -> W rs = W' rs -> (forall j, j < m -> P (tkR j rs) = P' (tkR j rs)) ->
      accS K deq d m W P c rs = accS K deq d m W' P' c rs
  | 0, W, W', _, _, c, [], _, hW, _ => by
    show deq (K.add c (K.neg (W []))) = deq (K.add c (K.neg (W' [])))
    rw [hW]
  | 0, _, _, _, _, _, _ :: _, h, _, _ => nomatch h
  | _ + 1, _, _, _, _, _, [], h, _, _ => nomatch h
  | m + 1, W, W', P, P', c, r :: rs, hl, hW, hP => by
    have h0 : P [] = P' [] := hP 0 (Nat.zero_lt_succ m)
    have ih := accS_congrR deq d m (fun xs => W (r :: xs)) (fun xs => W' (r :: xs)) (fun pre => P (r :: pre))
      (fun pre => P' (r :: pre)) (LibPoly.ev K (P []) r) rs (Nat.succ.inj hl) hW (fun j hj => hP (j + 1) (Nat.succ_lt_succ hj))
    show ((Nat.ble (P []).length (d + 1) &&
        deq (K.add (K.add (LibPoly.ev K (P []) K.zero) (LibPoly.ev K (P []) K.one)) (K.neg c))) &&
      accS K deq d m (fun xs => W (r :: xs)) (fun pre => P (r :: pre)) (LibPoly.ev K (P []) r) rs) =
      ((Nat.ble (P' []).length (d + 1) &&
        deq (K.add (K.add (LibPoly.ev K (P' []) K.zero) (LibPoly.ev K (P' []) K.one)) (K.neg c))) &&
      accS K deq d m (fun xs => W' (r :: xs)) (fun pre => P' (r :: pre)) (LibPoly.ev K (P' []) r) rs)
    rw [ih, h0]

/-- The oracle points queried by one block: along each clause point, at each interpolation point. -/
def qpts (ts rs h : List R) : List ((List R -> R) × List (List R -> R)) -> List (List R)
  | [] => []
  | l :: c => ts.map (fun t => affL K t (l.2.map (fun g => g rs)) h) ++ qpts ts rs h c

theorem clQ_agree (inv : R -> R) (O O' : List R -> R) (ts rs h : List R) :
    forall cs : List ((List R -> R) × List (List R -> R)), (forall x, x ∈ qpts K ts rs h cs -> O x = O' x) ->
      clQ K (fun z => scr K inv O z h ts) cs rs = clQ K (fun z => scr K inv O' z h ts) cs rs
  | [], _ => rfl
  | l :: c, hO => by
    have hs : scr K inv O (l.2.map (fun g => g rs)) h ts = scr K inv O' (l.2.map (fun g => g rs)) h ts := by
      show LibPoly.ev K (Found.Pnp2237.interp K inv (ts.map (fun t => (t, O (affL K t (l.2.map (fun g => g rs)) h))))) K.zero =
        LibPoly.ev K (Found.Pnp2237.interp K inv (ts.map (fun t => (t, O' (affL K t (l.2.map (fun g => g rs)) h))))) K.zero
      rw [map_congr' (fun t => (t, O (affL K t (l.2.map (fun g => g rs)) h))) (fun t => (t, O' (affL K t (l.2.map (fun g => g rs)) h))) ts
        (fun t ht => by
          rw [hO _ (mem_app_l _ _ _ (mem_map_of (fun t => affL K t (l.2.map (fun g => g rs)) h) t ts ht))])]
    show K.mul (Found.Pnp2236.litS K (l.1 rs) (scr K inv O (l.2.map (fun g => g rs)) h ts)) (clQ K (fun z => scr K inv O z h ts) c rs) =
      K.mul (Found.Pnp2236.litS K (l.1 rs) (scr K inv O' (l.2.map (fun g => g rs)) h ts)) (clQ K (fun z => scr K inv O' z h ts) c rs)
    rw [hs, clQ_agree inv O O' ts rs h c (fun x hx => hO x (mem_app_r _ _ hx _))]

/-- A block test depends only on the oracle at the queried points and the prover lists at the prefixes. -/
theorem oA_agree (deq : R -> Bool) (inv : R -> R) (O O' : List R -> R) (ts : List R) (dv m : Nat)
    (cs : List ((List R -> R) × List (List R -> R))) (Pv Pv' : List R -> List R -> List R) (beta rs h : List R)
    (hr : rs.length = m) (hO : forall x, x ∈ qpts K ts rs h cs -> O x = O' x)
    (hP : forall j, j < m -> Pv beta (tkR j rs) = Pv' beta (tkR j rs)) :
    oA K deq inv O ts dv m cs Pv beta rs h = oA K deq inv O' ts dv m cs Pv' beta rs h := by
  show accS K deq dv m (Wb K (clQ K (fun z => scr K inv O z h ts) cs) beta) (Pv beta) K.zero rs =
    accS K deq dv m (Wb K (clQ K (fun z => scr K inv O' z h ts) cs) beta) (Pv' beta) K.zero rs
  refine accS_congrR K deq dv m _ _ _ _ K.zero rs hr ?_ hP
  show K.mul (Found.Pnp2227.eqL K beta rs) (clQ K (fun z => scr K inv O z h ts) cs rs) =
    K.mul (Found.Pnp2227.eqL K beta rs) (clQ K (fun z => scr K inv O' z h ts) cs rs)
  rw [clQ_agree K inv O O' ts rs h cs hO]

end Found.Pnp2279

#print axioms Found.Pnp2279.mem_app_l
#print axioms Found.Pnp2279.mem_app_r
#print axioms Found.Pnp2279.mem_map_of
#print axioms Found.Pnp2279.accS_congrR
#print axioms Found.Pnp2279.qpts
#print axioms Found.Pnp2279.clQ_agree
#print axioms Found.Pnp2279.oA_agree

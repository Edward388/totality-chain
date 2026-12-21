/-
  T330 piece 2280. found/Pnp2280 -- one verifier block read bitwise, and the positions it reads.

  Abb is the block test with the oracle read bitwise (rdTb) and the prover list at (beta, pre) read bitwise
  at its explicit position: offset o, plus the lengths of the earlier sections, plus the block of the key
  beta ++ pre (rdPb). For a weight b, random point r and direction h, the block reads the oracle blocks of
  the queried points qpts and the prover blocks of the prefixes tkR j r, j < m (bpos). Two proof strings
  that agree at these positions give the same block result (Abb_agree), by oA_agree with the bitwise
  locality of the reads.
    * flatN, mem_flat_map, upto, mem_upto, rdPb, Abb, bpos, Abb_agree.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2279

namespace Found.Pnp2280

set_option autoImplicit false

open DetChain
open Found.Pnp2217 (nthB)
open Found.Pnp2259 (nbits)
open Found.Pnp2260 (valF sR)
open Found.Pnp2264 (tkR len_tk)
open Found.Pnp2267 (oA)
open Found.Pnp2270 (addr)
open Found.Pnp2274 (Lsec)
open Found.Pnp2278 (posR rdTb rdTb_agree rdLb rdLb_agree)
open Found.Pnp2279 (mem_app_l mem_app_r mem_map_of qpts oA_agree)

def flatN : List (List Nat) -> List Nat
  | [] => []
  | u :: l => u ++ flatN l

theorem mem_flat_map {X : Type} (F : X -> List Nat) (i : Nat) (x : X) (hi : i ∈ F x) :
    forall l : List X, x ∈ l -> i ∈ flatN (l.map F)
  | _ :: _, List.Mem.head _ => mem_app_l i _ _ hi
  | _ :: l, List.Mem.tail _ h => mem_app_r i _ (mem_flat_map F i x hi l h) _

def upto : Nat -> List Nat
  | 0 => []
  | m + 1 => m :: upto m

theorem mem_upto : forall (m j : Nat), j < m -> j ∈ upto m
  | 0, _, h => nomatch h
  | m + 1, j, h => by
    cases Nat.lt_or_ge j m with
    | inl hl => exact List.Mem.tail _ (mem_upto m j hl)
    | inr hg =>
      have e : j = m := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      rw [e]
      exact List.Mem.head _

variable {R : Type} (K : CRing R)

/-- The prover list at (beta, pre) read bitwise from its explicit position. -/
def rdPb (deq : R -> Bool) (d : R) (els : List R) (f m B o : Nat) (pi : List Bool) (beta pre : List R) : List R :=
  rdLb K deq d els f B pi (o + sR (fun i => Lsec f m B (0 + i)) pre.length) (beta ++ pre)

/-- One verifier block read bitwise from the proof string. -/
def Abb (deq : R -> Bool) (inv : R -> R) (d : R) (els : List R) (f : Nat) (ts : List R) (o dv m : Nat)
    (cs : List ((List R -> R) × List (List R -> R))) (pi : List Bool) : List R -> List R -> List R -> Bool :=
  oA K deq inv (rdTb K deq d els f pi) ts dv m cs (rdPb K deq d els f m (dv + 1) o pi)

/-- The positions read by one block at (b, r, h). -/
def bpos (deq : R -> Bool) (els : List R) (f : Nat) (ts : List R) (o dv m : Nat)
    (cs : List ((List R -> R) × List (List R -> R))) (b r h : List R) : List Nat :=
  flatN ((qpts K ts r h cs).map (fun x => posR (valF (addr K deq f els x) * f) f)) ++
    flatN ((upto m).map (fun j => posR ((o + sR (fun i => Lsec f m (dv + 1) (0 + i)) (tkR j r).length) +
      valF (addr K deq f els (b ++ tkR j r)) * nbits f (dv + 1)) (nbits f (dv + 1))))

theorem Abb_agree (deq : R -> Bool) (inv : R -> R) (d : R) (els : List R) (f : Nat) (ts : List R) (o dv m : Nat)
    (cs : List ((List R -> R) × List (List R -> R))) (pi pi' : List Bool) (b r h : List R) (hr : r.length = m)
    (hp : forall i, i ∈ bpos K deq els f ts o dv m cs b r h -> nthB pi i = nthB pi' i) :
    Abb K deq inv d els f ts o dv m cs pi b r h = Abb K deq inv d els f ts o dv m cs pi' b r h := by
  refine oA_agree K deq inv _ _ ts dv m cs _ _ b r h hr (fun x hx => ?_) (fun j hj => ?_)
  · exact rdTb_agree K deq d els f pi pi' x (fun i hi => hp i (mem_app_l i _ _
      (mem_flat_map (fun x => posR (valF (addr K deq f els x) * f) f) i x hi _ hx)))
  · exact rdLb_agree K deq d els f (dv + 1) pi pi' _ _ (fun i hi => hp i (mem_app_r i _
      (mem_flat_map (fun j => posR ((o + sR (fun i => Lsec f m (dv + 1) (0 + i)) (tkR j r).length) +
        valF (addr K deq f els (b ++ tkR j r)) * nbits f (dv + 1)) (nbits f (dv + 1))) i j hi _ (mem_upto m j hj)) _))

end Found.Pnp2280

#print axioms Found.Pnp2280.flatN
#print axioms Found.Pnp2280.mem_flat_map
#print axioms Found.Pnp2280.upto
#print axioms Found.Pnp2280.mem_upto
#print axioms Found.Pnp2280.rdPb
#print axioms Found.Pnp2280.Abb
#print axioms Found.Pnp2280.bpos
#print axioms Found.Pnp2280.Abb_agree

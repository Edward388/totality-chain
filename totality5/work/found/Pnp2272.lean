/-
  T330 piece 2272. found/Pnp2272 -- tables whose values are lists of field elements.

  The prover tables of the verifier give, at each key (a list of field elements), a coefficient list. Its
  code is the address of the list (the codes of its entries one after another), of nbits f B bits for a
  list of B entries. tabL writes such a table in the order of allBits, and rdL reads block number
  valF (addr key) of nbits f B bits and decodes it into B entries. When every value has exactly B entries,
  reading the table at a key of length n gives back the value at that key (rd_tabL).
    * tabL, rdL, rd_tabL.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2271

namespace Found.Pnp2272

set_option autoImplicit false

open DetChain
open Found.Pnp8 (allBits)
open Found.Pnp2252 (Complete)
open Found.Pnp2259 (decV nbits)
open Found.Pnp2260 (valF decP)
open Found.Pnp2269 (nthL len_allB val_lt nth_val)
open Found.Pnp2270 (flatB blkB blkB_flat nthL_map allLen_map len_map'' getD_nthL addr len_addr dec_addr)

variable {R : Type} (K : CRing R)

/-- The table of a list-valued function on keys of length n, values of B entries. -/
def tabL (deq : R -> Bool) (d : R) (els : List R) (f n : Nat) (g : List R -> List R) : List Bool :=
  flatB ((allBits (nbits f n)).map (fun u => addr K deq f els (g (decV (decP d els) f n u))))

/-- Reading a list of B entries at a key. -/
def rdL (deq : R -> Bool) (d : R) (els : List R) (f B : Nat) (pi : List Bool) (x : List R) : List R :=
  decV (decP d els) f B (blkB (nbits f B) (valF (addr K deq f els x)) pi)

theorem rd_tabL (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (d : R) (els : List R)
    (hc : Complete els) (f : Nat) (hl : els.length = 2 ^ f) (n B : Nat) (g : List R -> List R)
    (hg : forall y, (g y).length = B) (x : List R) (hx : x.length = n) :
    rdL K deq d els f B (tabL K deq d els f n g) x = g x := by
  have hA := len_addr K deq hdeq d els hc f hl x
  rw [hx] at hA
  have hv : valF (addr K deq f els x) < (allBits (nbits f n)).length := by
    rw [len_allB, <- hA]
    exact val_lt _
  have hlen : forall u, (addr K deq f els (g (decV (decP d els) f n u))).length = nbits f B := fun u => by
    rw [len_addr K deq hdeq d els hc f hl, hg]
  show decV (decP d els) f B (blkB (nbits f B) (valF (addr K deq f els x))
    (flatB ((allBits (nbits f n)).map (fun u => addr K deq f els (g (decV (decP d els) f n u)))))) = g x
  rw [blkB_flat (nbits f B) _ _ (allLen_map (nbits f B) _ hlen _) (by rw [len_map'']; exact hv),
    nthL_map _ _ _ [] hv, getD_nthL _ _ hv]
  have e : nthL (allBits (nbits f n)) (valF (addr K deq f els x)) = addr K deq f els x := by
    have t := nth_val (addr K deq f els x)
    rw [hA] at t
    exact t
  rw [e]
  have e2 : decV (decP d els) f n (addr K deq f els x) = x := by
    have t := dec_addr K deq hdeq d els hc f hl x
    rw [hx] at t
    exact t
  rw [e2]
  have t := dec_addr K deq hdeq d els hc f hl (g x)
  rw [hg] at t
  exact t

end Found.Pnp2272

#print axioms Found.Pnp2272.tabL
#print axioms Found.Pnp2272.rdL
#print axioms Found.Pnp2272.rd_tabL

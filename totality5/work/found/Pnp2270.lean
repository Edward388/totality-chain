/-
  T330 piece 2270. found/Pnp2270 -- a table of field values written into a proof bit string, and reading it
  back at a point.

  The address of a point x (a list of field elements) is the concatenation of the codes of its entries
  (addr); it has nbits f |x| bits (len_addr) and decodes back to x (dec_addr). The table of a function g on
  points of length n lists, in the order of allBits, the code of g at the decoded point of every address
  (tab). Reading block j of f bits of a concatenation of f-bit blocks gives the j-th block (blkB_flat), so
  reading the table at the address of a point x of length n gives back g x (rd_tab). Any proof bit string
  pi gives an oracle rdT pi by the same reading; the verifier uses rdT pi, and for a yes instance the proof
  is the table of the honest oracle.
    * addr, len_addr, dec_addr, flatB, blkB, drL_nil, drL_add, AllLen, blkB_flat, nthX, nthL_map, allLen_map, tab,
      rdT, rd_tab.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2269

namespace Found.Pnp2270

set_option autoImplicit false

open DetChain
open Found.Pnp8 (allBits)
open Found.Pnp2242 (tkL drL tk_app dr_app)
open Found.Pnp2252 (Complete)
open Found.Pnp2259 (decV nbits)
open Found.Pnp2260 (valF decP)
open Found.Pnp2269 (nthL len_allB val_lt nth_val encE dec_enc len_enc)

def flatB : List (List Bool) -> List Bool
  | [] => []
  | u :: l => u ++ flatB l

def blkB (f j : Nat) (pi : List Bool) : List Bool := tkL f (drL (j * f) pi)

theorem drL_nil : forall n : Nat, drL n [] = []
  | 0 => rfl
  | _ + 1 => rfl

theorem drL_add (a : Nat) : forall (b : Nat) (l : List Bool), drL (a + b) l = drL a (drL b l)
  | 0, _ => rfl
  | b + 1, [] => by
    show drL (a + b + 1) [] = drL a []
    rw [drL_nil, drL_nil]
  | b + 1, _ :: l => drL_add a b l

def AllLen (f : Nat) : List (List Bool) -> Prop
  | [] => True
  | u :: l => u.length = f /\ AllLen f l

theorem blkB_flat (f : Nat) : forall (L : List (List Bool)) (j : Nat), AllLen f L -> j < L.length ->
    blkB f j (flatB L) = nthL L j
  | [], _, _, h => nomatch h
  | u :: L, 0, h, _ => by
    show tkL f (drL (0 * f) (u ++ flatB L)) = u
    rw [Nat.zero_mul]
    show tkL f (u ++ flatB L) = u
    rw [<- h.1]
    exact tk_app (flatB L) u
  | u :: L, j + 1, h, hj => by
    show tkL f (drL ((j + 1) * f) (u ++ flatB L)) = nthL L j
    rw [Nat.succ_mul, drL_add]
    have e : drL f (u ++ flatB L) = flatB L := by rw [<- h.1]; exact dr_app (flatB L) u
    rw [e]
    exact blkB_flat f L j h.2 (Nat.lt_of_succ_lt_succ hj)

def nthX {X : Type} (x0 : X) : List X -> Nat -> X
  | [], _ => x0
  | a :: _, 0 => a
  | _ :: l, i + 1 => nthX x0 l i

theorem nthL_map {X : Type} (g : X -> List Bool) : forall (A : List X) (j : Nat) (x0 : X), j < A.length ->
    nthL (A.map g) j = g (nthX x0 A j)
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, _ => rfl
  | _ :: A, j + 1, x0, h => nthL_map g A j x0 (Nat.lt_of_succ_lt_succ h)

theorem allLen_map {X : Type} (f : Nat) (g : X -> List Bool) (hg : forall x, (g x).length = f) :
    forall A : List X, AllLen f (A.map g)
  | [] => True.intro
  | x :: A => And.intro (hg x) (allLen_map f g hg A)

theorem len_map'' {X Y : Type} (g : X -> Y) : forall A : List X, (A.map g).length = A.length
  | [] => rfl
  | _ :: A => congrArg Nat.succ (len_map'' g A)

theorem getD_nthL : forall (A : List (List Bool)) (j : Nat), j < A.length -> nthX [] A j = nthL A j
  | [], _, h => nomatch h
  | _ :: _, 0, _ => rfl
  | _ :: A, j + 1, h => getD_nthL A j (Nat.lt_of_succ_lt_succ h)

variable {R : Type} (K : CRing R)

/-- The address of a point: the codes of its entries one after another. -/
def addr (deq : R -> Bool) (f : Nat) (els : List R) : List R -> List Bool
  | [] => []
  | a :: x => encE K deq f els a ++ addr deq f els x

theorem len_addr (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (d : R) (els : List R)
    (hc : Complete els) (f : Nat) (hl : els.length = 2 ^ f) :
    forall x : List R, (addr K deq f els x).length = nbits f x.length
  | [] => rfl
  | a :: x => by
    show (encE K deq f els a ++ addr K deq f els x).length = nbits f x.length + f
    rw [Found.Pnp2269.len_app', len_enc K deq hdeq d els f hl a (hc a), len_addr deq hdeq d els hc f hl x, Nat.add_comm]

theorem dec_addr (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (d : R) (els : List R)
    (hc : Complete els) (f : Nat) (hl : els.length = 2 ^ f) :
    forall x : List R, decV (decP d els) f x.length (addr K deq f els x) = x
  | [] => rfl
  | a :: x => by
    have hl1 := len_enc K deq hdeq d els f hl a (hc a)
    have e1 : tkL f (encE K deq f els a ++ addr K deq f els x) = encE K deq f els a := by
      have t := tk_app (addr K deq f els x) (encE K deq f els a)
      rw [hl1] at t
      exact t
    have e2 : drL f (encE K deq f els a ++ addr K deq f els x) = addr K deq f els x := by
      have t := dr_app (addr K deq f els x) (encE K deq f els a)
      rw [hl1] at t
      exact t
    show decP d els (tkL f (encE K deq f els a ++ addr K deq f els x)) ::
      decV (decP d els) f x.length (drL f (encE K deq f els a ++ addr K deq f els x)) = a :: x
    rw [e1, e2, dec_enc K deq hdeq d els f hl a (hc a), dec_addr deq hdeq d els hc f hl x]

/-- The table of g on points of length n: codes of g at the decoded addresses, in the order of allBits. -/
def tab (deq : R -> Bool) (d : R) (els : List R) (f n : Nat) (g : List R -> R) : List Bool :=
  flatB ((allBits (nbits f n)).map (fun u => encE K deq f els (g (decV (decP d els) f n u))))

/-- The oracle read from a proof bit string. -/
def rdT (deq : R -> Bool) (d : R) (els : List R) (f : Nat) (pi : List Bool) (x : List R) : R :=
  decP d els (blkB f (valF (addr K deq f els x)) pi)

theorem rd_tab (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (d : R) (els : List R)
    (hc : Complete els) (f : Nat) (hl : els.length = 2 ^ f) (n : Nat) (g : List R -> R) (x : List R) (hx : x.length = n) :
    rdT K deq d els f (tab K deq d els f n g) x = g x := by
  have hA := len_addr K deq hdeq d els hc f hl x
  rw [hx] at hA
  have hv : valF (addr K deq f els x) < (allBits (nbits f n)).length := by
    rw [len_allB, <- hA]
    exact val_lt _
  show decP d els (blkB f (valF (addr K deq f els x))
    (flatB ((allBits (nbits f n)).map (fun u => encE K deq f els (g (decV (decP d els) f n u)))))) = g x
  rw [blkB_flat f _ _ (allLen_map f _ (fun u => len_enc K deq hdeq d els f hl _ (hc _)) _)
    (by rw [len_map'']; exact hv), nthL_map _ _ _ [] hv, getD_nthL _ _ hv]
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
  exact dec_enc K deq hdeq d els f hl (g x) (hc _)

end Found.Pnp2270

#print axioms Found.Pnp2270.flatB
#print axioms Found.Pnp2270.blkB
#print axioms Found.Pnp2270.drL_nil
#print axioms Found.Pnp2270.drL_add
#print axioms Found.Pnp2270.AllLen
#print axioms Found.Pnp2270.blkB_flat
#print axioms Found.Pnp2270.nthX
#print axioms Found.Pnp2270.nthL_map
#print axioms Found.Pnp2270.allLen_map
#print axioms Found.Pnp2270.len_map''
#print axioms Found.Pnp2270.getD_nthL
#print axioms Found.Pnp2270.addr
#print axioms Found.Pnp2270.len_addr
#print axioms Found.Pnp2270.dec_addr
#print axioms Found.Pnp2270.tab
#print axioms Found.Pnp2270.rdT
#print axioms Found.Pnp2270.rd_tab

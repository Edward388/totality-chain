/-
  T330 piece 2897. found/Pnp2897 -- cell 3, step C2c-2: splitting on mask bits.
  A term ms is written as its mask on the variables i, ..., i + k - 1 (mk i k ms, a Bool list). One split pass on masks
  (msp) sends every mask of a block to the first or the second new block by its head bit and drops that bit; so the
  passes need no variable numbers: pass j reads the head of what is left. msps_eq: the mask passes are the term passes
  of Pnp2896 with the masks shortened; so the leaves of the starting table insL L k are the block lengths after k mask
  passes from the one block of masks mk 0 k of L (flat_insM).
    * hd0, hd1, msp, msps, mk, mks, mapB, lensB, hd0_mks, hd1_mks, msp_map, msps_eq, len_mks, lensB_map, flat_insM.
  CIC dependence: none.
-/
import found.Pnp2896
namespace Found.Pnp2897
set_option autoImplicit false
open LibAccZetaTree (BT insL)
open LibAccPrimeList (memB)
open LibAccLayerC (varsFrom)
open Found.Pnp2874 (flat)
open Found.Pnp2896 (fl0 fl1 fl0_f fl0_t fl1_f fl1_t sp sps lens flat_insL)

/-- the tails of the masks with head false (an empty mask counts as false). -/
def hd0 : List (List Bool) -> List (List Bool)
  | [] => []
  | [] :: M => [] :: hd0 M
  | (false :: q) :: M => q :: hd0 M
  | (true :: _) :: M => hd0 M

/-- the tails of the masks with head true. -/
def hd1 : List (List Bool) -> List (List Bool)
  | [] => []
  | [] :: M => hd1 M
  | (false :: _) :: M => hd1 M
  | (true :: q) :: M => q :: hd1 M

/-- one split pass on mask heads. -/
def msp : List (List (List Bool)) -> List (List (List Bool))
  | [] => []
  | B :: bs => hd0 B :: hd1 B :: msp bs

def msps : Nat -> List (List (List Bool)) -> List (List (List Bool))
  | 0, bs => bs
  | k + 1, bs => msps k (msp bs)

/-- the mask of a term on the variables i, ..., i + k - 1. -/
def mk (i k : Nat) (ms : List Nat) : List Bool := varsFrom (fun j => memB j ms) i k

def mks (i k : Nat) : List (List Nat) -> List (List Bool)
  | [] => []
  | ms :: L => mk i k ms :: mks i k L

def mapB (i k : Nat) : List (List (List Nat)) -> List (List (List Bool))
  | [] => []
  | B :: bs => mks i k B :: mapB i k bs

def lensB : List (List (List Bool)) -> List Nat
  | [] => []
  | B :: bs => B.length :: lensB bs

theorem hd0_mks (i k : Nat) : forall (B : List (List Nat)), hd0 (mks i (k + 1) B) = mks (i + 1) k (fl0 i B)
  | [] => rfl
  | ms :: B => by
    show hd0 ((memB i ms :: mk (i + 1) k ms) :: mks i (k + 1) B) = mks (i + 1) k (fl0 i (ms :: B))
    cases hm : memB i ms with
    | false =>
      rw [fl0_f i ms B hm]
      exact congrArg (List.cons (mk (i + 1) k ms)) (hd0_mks i k B)
    | true =>
      rw [fl0_t i ms B hm]
      exact hd0_mks i k B

theorem hd1_mks (i k : Nat) : forall (B : List (List Nat)), hd1 (mks i (k + 1) B) = mks (i + 1) k (fl1 i B)
  | [] => rfl
  | ms :: B => by
    show hd1 ((memB i ms :: mk (i + 1) k ms) :: mks i (k + 1) B) = mks (i + 1) k (fl1 i (ms :: B))
    cases hm : memB i ms with
    | false =>
      rw [fl1_f i ms B hm]
      exact hd1_mks i k B
    | true =>
      rw [fl1_t i ms B hm]
      exact congrArg (List.cons (mk (i + 1) k ms)) (hd1_mks i k B)

theorem msp_map (i k : Nat) : forall (bs : List (List (List Nat))), msp (mapB i (k + 1) bs) = mapB (i + 1) k (sp i bs)
  | [] => rfl
  | B :: bs => by
    show hd0 (mks i (k + 1) B) :: hd1 (mks i (k + 1) B) :: msp (mapB i (k + 1) bs) =
      mks (i + 1) k (fl0 i B) :: mks (i + 1) k (fl1 i B) :: mapB (i + 1) k (sp i bs)
    rw [hd0_mks, hd1_mks, msp_map i k bs]

/-- **The mask passes are the term passes with the masks shortened.** -/
theorem msps_eq : forall (k i : Nat) (bs : List (List (List Nat))), msps k (mapB i k bs) = mapB (i + k) 0 (sps k i bs)
  | 0, _, _ => rfl
  | k + 1, i, bs => by
    show msps k (msp (mapB i (k + 1) bs)) = mapB (i + (k + 1)) 0 (sps k (i + 1) (sp i bs))
    rw [msp_map i k bs, msps_eq k (i + 1) (sp i bs), Nat.add_right_comm i 1 k]
    rfl

theorem len_mks (i k : Nat) : forall (B : List (List Nat)), (mks i k B).length = B.length
  | [] => rfl
  | _ :: B => congrArg (fun t => t + 1) (len_mks i k B)

theorem lensB_map (i k : Nat) : forall (bs : List (List (List Nat))), lensB (mapB i k bs) = lens bs
  | [] => rfl
  | B :: bs => by
    show (mks i k B).length :: lensB (mapB i k bs) = B.length :: lens bs
    rw [len_mks, lensB_map i k bs]

/-- **The starting table from k mask passes.** -/
theorem flat_insM (L : List (List Nat)) (k : Nat) : flat (insL L k) = lensB (msps k [mks 0 k L]) := by
  rw [flat_insL L k]
  show lens (sps k 0 [L]) = lensB (msps k (mapB 0 k [L]))
  rw [msps_eq k 0 [L], lensB_map]

end Found.Pnp2897

#print axioms Found.Pnp2897.hd0_mks
#print axioms Found.Pnp2897.hd1_mks
#print axioms Found.Pnp2897.msp_map
#print axioms Found.Pnp2897.msps_eq
#print axioms Found.Pnp2897.len_mks
#print axioms Found.Pnp2897.lensB_map
#print axioms Found.Pnp2897.flat_insM

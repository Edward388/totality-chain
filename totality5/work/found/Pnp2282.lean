/-
  T330 piece 2282. found/Pnp2282 -- the decoded bitwise AND verifier is local.

  The flat AND test reads three blocks from one flat list (flatA); for each block the weight, random point
  and direction are slices of it. The positions it reads are the positions of the three blocks at their
  slices (qposV). If each block test depends only on its positions whenever its random point has the right
  length, the flat test depends only on qposV on lists of the full length (flat_agree). The decoded list of
  any random bit string has the full length (len_decV), so the bitwise verifier Qb (decode the random bits,
  run the flat AND test of the three bitwise blocks Abb on the proof) satisfies QLocal with the positions
  qposB and the scattering decision function (qb_local).
    * slc1, slc2, slc3, bB, bR, bH, qposV, len_bR, len_slices, flat_agree, Qb, qposB, qb_local.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2281

namespace Found.Pnp2282

set_option autoImplicit false

open DetChain
open Found.Pnp2217 (nthB QLocal)
open Found.Pnp2259 (decV nbits)
open Found.Pnp2260 (decP)
open Found.Pnp2264 (tkR drR len_tk len_dr)
open Found.Pnp2265 (blkA flatA)
open Found.Pnp2268 (len_decV)
open Found.Pnp2279 (mem_app_l mem_app_r)
open Found.Pnp2280 (Abb bpos Abb_agree)
open Found.Pnp2281 (scatter qlocal_of_agree)

variable {R : Type}

def slc1 (F m1 m2 : Nat) (v : List R) : List R := tkR ((F + m1) + m1) (tkR (((F + m2) + m2) + ((F + m1) + m1)) v)
def slc2 (F m1 m2 : Nat) (v : List R) : List R := drR ((F + m1) + m1) (tkR (((F + m2) + m2) + ((F + m1) + m1)) v)
def slc3 (F m1 m2 : Nat) (v : List R) : List R := drR (((F + m2) + m2) + ((F + m1) + m1)) v
def bB (m : Nat) (w : List R) : List R := tkR m w
def bR (m : Nat) (w : List R) : List R := tkR m (drR m w)
def bH (m : Nat) (w : List R) : List R := drR m (drR m w)

/-- Positions read by the flat AND test: the three blocks at their slices. -/
def qposV (F m1 m2 m3 : Nat) (P1 P2 P3 : List R -> List R -> List R -> List Nat) (v : List R) : List Nat :=
  P1 (bB m1 (slc1 F m1 m2 v)) (bR m1 (slc1 F m1 m2 v)) (bH m1 (slc1 F m1 m2 v)) ++
    (P2 (bB m2 (slc2 F m1 m2 v)) (bR m2 (slc2 F m1 m2 v)) (bH m2 (slc2 F m1 m2 v)) ++
      P3 (bB m3 (slc3 F m1 m2 v)) (bR m3 (slc3 F m1 m2 v)) (bH m3 (slc3 F m1 m2 v)))

theorem len_bR (F m : Nat) (w : List R) (hw : w.length = (F + m) + m) : (bR m w).length = m := by
  have e1 : w.length = m + (F + m) := by rw [hw, Nat.add_comm (F + m) m]
  have e2 : (drR m w).length = m + F := by rw [len_dr m (F + m) w e1, Nat.add_comm]
  exact len_tk m F (drR m w) e2

theorem len_slices (F m1 m2 m3 : Nat) (v : List R) (hv : v.length = ((F + m3) + m3) + (((F + m2) + m2) + ((F + m1) + m1))) :
    (slc1 F m1 m2 v).length = (F + m1) + m1 /\ (slc2 F m1 m2 v).length = (F + m2) + m2 /\
      (slc3 F m1 m2 v).length = (F + m3) + m3 := by
  have hv' : v.length = (((F + m2) + m2) + ((F + m1) + m1)) + ((F + m3) + m3) := by rw [hv, Nat.add_comm]
  have ht := len_tk _ _ v hv'
  have ht' : (tkR (((F + m2) + m2) + ((F + m1) + m1)) v).length = ((F + m1) + m1) + ((F + m2) + m2) := by
    rw [ht, Nat.add_comm]
  exact And.intro (len_tk _ _ _ ht') (And.intro (len_dr _ _ _ ht') (len_dr _ _ v hv'))

/-- If each block depends only on its positions, so does the flat AND test on lists of the full length. -/
theorem flat_agree (F m1 m2 m3 : Nat) (A1 A2 A3 : List Bool -> List R -> List R -> List R -> Bool)
    (P1 P2 P3 : List R -> List R -> List R -> List Nat) (pi pi' : List Bool)
    (h1 : forall b r h, r.length = m1 -> (forall i, i ∈ P1 b r h -> nthB pi i = nthB pi' i) -> A1 pi b r h = A1 pi' b r h)
    (h2 : forall b r h, r.length = m2 -> (forall i, i ∈ P2 b r h -> nthB pi i = nthB pi' i) -> A2 pi b r h = A2 pi' b r h)
    (h3 : forall b r h, r.length = m3 -> (forall i, i ∈ P3 b r h -> nthB pi i = nthB pi' i) -> A3 pi b r h = A3 pi' b r h)
    (v : List R) (hv : v.length = ((F + m3) + m3) + (((F + m2) + m2) + ((F + m1) + m1)))
    (hp : forall i, i ∈ qposV F m1 m2 m3 P1 P2 P3 v -> nthB pi i = nthB pi' i) :
    flatA F m1 m2 m3 (A1 pi) (A2 pi) (A3 pi) v = flatA F m1 m2 m3 (A1 pi') (A2 pi') (A3 pi') v := by
  have L := len_slices F m1 m2 m3 v hv
  have e1 := h1 _ _ _ (len_bR F m1 _ L.1) (fun i hi => hp i (mem_app_l i _ _ hi))
  have e2 := h2 _ _ _ (len_bR F m2 _ L.2.1) (fun i hi => hp i (mem_app_r i _ (mem_app_l i _ _ hi) _))
  have e3 := h3 _ _ _ (len_bR F m3 _ L.2.2) (fun i hi => hp i (mem_app_r i _ (mem_app_r i _ hi _) _))
  show (blkA m1 (A1 pi) (slc1 F m1 m2 v) && (blkA m2 (A2 pi) (slc2 F m1 m2 v) && blkA m3 (A3 pi) (slc3 F m1 m2 v))) =
    (blkA m1 (A1 pi') (slc1 F m1 m2 v) && (blkA m2 (A2 pi') (slc2 F m1 m2 v) && blkA m3 (A3 pi') (slc3 F m1 m2 v)))
  show (A1 pi (bB m1 (slc1 F m1 m2 v)) (bR m1 (slc1 F m1 m2 v)) (bH m1 (slc1 F m1 m2 v)) &&
      (A2 pi (bB m2 (slc2 F m1 m2 v)) (bR m2 (slc2 F m1 m2 v)) (bH m2 (slc2 F m1 m2 v)) &&
        A3 pi (bB m3 (slc3 F m1 m2 v)) (bR m3 (slc3 F m1 m2 v)) (bH m3 (slc3 F m1 m2 v)))) = _
  rw [e1, e2, e3]
  rfl

variable (K : CRing R)

/-- The bitwise verifier: decode the random bits, run the flat AND test of the three bitwise blocks. -/
def Qb (deq : R -> Bool) (inv : R -> R) (d : R) (els : List R) (f : Nat) (ts : List R) (F : Nat)
    (o1 dv1 m1 o2 dv2 m2 o3 dv3 m3 : Nat) (cs1 cs2 cs3 : List ((List R -> R) × List (List R -> R)))
    (r pi : List Bool) : Bool :=
  flatA F m1 m2 m3 (Abb K deq inv d els f ts o1 dv1 m1 cs1 pi) (Abb K deq inv d els f ts o2 dv2 m2 cs2 pi)
    (Abb K deq inv d els f ts o3 dv3 m3 cs3 pi) (decV (decP d els) f (((F + m3) + m3) + (((F + m2) + m2) + ((F + m1) + m1))) r)

/-- The positions the bitwise verifier reads for the random bits r. -/
def qposB (deq : R -> Bool) (d : R) (els : List R) (f : Nat) (ts : List R) (F : Nat)
    (o1 dv1 m1 o2 dv2 m2 o3 dv3 m3 : Nat) (cs1 cs2 cs3 : List ((List R -> R) × List (List R -> R))) (r : List Bool) : List Nat :=
  qposV F m1 m2 m3 (bpos K deq els f ts o1 dv1 m1 cs1) (bpos K deq els f ts o2 dv2 m2 cs2) (bpos K deq els f ts o3 dv3 m3 cs3)
    (decV (decP d els) f (((F + m3) + m3) + (((F + m2) + m2) + ((F + m1) + m1))) r)

/-- The bitwise verifier is local: it depends on the proof only through the bits at qposB. -/
theorem qb_local (deq : R -> Bool) (inv : R -> R) (d : R) (els : List R) (f : Nat) (ts : List R) (F : Nat)
    (o1 dv1 m1 o2 dv2 m2 o3 dv3 m3 : Nat) (cs1 cs2 cs3 : List ((List R -> R) × List (List R -> R))) :
    QLocal (fun _ r pi => Qb K deq inv d els f ts F o1 dv1 m1 o2 dv2 m2 o3 dv3 m3 cs1 cs2 cs3 r pi)
      (fun _ r => qposB K deq d els f ts F o1 dv1 m1 o2 dv2 m2 o3 dv3 m3 cs1 cs2 cs3 r)
      (fun _ r bs => Qb K deq inv d els f ts F o1 dv1 m1 o2 dv2 m2 o3 dv3 m3 cs1 cs2 cs3 r
        (scatter (qposB K deq d els f ts F o1 dv1 m1 o2 dv2 m2 o3 dv3 m3 cs1 cs2 cs3 r) bs)) :=
  qlocal_of_agree _ _ (fun _ r pi pi' hp =>
    flat_agree F m1 m2 m3 (Abb K deq inv d els f ts o1 dv1 m1 cs1) (Abb K deq inv d els f ts o2 dv2 m2 cs2)
      (Abb K deq inv d els f ts o3 dv3 m3 cs3) _ _ _ pi pi'
      (fun b r h hr hq => Abb_agree K deq inv d els f ts o1 dv1 m1 cs1 pi pi' b r h hr hq)
      (fun b r h hr hq => Abb_agree K deq inv d els f ts o2 dv2 m2 cs2 pi pi' b r h hr hq)
      (fun b r h hr hq => Abb_agree K deq inv d els f ts o3 dv3 m3 cs3 pi pi' b r h hr hq)
      _ (len_decV _ _ _ r) hp)

end Found.Pnp2282

#print axioms Found.Pnp2282.slc1
#print axioms Found.Pnp2282.slc2
#print axioms Found.Pnp2282.slc3
#print axioms Found.Pnp2282.bB
#print axioms Found.Pnp2282.bR
#print axioms Found.Pnp2282.bH
#print axioms Found.Pnp2282.qposV
#print axioms Found.Pnp2282.len_bR
#print axioms Found.Pnp2282.len_slices
#print axioms Found.Pnp2282.flat_agree
#print axioms Found.Pnp2282.Qb
#print axioms Found.Pnp2282.qposB
#print axioms Found.Pnp2282.qb_local

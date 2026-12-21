/-
  T330 piece 2265. found/Pnp2265 -- the AND verifier on decoded random bits: the bit count is at most the
  count over field points.

  blkA reads one block (weight, random point, direction) from a flat list; flatA reads the three blocks
  from one flat list of length n3 + (n2 + n1) and accepts when all three tests accept. The joint count and3
  of Pnp2257 is the sum of flatA over the flat lists (and3_flat, from blk_flat and tsum_split). With the
  position decoding of a field with exactly 2^f elements (Pnp2260.dec_exact), the number of random bit
  strings on which the decoded flat test accepts is at most and3 (bits_and3); count_sumN turns the bit
  count of Owf1.count (the count in the gap form PcpGap) into this sum.
    * blkA, flatA, and3_flat, count_sumN, bits_and3.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2264

namespace Found.Pnp2265

set_option autoImplicit false

open DetChain
open Found.Pnp8 (allBits)
open Found.Pnp2228 (cnt sumN PwNe)
open Found.Pnp2239 (tsum)
open Found.Pnp2252 (Complete)
open Found.Pnp2257 (tsum_eq_len blk and3)
open Found.Pnp2259 (decV nbits)
open Found.Pnp2260 (decP dec_exact)
open Found.Pnp2262 (len_app2)
open Found.Pnp2264 (tkR drR tkR_app drR_app tsum_split blk_flat)

variable {R : Type}

/-- One block read from a flat list: weight, random point, direction. -/
def blkA (m : Nat) (A : List R -> List R -> List R -> Bool) (w : List R) : Bool :=
  A (tkR m w) (tkR m (drR m w)) (drR m (drR m w))

/-- The three blocks read from one flat list; accept when all three accept. -/
def flatA (F m1 m2 m3 : Nat) (A1 A2 A3 : List R -> List R -> List R -> Bool) (v : List R) : Bool :=
  blkA m1 A1 (tkR ((F + m1) + m1) (tkR (((F + m2) + m2) + ((F + m1) + m1)) v)) &&
    (blkA m2 A2 (drR ((F + m1) + m1) (tkR (((F + m2) + m2) + ((F + m1) + m1)) v)) &&
      blkA m3 A3 (drR (((F + m2) + m2) + ((F + m1) + m1)) v))

theorem and3_flat (els : List R) (F m1 m2 m3 : Nat) (A1 A2 A3 : List R -> List R -> List R -> Bool) :
    and3 els F m1 m2 m3 A1 A2 A3 =
      tsum els (((F + m3) + m3) + (((F + m2) + m2) + ((F + m1) + m1))) (fun v => cnt (flatA F m1 m2 m3 A1 A2 A3 v)) := by
  rw [tsum_split els ((F + m3) + m3) (((F + m2) + m2) + ((F + m1) + m1)),
    tsum_split els ((F + m2) + m2) ((F + m1) + m1)]
  show blk els m1 F _ = _
  rw [blk_flat]
  refine tsum_eq_len els _ _ _ (fun a ha => ?_)
  rw [blk_flat]
  refine tsum_eq_len els _ _ _ (fun b hb => ?_)
  rw [blk_flat]
  refine tsum_eq_len els _ _ _ (fun c _ => ?_)
  have hl : (a ++ b).length = ((F + m2) + m2) + ((F + m1) + m1) := by
    rw [len_app2, ha, hb, Nat.add_comm]
  have e1 : tkR (((F + m2) + m2) + ((F + m1) + m1)) ((a ++ b) ++ c) = a ++ b := by rw [<- hl]; exact tkR_app c (a ++ b)
  have e2 : drR (((F + m2) + m2) + ((F + m1) + m1)) ((a ++ b) ++ c) = c := by rw [<- hl]; exact drR_app c (a ++ b)
  have e3 : tkR ((F + m1) + m1) (a ++ b) = a := by rw [<- ha]; exact tkR_app b a
  have e4 : drR ((F + m1) + m1) (a ++ b) = b := by rw [<- ha]; exact drR_app b a
  show _ = cnt (blkA m1 A1 (tkR ((F + m1) + m1) (tkR (((F + m2) + m2) + ((F + m1) + m1)) ((a ++ b) ++ c))) &&
    (blkA m2 A2 (drR ((F + m1) + m1) (tkR (((F + m2) + m2) + ((F + m1) + m1)) ((a ++ b) ++ c))) &&
      blkA m3 A3 (drR (((F + m2) + m2) + ((F + m1) + m1)) ((a ++ b) ++ c))))
  rw [e1, e2, e3, e4]
  rfl

theorem count_sumN (g : List Bool -> Bool) : forall l : List (List Bool),
    Found.Owf1.count g l = sumN (fun w => cnt (g w)) l
  | [] => rfl
  | x :: xs => by
    show Found.Owf1.count g xs + (match g x with | true => 1 | false => 0) = cnt (g x) + sumN (fun w => cnt (g w)) xs
    rw [count_sumN g xs, Nat.add_comm]
    cases g x <;> rfl

/-- Decoded random bits: the bit count of the flat AND test is at most the joint count over field points. -/
theorem bits_and3 (K : CRing R) (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (d : R)
    (els : List R) (hc : Complete els) (hp : PwNe els) (f : Nat) (hl : els.length = 2 ^ f)
    (F m1 m2 m3 : Nat) (A1 A2 A3 : List R -> List R -> List R -> Bool) :
    Found.Owf1.count (fun w => flatA F m1 m2 m3 A1 A2 A3
        (decV (decP d els) f (((F + m3) + m3) + (((F + m2) + m2) + ((F + m1) + m1))) w))
      (allBits (nbits f (((F + m3) + m3) + (((F + m2) + m2) + ((F + m1) + m1))))) <=
      and3 els F m1 m2 m3 A1 A2 A3 := by
  rw [count_sumN, and3_flat]
  exact dec_exact K deq hdeq d els hc hp f hl _ (fun v => cnt (flatA F m1 m2 m3 A1 A2 A3 v))

end Found.Pnp2265

#print axioms Found.Pnp2265.blkA
#print axioms Found.Pnp2265.flatA
#print axioms Found.Pnp2265.and3_flat
#print axioms Found.Pnp2265.count_sumN
#print axioms Found.Pnp2265.bits_and3

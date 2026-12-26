/-
  T330 piece 2899. found/Pnp2899 -- cell 3, step C2c-4a: block reversal does not change the split lengths.
  The register pass of the next pieces writes every block of the next table with its words in reverse order (rvB,
  each block reversed). hd0 and hd1 commute with reversal (hd0_rev, hd1_rev), so msp commutes with rvB (msp_rvB); the
  pass with reversal ps k (one msp, then rvB, k times) gives the same block lengths as the plain passes msps k
  (lensB_ps). The table of blocks on a register is tblM: a tag true before every block, false at the end.
    * hd0_rev, hd1_rev, rvB, rvB_app, msp_rvB, ps, ps_rvB, len_revAppL, lensB_rvB, lensB_ps, tblM.
  CIC dependence: none.
-/
import found.Pnp2898
namespace Found.Pnp2899
set_option autoImplicit false
open Found.Pnp2876 (encW endB)
open Found.Pnp2885 (catR)
open Found.Pnp2887 (revAppL)
open Found.Pnp2897 (hd0 hd1 msp msps lensB)

theorem hd0_rev : forall (M A : List (List Bool)), hd0 (revAppL M A) = revAppL (hd0 M) (hd0 A)
  | [], _ => rfl
  | [] :: M, A => hd0_rev M ([] :: A)
  | (false :: q) :: M, A => hd0_rev M ((false :: q) :: A)
  | (true :: q) :: M, A => hd0_rev M ((true :: q) :: A)

theorem hd1_rev : forall (M A : List (List Bool)), hd1 (revAppL M A) = revAppL (hd1 M) (hd1 A)
  | [], _ => rfl
  | [] :: M, A => hd1_rev M ([] :: A)
  | (false :: q) :: M, A => hd1_rev M ((false :: q) :: A)
  | (true :: q) :: M, A => hd1_rev M ((true :: q) :: A)

/-- every block reversed. -/
def rvB : List (List (List Bool)) -> List (List (List Bool))
  | [] => []
  | B :: bs => revAppL B [] :: rvB bs

theorem msp_rvB : forall (bs : List (List (List Bool))), msp (rvB bs) = rvB (msp bs)
  | [] => rfl
  | B :: bs => by
    show hd0 (revAppL B []) :: hd1 (revAppL B []) :: msp (rvB bs) =
      revAppL (hd0 B) [] :: revAppL (hd1 B) [] :: rvB (msp bs)
    rw [hd0_rev, hd1_rev, msp_rvB bs]
    rfl

theorem revAppL_twice : forall (B A : List (List Bool)), revAppL (revAppL B A) [] = revAppL A B
  | [], _ => rfl
  | b :: B, A => revAppL_twice B (b :: A)

theorem rvB_twice : forall (bs : List (List (List Bool))), rvB (rvB bs) = bs
  | [] => rfl
  | B :: bs => by
    show revAppL (revAppL B []) [] :: rvB (rvB bs) = B :: bs
    rw [revAppL_twice, rvB_twice bs]
    rfl

/-- the passes with block reversal. -/
def ps : Nat -> List (List (List Bool)) -> List (List (List Bool))
  | 0, bs => bs
  | k + 1, bs => ps k (rvB (msp bs))

theorem ps_rvB : forall (k : Nat) (bs : List (List (List Bool))), ps k (rvB bs) = rvB (ps k bs)
  | 0, _ => rfl
  | k + 1, bs => by
    show ps k (rvB (msp (rvB bs))) = rvB (ps k (rvB (msp bs)))
    rw [msp_rvB bs, ps_rvB k (rvB (msp bs))]

theorem len_revAppL : forall (B A : List (List Bool)), (revAppL B A).length = B.length + A.length
  | [], A => (Nat.zero_add A.length).symm
  | _ :: B, A => by
    show (revAppL B (_ :: A)).length = (B.length + 1) + A.length
    rw [len_revAppL B, Nat.add_right_comm]
    rfl

theorem lensB_rvB : forall (bs : List (List (List Bool))), lensB (rvB bs) = lensB bs
  | [] => rfl
  | B :: bs => by
    show (revAppL B []).length :: lensB (rvB bs) = B.length :: lensB bs
    rw [len_revAppL, lensB_rvB bs]
    rfl

/-- **The passes with block reversal give the split lengths.** -/
theorem lensB_ps : forall (k : Nat) (bs : List (List (List Bool))), lensB (ps k bs) = lensB (msps k bs)
  | 0, _ => rfl
  | k + 1, bs => by
    show lensB (ps k (rvB (msp bs))) = lensB (msps k (msp bs))
    rw [ps_rvB, lensB_rvB, lensB_ps k (msp bs)]

/-- a table of blocks: a tag true before every block, false at the end. -/
def tblM : List (List (List Bool)) -> List Bool -> List Bool
  | [], t => false :: t
  | B :: bs, t => true :: catR B (endB ++ tblM bs t)

end Found.Pnp2899

#print axioms Found.Pnp2899.hd0_rev
#print axioms Found.Pnp2899.hd1_rev
#print axioms Found.Pnp2899.msp_rvB
#print axioms Found.Pnp2899.revAppL_twice
#print axioms Found.Pnp2899.rvB_twice
#print axioms Found.Pnp2899.ps_rvB
#print axioms Found.Pnp2899.len_revAppL
#print axioms Found.Pnp2899.lensB_rvB
#print axioms Found.Pnp2899.lensB_ps

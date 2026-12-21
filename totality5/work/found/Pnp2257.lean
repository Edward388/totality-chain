/-
  T330 piece 2257. found/Pnp2257 -- the three oracle tests run together: the verifier that draws an
  independent (weight, random point, direction) block for each test and accepts when all three accept.

  blk els m F f sums f over one block (weight and random point in els^m, direction in els^F); nb els m F is
  the number of blocks. The joint count and3 of the AND verifier over three blocks is at most the count of
  any one test times the numbers of blocks of the two others (and_le1, and_le2, and_le3); with
  Pnp2256.orc_no this bounds the joint acceptance on a no instance, and on a yes instance every block of the
  honest oracle is accepted (Pnp2256.orc_yes).
    * tsum_eq_len, blk, nb, blk_mono, blk_const, blk_mul_r, cnt_and_1, cnt_and_2, cnt_and_3, and3,
      and_le1, and_le2, and_le3.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2256

namespace Found.Pnp2257

set_option autoImplicit false

open Found.Pnp2228 (cnt)
open Found.Pnp2239 (tsum tsum_mono_len tsum_mul_r tsum_const)

variable {R : Type}

theorem tsum_eq_len (els : List R) (m : Nat) (g h : List R -> Nat) (e : forall x : List R, x.length = m -> g x = h x) :
    tsum els m g = tsum els m h :=
  Nat.le_antisymm (tsum_mono_len els m g h (fun x hx => Nat.le_of_eq (e x hx)))
    (tsum_mono_len els m h g (fun x hx => Nat.le_of_eq (e x hx).symm))

/-- The sum of f over one block: weight and random point in els^m, direction in els^F. -/
def blk (els : List R) (m F : Nat) (f : List R -> List R -> List R -> Nat) : Nat :=
  tsum els m (fun b => tsum els m (fun r => tsum els F (fun h => f b r h)))

/-- The number of blocks. -/
def nb (els : List R) (m F : Nat) : Nat := els.length ^ m * (els.length ^ m * els.length ^ F)

theorem blk_mono (els : List R) (m F : Nat) (f g : List R -> List R -> List R -> Nat)
    (hfg : forall b r h, b.length = m -> r.length = m -> h.length = F -> f b r h <= g b r h) :
    blk els m F f <= blk els m F g :=
  tsum_mono_len els m _ _ (fun b hb => tsum_mono_len els m _ _ (fun r hr =>
    tsum_mono_len els F _ _ (fun h hh => hfg b r h hb hr hh)))

theorem blk_const (els : List R) (m F c : Nat) : blk els m F (fun _ _ _ => c) = c * nb els m F := by
  show tsum els m (fun _ => tsum els m (fun _ => tsum els F (fun _ => c))) = _
  rw [tsum_const els c F, tsum_const els _ m, tsum_const els _ m]
  show els.length ^ m * (els.length ^ m * (els.length ^ F * c)) = c * (els.length ^ m * (els.length ^ m * els.length ^ F))
  lib_nat

theorem blk_mul_r (els : List R) (m F c : Nat) (f : List R -> List R -> List R -> Nat) :
    blk els m F f * c = blk els m F (fun b r h => f b r h * c) := by
  show tsum els m _ * c = tsum els m _
  rw [tsum_mul_r]
  exact tsum_eq_len els m _ _ (fun b _ => by
    rw [tsum_mul_r]
    exact tsum_eq_len els m _ _ (fun r _ => tsum_mul_r els c F _))

theorem cnt_and_1 (a b c : Bool) : cnt (a && (b && c)) <= cnt a := by
  cases a <;> cases b <;> cases c <;> first | exact Nat.le_refl _ | exact Nat.zero_le _

theorem cnt_and_2 (a b c : Bool) : cnt (a && (b && c)) <= cnt b := by
  cases a <;> cases b <;> cases c <;> first | exact Nat.le_refl _ | exact Nat.zero_le _

theorem cnt_and_3 (a b c : Bool) : cnt (a && (b && c)) <= cnt c := by
  cases a <;> cases b <;> cases c <;> first | exact Nat.le_refl _ | exact Nat.zero_le _

/-- The joint count of the AND verifier over three independent blocks. -/
def and3 (els : List R) (F m1 m2 m3 : Nat) (A1 A2 A3 : List R -> List R -> List R -> Bool) : Nat :=
  blk els m1 F (fun b1 r1 h1 => blk els m2 F (fun b2 r2 h2 => blk els m3 F (fun b3 r3 h3 =>
    cnt (A1 b1 r1 h1 && (A2 b2 r2 h2 && A3 b3 r3 h3)))))

theorem and_le1 (els : List R) (F m1 m2 m3 : Nat) (A1 A2 A3 : List R -> List R -> List R -> Bool) :
    and3 els F m1 m2 m3 A1 A2 A3 <=
      blk els m1 F (fun b r h => cnt (A1 b r h)) * (nb els m2 F * nb els m3 F) := by
  rw [blk_mul_r]
  exact blk_mono _ _ _ _ _ (fun b1 r1 h1 _ _ _ => by
    have e : blk els m2 F (fun _ _ _ => blk els m3 F (fun _ _ _ => cnt (A1 b1 r1 h1))) =
        cnt (A1 b1 r1 h1) * (nb els m2 F * nb els m3 F) := by
      rw [blk_const els m3 F, blk_const els m2 F]
      lib_nat
    exact Nat.le_trans (blk_mono _ _ _ _ _ (fun b2 r2 h2 _ _ _ => blk_mono _ _ _ _ _
      (fun b3 r3 h3 _ _ _ => cnt_and_1 (A1 b1 r1 h1) (A2 b2 r2 h2) (A3 b3 r3 h3)))) (Nat.le_of_eq e))

theorem and_le2 (els : List R) (F m1 m2 m3 : Nat) (A1 A2 A3 : List R -> List R -> List R -> Bool) :
    and3 els F m1 m2 m3 A1 A2 A3 <=
      blk els m2 F (fun b r h => cnt (A2 b r h)) * (nb els m1 F * nb els m3 F) := by
  have p : forall b1 r1 h1 : List R, blk els m2 F (fun b2 r2 h2 => blk els m3 F (fun b3 r3 h3 =>
      cnt (A1 b1 r1 h1 && (A2 b2 r2 h2 && A3 b3 r3 h3)))) <=
      blk els m2 F (fun b r h => cnt (A2 b r h)) * nb els m3 F := fun b1 r1 h1 => by
    rw [blk_mul_r]
    exact blk_mono _ _ _ _ _ (fun b2 r2 h2 _ _ _ => Nat.le_trans (blk_mono _ _ _ _ _
      (fun b3 r3 h3 _ _ _ => cnt_and_2 (A1 b1 r1 h1) (A2 b2 r2 h2) (A3 b3 r3 h3))) (Nat.le_of_eq (blk_const els m3 F _)))
  refine Nat.le_trans (blk_mono _ _ _ _ _ (fun b1 r1 h1 _ _ _ => p b1 r1 h1)) (Nat.le_of_eq ?_)
  rw [blk_const]
  lib_nat

theorem and_le3 (els : List R) (F m1 m2 m3 : Nat) (A1 A2 A3 : List R -> List R -> List R -> Bool) :
    and3 els F m1 m2 m3 A1 A2 A3 <=
      blk els m3 F (fun b r h => cnt (A3 b r h)) * (nb els m1 F * nb els m2 F) := by
  have p : forall b1 r1 h1 b2 r2 h2 : List R, blk els m3 F (fun b3 r3 h3 =>
      cnt (A1 b1 r1 h1 && (A2 b2 r2 h2 && A3 b3 r3 h3))) <= blk els m3 F (fun b r h => cnt (A3 b r h)) :=
    fun b1 r1 h1 b2 r2 h2 => blk_mono _ _ _ _ _ (fun b3 r3 h3 _ _ _ => cnt_and_3 (A1 b1 r1 h1) (A2 b2 r2 h2) (A3 b3 r3 h3))
  refine Nat.le_trans (blk_mono _ _ _ _ _ (fun b1 r1 h1 _ _ _ => Nat.le_trans
    (blk_mono _ _ _ _ _ (fun b2 r2 h2 _ _ _ => p b1 r1 h1 b2 r2 h2)) (Nat.le_of_eq (blk_const els m2 F _))))
    (Nat.le_of_eq ?_)
  rw [blk_const]
  lib_nat

end Found.Pnp2257

#print axioms Found.Pnp2257.tsum_eq_len
#print axioms Found.Pnp2257.blk
#print axioms Found.Pnp2257.nb
#print axioms Found.Pnp2257.blk_mono
#print axioms Found.Pnp2257.blk_const
#print axioms Found.Pnp2257.blk_mul_r
#print axioms Found.Pnp2257.cnt_and_1
#print axioms Found.Pnp2257.cnt_and_2
#print axioms Found.Pnp2257.cnt_and_3
#print axioms Found.Pnp2257.and3
#print axioms Found.Pnp2257.and_le1
#print axioms Found.Pnp2257.and_le2
#print axioms Found.Pnp2257.and_le3

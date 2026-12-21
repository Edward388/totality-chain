/-
  T330 piece 2266. found/Pnp2266 -- from one rejecting block to the half bound on decoded random bits.

  If one of the three blocks of the AND verifier satisfies the oracle bound of Pnp2256 (count times |els|
  at most B) and the field is large enough for that block (2 B <= |els| nb), then twice the joint count
  and3 is at most |els|^(total length) (gap1, gap2, gap3, from and_le1-3 and cancelling |els|). With
  |els| = 2^f this is pow2 of the number of random bits nbits f total (pow2_nbits), so twice the number
  of random bit strings on which the decoded flat AND test accepts is at most pow2 of their number
  (half_bits): this is exactly the no-instance clause of PcpGap for this test.
    * pw_add, nb_pow, pow2_two, pow2_nbits, gap_core, gap1, gap2, gap3, half_bits.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2265
import lib.Semi

namespace Found.Pnp2266

set_option autoImplicit false

open DetChain
open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Pnp2228 (cnt PwNe)
open Found.Pnp2252 (Complete)
open Found.Pnp2257 (blk nb and3 and_le1 and_le2 and_le3)
open Found.Pnp2259 (decV nbits)
open Found.Pnp2260 (decP)
open Found.Pnp2265 (flatA bits_and3)

variable {R : Type}

theorem pw_add (a n : Nat) : forall k : Nat, a ^ (n + k) = a ^ n * a ^ k
  | 0 => (Nat.mul_one _).symm
  | k + 1 => by
    show a ^ (n + k) * a = a ^ n * (a ^ k * a)
    rw [pw_add a n k]
    generalize a ^ n = x
    generalize a ^ k = y
    lib_nat

theorem nb_pow (els : List R) (m F : Nat) : els.length ^ ((F + m) + m) = nb els m F := by
  show els.length ^ ((F + m) + m) = els.length ^ m * (els.length ^ m * els.length ^ F)
  rw [pw_add, pw_add]
  generalize els.length ^ m = x
  generalize els.length ^ F = y
  lib_nat

theorem pow2_two : forall k : Nat, pow2 k = 2 ^ k
  | 0 => rfl
  | k + 1 => by
    show pow2 k + pow2 k = 2 ^ k * 2
    rw [pow2_two k, Nat.mul_two]

theorem pow2_nbits (f : Nat) : forall n : Nat, pow2 (nbits f n) = (2 ^ f) ^ n
  | 0 => rfl
  | n + 1 => by
    show pow2 (nbits f n + f) = (2 ^ f) ^ n * 2 ^ f
    rw [pow2_two, pw_add, <- pow2_two (nbits f n), pow2_nbits f n]

theorem gap_core (A b P E B N : Nat) (hE : 1 <= E) (hA : A <= b * P) (hB : b * E <= B) (hBE : 2 * B <= E * N) :
    2 * A <= N * P := by
  have h1 : (2 * b) * E <= N * E := by
    have e : (2 * b) * E = 2 * (b * E) := by lib_nat
    have e2 : N * E = E * N := Nat.mul_comm N E
    rw [e, e2]
    exact Nat.le_trans (Nat.mul_le_mul (Nat.le_refl 2) hB) hBE
  have h2 : 2 * b <= N := Found.Pnp101.cancel_r hE h1
  have e3 : 2 * (b * P) = (2 * b) * P := by lib_nat
  exact Nat.le_trans (Nat.mul_le_mul (Nat.le_refl 2) hA) (by rw [e3]; exact Nat.mul_le_mul h2 (Nat.le_refl P))

theorem gap1 (els : List R) (he : 1 <= els.length) (F m1 m2 m3 : Nat) (A1 A2 A3 : List R -> List R -> List R -> Bool)
    (B : Nat) (hB : blk els m1 F (fun b r h => cnt (A1 b r h)) * els.length <= B) (hBE : 2 * B <= els.length * nb els m1 F) :
    2 * and3 els F m1 m2 m3 A1 A2 A3 <= els.length ^ (((F + m3) + m3) + (((F + m2) + m2) + ((F + m1) + m1))) := by
  have g := gap_core _ _ _ _ _ _ he (and_le1 els F m1 m2 m3 A1 A2 A3) hB hBE
  rw [pw_add _ ((F + m3) + m3) (((F + m2) + m2) + ((F + m1) + m1)), pw_add _ ((F + m2) + m2) ((F + m1) + m1),
    nb_pow, nb_pow, nb_pow]
  have e : nb els m1 F * (nb els m2 F * nb els m3 F) = nb els m3 F * (nb els m2 F * nb els m1 F) := by
    generalize nb els m1 F = x
    generalize nb els m2 F = y
    generalize nb els m3 F = z
    lib_nat
  rw [<- e]
  exact g

theorem gap2 (els : List R) (he : 1 <= els.length) (F m1 m2 m3 : Nat) (A1 A2 A3 : List R -> List R -> List R -> Bool)
    (B : Nat) (hB : blk els m2 F (fun b r h => cnt (A2 b r h)) * els.length <= B) (hBE : 2 * B <= els.length * nb els m2 F) :
    2 * and3 els F m1 m2 m3 A1 A2 A3 <= els.length ^ (((F + m3) + m3) + (((F + m2) + m2) + ((F + m1) + m1))) := by
  have g := gap_core _ _ _ _ _ _ he (and_le2 els F m1 m2 m3 A1 A2 A3) hB hBE
  rw [pw_add _ ((F + m3) + m3) (((F + m2) + m2) + ((F + m1) + m1)), pw_add _ ((F + m2) + m2) ((F + m1) + m1),
    nb_pow, nb_pow, nb_pow]
  have e : nb els m2 F * (nb els m1 F * nb els m3 F) = nb els m3 F * (nb els m2 F * nb els m1 F) := by
    generalize nb els m1 F = x
    generalize nb els m2 F = y
    generalize nb els m3 F = z
    lib_nat
  rw [<- e]
  exact g

theorem gap3 (els : List R) (he : 1 <= els.length) (F m1 m2 m3 : Nat) (A1 A2 A3 : List R -> List R -> List R -> Bool)
    (B : Nat) (hB : blk els m3 F (fun b r h => cnt (A3 b r h)) * els.length <= B) (hBE : 2 * B <= els.length * nb els m3 F) :
    2 * and3 els F m1 m2 m3 A1 A2 A3 <= els.length ^ (((F + m3) + m3) + (((F + m2) + m2) + ((F + m1) + m1))) := by
  have g := gap_core _ _ _ _ _ _ he (and_le3 els F m1 m2 m3 A1 A2 A3) hB hBE
  rw [pw_add _ ((F + m3) + m3) (((F + m2) + m2) + ((F + m1) + m1)), pw_add _ ((F + m2) + m2) ((F + m1) + m1),
    nb_pow, nb_pow, nb_pow]
  have e : nb els m3 F * (nb els m1 F * nb els m2 F) = nb els m3 F * (nb els m2 F * nb els m1 F) := by
    generalize nb els m1 F = x
    generalize nb els m2 F = y
    generalize nb els m3 F = z
    lib_nat
  rw [<- e]
  exact g

/-- The no-instance clause of the gap form for the decoded flat AND test. -/
theorem half_bits (K : CRing R) (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (d : R)
    (els : List R) (hc : Complete els) (hp : PwNe els) (f : Nat) (hl : els.length = 2 ^ f)
    (F m1 m2 m3 : Nat) (A1 A2 A3 : List R -> List R -> List R -> Bool)
    (h : 2 * and3 els F m1 m2 m3 A1 A2 A3 <= els.length ^ (((F + m3) + m3) + (((F + m2) + m2) + ((F + m1) + m1)))) :
    2 * Found.Owf1.count (fun w => flatA F m1 m2 m3 A1 A2 A3
        (decV (decP d els) f (((F + m3) + m3) + (((F + m2) + m2) + ((F + m1) + m1))) w))
      (allBits (nbits f (((F + m3) + m3) + (((F + m2) + m2) + ((F + m1) + m1))))) <=
      pow2 (nbits f (((F + m3) + m3) + (((F + m2) + m2) + ((F + m1) + m1)))) := by
  rw [pow2_nbits, <- hl]
  exact Nat.le_trans (Nat.mul_le_mul (Nat.le_refl 2) (bits_and3 K deq hdeq d els hc hp f hl F m1 m2 m3 A1 A2 A3)) h

end Found.Pnp2266

#print axioms Found.Pnp2266.pw_add
#print axioms Found.Pnp2266.nb_pow
#print axioms Found.Pnp2266.pow2_two
#print axioms Found.Pnp2266.pow2_nbits
#print axioms Found.Pnp2266.gap_core
#print axioms Found.Pnp2266.gap1
#print axioms Found.Pnp2266.gap2
#print axioms Found.Pnp2266.gap3
#print axioms Found.Pnp2266.half_bits

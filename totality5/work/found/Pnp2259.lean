/-
  T330 piece 2259. found/Pnp2259 -- random bits read as field elements: counting through a decoding map.

  The verifier of the gap form (Pnp2217) draws bit strings; the oracle tests draw field elements. A
  decoding dec reads b bits as one element; decV reads n blocks of b bits as n elements. If every element
  has at most q preimages among the b-bit strings, the number of n-block bit strings on which a count F of
  the decoded elements is taken is at most q^n times the count over els^n (dec_multi). Proof: the
  indicator of the decoded element is spread over els (Pnp2252.delta_sum) and the sums are swapped; no
  choice and no case split on undecided propositions.
    * sumN_app, sumN_mapC, sumN_congr_InL, sumN_mul_l, bits_split, dec_one, decV, nbits, ar3, tsum_mul_l,
      dec_multi.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2258

namespace Found.Pnp2259

set_option autoImplicit false

open DetChain
open Found.Pnp8 (allBits mapC InL allBits_len)
open Found.Pnp2228 (cnt sumN sumN_congr PwNe)
open Found.Pnp2229 (sumN_mul_r sumN_mono)
open Found.Pnp2239 (tsum tsum_mono_len tsum_mul_r)
open Found.Pnp2242 (tkL drL tk_app dr_app)
open Found.Pnp2252 (Complete eqR delta_sum sumN_swap)
open Found.Pnp2254 (tsum_sumNG)
open Found.Pnp2257 (tsum_eq_len)

theorem sumN_app {X : Type} (g : X -> Nat) : forall l1 l2 : List X, sumN g (l1 ++ l2) = sumN g l1 + sumN g l2
  | [], l2 => (Nat.zero_add _).symm
  | x :: l1, l2 => by
    show g x + sumN g (l1 ++ l2) = (g x + sumN g l1) + sumN g l2
    rw [sumN_app g l1 l2]
    exact (Nat.add_assoc _ _ _).symm

theorem sumN_mapC (b : Bool) (f : List Bool -> Nat) : forall ws : List (List Bool),
    sumN f (mapC b ws) = sumN (fun w => f (b :: w)) ws
  | [] => rfl
  | w :: ws => by
    show f (b :: w) + sumN f (mapC b ws) = f (b :: w) + sumN (fun w => f (b :: w)) ws
    rw [sumN_mapC b f ws]

theorem sumN_congr_InL (g g' : List Bool -> Nat) : forall l : List (List Bool),
    (forall x, InL x l -> g x = g' x) -> sumN g l = sumN g' l
  | [], _ => rfl
  | x :: l, h => by
    show g x + sumN g l = g' x + sumN g' l
    rw [h x (Or.inl rfl), sumN_congr_InL g g' l (fun y hy => h y (Or.inr hy))]

theorem sumN_mul_l {X : Type} (g : X -> Nat) (c : Nat) (l : List X) : c * sumN g l = sumN (fun x => c * g x) l := by
  rw [Nat.mul_comm, sumN_mul_r]
  exact sumN_congr _ _ (fun x => Nat.mul_comm _ _) l

/-- A string of b + a bits is a block of a bits followed by a block of b bits. -/
theorem bits_split (b : Nat) : forall (a : Nat) (f : List Bool -> Nat),
    sumN f (allBits (b + a)) = sumN (fun u => sumN (fun v => f (u ++ v)) (allBits b)) (allBits a)
  | 0, f => by
    show sumN f (allBits b) = sumN (fun v => f v) (allBits b) + 0
    rw [Nat.add_zero]
  | a + 1, f => by
    show sumN f (mapC false (allBits (b + a)) ++ mapC true (allBits (b + a))) =
      sumN (fun u => sumN (fun v => f (u ++ v)) (allBits b)) (mapC false (allBits a) ++ mapC true (allBits a))
    rw [sumN_app, sumN_app, sumN_mapC, sumN_mapC, sumN_mapC, sumN_mapC,
      bits_split b a (fun w => f (false :: w)), bits_split b a (fun w => f (true :: w))]
    rfl

variable {R : Type} (K : CRing R)

/-- One decoded element: at most q preimages each gives at most q times the count over els. -/
theorem dec_one (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (els : List R)
    (hc : Complete els) (hp : PwNe els) {W : Type} (dec : W -> R) (Ws : List W) (q : Nat)
    (hq : forall x : R, sumN (fun w => cnt (eqR K deq x (dec w))) Ws <= q) (F : R -> Nat) :
    sumN (fun w => F (dec w)) Ws <= q * sumN F els := by
  have e1 : sumN (fun w => F (dec w)) Ws = sumN (fun w => sumN (fun x => cnt (eqR K deq x (dec w)) * F x) els) Ws :=
    sumN_congr _ _ (fun w => (delta_sum K deq hdeq F (dec w) els (hc (dec w)) hp).symm) Ws
  rw [e1, sumN_swap (fun w x => cnt (eqR K deq x (dec w)) * F x) els Ws, sumN_mul_l]
  exact sumN_mono _ _ (fun x => by
    rw [<- sumN_mul_r]
    exact Nat.mul_le_mul_right (F x) (hq x)) els

/-- n blocks of b bits read as n elements. -/
def decV (dec : List Bool -> R) (b : Nat) : Nat -> List Bool -> List R
  | 0, _ => []
  | n + 1, w => dec (tkL b w) :: decV dec b n (drL b w)

/-- The number of bits of n blocks. -/
def nbits (b : Nat) : Nat -> Nat
  | 0 => 0
  | n + 1 => nbits b n + b

theorem ar3 (A B C : Nat) : A * (B * C) = A * B * C := by lib_nat

theorem tsum_mul_l (els : List R) (m c : Nat) (g : List R -> Nat) : tsum els m (fun x => c * g x) = c * tsum els m g := by
  rw [Nat.mul_comm c, tsum_mul_r]
  exact tsum_eq_len els m _ _ (fun x _ => Nat.mul_comm _ _)

/-- n decoded elements: at most q^n times the count over els^n. -/
theorem dec_multi (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (els : List R)
    (hc : Complete els) (hp : PwNe els) (dec : List Bool -> R) (b q : Nat)
    (hq : forall x : R, sumN (fun w => cnt (eqR K deq x (dec w))) (allBits b) <= q) :
    forall (n : Nat) (F : List R -> Nat),
      sumN (fun w => F (decV dec b n w)) (allBits (nbits b n)) <= q ^ n * tsum els n F
  | 0, F => by
    show F [] + 0 <= 1 * F []
    rw [Nat.add_zero, Nat.one_mul]
    exact Nat.le_refl _
  | n + 1, F => by
    show sumN (fun w => F (dec (tkL b w) :: decV dec b n (drL b w))) (allBits (nbits b n + b)) <=
      q ^ n * q * sumN (fun a => tsum els n (fun xs => F (a :: xs))) els
    rw [bits_split (nbits b n) b]
    have e1 : sumN (fun u => sumN (fun v => F (dec (tkL b (u ++ v)) :: decV dec b n (drL b (u ++ v))))
        (allBits (nbits b n))) (allBits b) =
        sumN (fun u => sumN (fun v => F (dec u :: decV dec b n v)) (allBits (nbits b n))) (allBits b) :=
      sumN_congr_InL _ _ (allBits b) (fun u hu => by
        have hl : u.length = b := allBits_len b u hu
        exact sumN_congr _ _ (fun v => by rw [<- hl, tk_app, dr_app]) _)
    rw [e1]
    have s1 : sumN (fun u => sumN (fun v => F (dec u :: decV dec b n v)) (allBits (nbits b n))) (allBits b) <=
        sumN (fun u => q ^ n * tsum els n (fun xs => F (dec u :: xs))) (allBits b) :=
      sumN_mono _ _ (fun u => dec_multi deq hdeq els hc hp dec b q hq n (fun xs => F (dec u :: xs))) (allBits b)
    have s2 : sumN (fun u => tsum els n (fun xs => F (dec u :: xs))) (allBits b) <=
        q * sumN (fun a => tsum els n (fun xs => F (a :: xs))) els := by
      rw [<- tsum_sumNG els n (fun u xs => F (dec u :: xs)) (allBits b)]
      rw [<- tsum_sumNG els n (fun a xs => F (a :: xs)) els, <- tsum_mul_l]
      exact tsum_mono_len els n _ _ (fun xs _ =>
        dec_one K deq hdeq els hc hp dec (allBits b) q hq (fun a => F (a :: xs)))
    rw [<- sumN_mul_l] at s1
    rw [<- ar3]
    exact Nat.le_trans s1 (Nat.mul_le_mul_left _ s2)

end Found.Pnp2259

#print axioms Found.Pnp2259.sumN_app
#print axioms Found.Pnp2259.sumN_mapC
#print axioms Found.Pnp2259.sumN_congr_InL
#print axioms Found.Pnp2259.sumN_mul_l
#print axioms Found.Pnp2259.bits_split
#print axioms Found.Pnp2259.dec_one
#print axioms Found.Pnp2259.decV
#print axioms Found.Pnp2259.nbits
#print axioms Found.Pnp2259.ar3
#print axioms Found.Pnp2259.tsum_mul_l
#print axioms Found.Pnp2259.dec_multi

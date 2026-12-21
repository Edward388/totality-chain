/-
  T330 piece 2260. found/Pnp2260 -- reading f bits as an element of a field with exactly 2^f elements by
  position: every element has exactly one preimage, so bit-string counts equal point counts.

  valF reads a bit string with the first bit most significant; over allBits n the values run through
  0, ..., 2^n - 1 once each (bits_val). decP els w is the element of els at position valF w. If els has
  2^f entries and no repeats, every element has at most one preimage among the f-bit strings (decP_pre),
  and with Pnp2259.dec_multi the count over n blocks of f bits is at most the count over els^n (dec_exact).
  Window 4's field ffD 1 f (GF(2^f), FFData) has such a list.
    * valF, sR, sR_front, sR_add, two_mul', len_mem_allBits, sumN_congr_len, bits_val, nthD, sR_nth_zero,
      sR_nth_le1, decP, decP_pre, one_pow', dec_exact.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2259

namespace Found.Pnp2260

set_option autoImplicit false

open DetChain
open Found.Pnp237 (Mem)
open Found.Pnp8 (allBits mapC)
open Found.Pnp2228 (cnt sumN PwNe)
open Found.Pnp2239 (tsum)
open Found.Pnp2252 (Complete eqR eqR_t eqR_refl)
open Found.Pnp2259 (sumN_app sumN_mapC decV nbits dec_multi)

/-- The value of a bit string, first bit most significant. -/
def valF : List Bool -> Nat
  | [] => 0
  | b :: w => (match b with | true => 2 ^ w.length | false => 0) + valF w

/-- The sum of g over 0, ..., N - 1. -/
def sR (g : Nat -> Nat) : Nat -> Nat
  | 0 => 0
  | N + 1 => sR g N + g N

theorem sR_front (g : Nat -> Nat) : forall N : Nat, sR g (N + 1) = g 0 + sR (fun i => g (i + 1)) N
  | 0 => by
    show 0 + g 0 = g 0 + 0
    rw [Nat.zero_add, Nat.add_zero]
  | N + 1 => by
    show sR g (N + 1) + g (N + 1) = g 0 + (sR (fun i => g (i + 1)) N + g (N + 1))
    rw [sR_front g N]
    exact Nat.add_assoc _ _ _

theorem sR_add (g : Nat -> Nat) (A : Nat) : forall B : Nat, sR g (A + B) = sR g A + sR (fun i => g (A + i)) B
  | 0 => rfl
  | B + 1 => by
    show sR g (A + B) + g (A + B) = sR g A + (sR (fun i => g (A + i)) B + g (A + B))
    rw [sR_add g A B]
    exact Nat.add_assoc _ _ _

theorem two_mul' (X : Nat) : X * 2 = X + X := by lib_nat

theorem len_mem_allBits : forall (n : Nat) (w : List Bool), Found.Pnp8.InL w (allBits n) -> w.length = n :=
  Found.Pnp8.allBits_len

theorem sumN_congr_len (n : Nat) (g g' : List Bool -> Nat) (h : forall w : List Bool, w.length = n -> g w = g' w) :
    sumN g (allBits n) = sumN g' (allBits n) :=
  Found.Pnp2259.sumN_congr_InL g g' (allBits n) (fun w hw => h w (len_mem_allBits n w hw))

/-- Over allBits n the values run through 0, ..., 2^n - 1 once each. -/
theorem bits_val : forall (n : Nat) (g : Nat -> Nat), sumN (fun w => g (valF w)) (allBits n) = sR g (2 ^ n)
  | 0, g => by
    show g 0 + 0 = 0 + g 0
    rw [Nat.add_zero, Nat.zero_add]
  | n + 1, g => by
    show sumN (fun w => g (valF w)) (mapC false (allBits n) ++ mapC true (allBits n)) = sR g (2 ^ n * 2)
    rw [sumN_app, sumN_mapC, sumN_mapC, two_mul', sR_add]
    have e1 : sumN (fun w => g (valF (false :: w))) (allBits n) = sR g (2 ^ n) := by
      rw [<- bits_val n g]
      exact sumN_congr_len n _ _ (fun w _ => by
        show g (0 + valF w) = g (valF w)
        rw [Nat.zero_add])
    have e2 : sumN (fun w => g (valF (true :: w))) (allBits n) = sR (fun i => g (2 ^ n + i)) (2 ^ n) := by
      rw [<- bits_val n (fun i => g (2 ^ n + i))]
      exact sumN_congr_len n _ _ (fun w hw => by
        show g (2 ^ w.length + valF w) = g (2 ^ n + valF w)
        rw [hw])
    rw [e1, e2]

variable {R : Type} (K : CRing R)

/-- The entry at position i (default d past the end). -/
def nthD (d : R) : List R -> Nat -> R
  | [], _ => d
  | a :: _, 0 => a
  | _ :: l, i + 1 => nthD d l i

theorem sR_nth_zero (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (d x : R) :
    forall l : List R, (forall y, Mem y l -> Not (x = y)) ->
      sR (fun i => cnt (eqR K deq x (nthD d l i))) l.length = 0
  | [], _ => rfl
  | a :: l, h => by
    show sR (fun i => cnt (eqR K deq x (nthD d (a :: l) i))) (l.length + 1) = 0
    rw [sR_front]
    show cnt (eqR K deq x a) + sR (fun i => cnt (eqR K deq x (nthD d l i))) l.length = 0
    rw [sR_nth_zero deq hdeq d x l (fun y hy => h y (Or.inr hy))]
    cases hq : eqR K deq x a with
    | false => rfl
    | true => exact absurd (eqR_t K deq hdeq x a hq) (h a (Or.inl rfl))

theorem sR_nth_le1 (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (d x : R) :
    forall l : List R, PwNe l -> sR (fun i => cnt (eqR K deq x (nthD d l i))) l.length <= 1
  | [], _ => Nat.zero_le 1
  | a :: l, hp => by
    show sR (fun i => cnt (eqR K deq x (nthD d (a :: l) i))) (l.length + 1) <= 1
    rw [sR_front]
    show cnt (eqR K deq x a) + sR (fun i => cnt (eqR K deq x (nthD d l i))) l.length <= 1
    cases hq : eqR K deq x a with
    | false =>
      show 0 + _ <= 1
      rw [Nat.zero_add]
      exact sR_nth_le1 deq hdeq d x l hp.2
    | true =>
      have e : x = a := eqR_t K deq hdeq x a hq
      rw [sR_nth_zero K deq hdeq d x l (fun y hy => by rw [e]; exact hp.1 y hy)]
      exact Nat.le_refl 1

/-- The element at the position read from the bits. -/
def decP (d : R) (els : List R) (w : List Bool) : R := nthD d els (valF w)

/-- With 2^f entries and no repeats, every element has at most one preimage. -/
theorem decP_pre (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (d : R) (els : List R)
    (f : Nat) (hl : els.length = 2 ^ f) (hp : PwNe els) (x : R) :
    sumN (fun w => cnt (eqR K deq x (decP d els w))) (allBits f) <= 1 := by
  refine Nat.le_trans (Nat.le_of_eq (bits_val f (fun i => cnt (eqR K deq x (nthD d els i))))) ?_
  rw [<- hl]
  exact sR_nth_le1 K deq hdeq d x els hp

theorem one_pow' : forall n : Nat, 1 ^ n = 1
  | 0 => rfl
  | n + 1 => by
    show 1 ^ n * 1 = 1
    rw [one_pow' n]

/-- Bit strings of n blocks of f bits: the count is at most the count over els^n. -/
theorem dec_exact (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (d : R) (els : List R)
    (hc : Complete els) (hp : PwNe els) (f : Nat) (hl : els.length = 2 ^ f) (n : Nat) (F : List R -> Nat) :
    sumN (fun w => F (decV (decP d els) f n w)) (allBits (nbits f n)) <= tsum els n F := by
  have h := dec_multi K deq hdeq els hc hp (decP d els) f 1 (decP_pre K deq hdeq d els f hl hp) n F
  rw [one_pow', Nat.one_mul] at h
  exact h

end Found.Pnp2260

#print axioms Found.Pnp2260.valF
#print axioms Found.Pnp2260.sR
#print axioms Found.Pnp2260.sR_front
#print axioms Found.Pnp2260.sR_add
#print axioms Found.Pnp2260.two_mul'
#print axioms Found.Pnp2260.len_mem_allBits
#print axioms Found.Pnp2260.sumN_congr_len
#print axioms Found.Pnp2260.bits_val
#print axioms Found.Pnp2260.nthD
#print axioms Found.Pnp2260.sR_nth_zero
#print axioms Found.Pnp2260.sR_nth_le1
#print axioms Found.Pnp2260.decP
#print axioms Found.Pnp2260.decP_pre
#print axioms Found.Pnp2260.one_pow'
#print axioms Found.Pnp2260.dec_exact

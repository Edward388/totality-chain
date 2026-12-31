/-
  lib/ZSum.lean — T46 shared library (G1087e): finite sums over integer windows [−n, n].

    zs F n = Σ_{x=−n}^{n} F x   (indexed by i < 2n+1, x = i − n)
    Supp F n : F (±(n+1+i)) = 0 for all i   (support in [−n, n]; stated without natAbs)
    sum_shift_zero   Σ_{i<N} f (d+i) = Σ_{i<N} f i  if f vanishes on [0,d) and [N, N+d)
    zs_window        Σ_{i < a+(2n+1)+b} F (i − (n+a)) = zs F n   for F supported in [−n, n]
    zs_extend        zs F (n+e) = zs F n
    zs_shift_pos     zs (F (· + d)) (n + (d+e)) = zs F n,   zs_shift_neg   zs (F (· − d)) (n + (d+e)) = zs F n
    zs_neg           zs (F ∘ neg) n = zs F n
    zs_swap          double sums commute
  Lean 4 core only, proofs by hand (lib_int for the index arithmetic), no axioms.
-/
import lib.IntRing
import lib.MacMahon
import lib.NatSub

namespace LibZSum
open DetChain LibRing LibSum LibSemi LibInt LibMacMahon

variable {R : Type} (K : CRing R)

theorem sum_zero_of (f : Nat → R) (d : Nat) (h : ∀ i, i < d → f i = K.zero) : sum (toSemi K) f (rng d) = K.zero := by
  rw [sum_ext_mem (toSemi K) _ (fun _ => K.zero) _ (fun i hi => h i (LibBinom.mem_rng hi))]
  exact sum_zero (toSemi K) _

theorem sum_shift_zero (f : Nat → R) (d N : Nat) (h1 : ∀ i, i < d → f i = K.zero) (h2 : ∀ i, i < d → f (N + i) = K.zero) :
    sum (toSemi K) (fun i => f (d + i)) (rng N) = sum (toSemi K) f (rng N) := by
  have a := sum_rng_add (toSemi K) f d N
  have b := sum_rng_add (toSemi K) f N d
  rw [Nat.add_comm d N, b, sum_zero_of K f d h1, sum_zero_of K (fun j => f (N + j)) d h2] at a
  have a' : K.add (sum (toSemi K) f (rng N)) K.zero = K.add K.zero (sum (toSemi K) (fun j => f (d + j)) (rng N)) := a
  rw [show K.add (sum (toSemi K) f (rng N)) K.zero = sum (toSemi K) f (rng N) by lib_ring,
    show K.add K.zero (sum (toSemi K) (fun j => f (d + j)) (rng N)) = sum (toSemi K) (fun j => f (d + j)) (rng N) by lib_ring] at a'
  exact a'.symm

def zs (F : Int → R) (n : Nat) : R := sum (toSemi K) (fun i => F (Int.ofNat i - Int.ofNat n)) (rng (n + n + 1))

def Supp (F : Int → R) (n : Nat) : Prop := ∀ i : Nat, F (Int.ofNat (n + 1 + i)) = K.zero ∧ F (- Int.ofNat (n + 1 + i)) = K.zero

theorem zs_window (F : Int → R) (n : Nat) (hS : Supp K F n) (a b : Nat) :
    sum (toSemi K) (fun i => F (Int.ofNat i - Int.ofNat (n + a))) (rng (a + (n + n + 1) + b)) = zs K F n := by
  rw [sum_rng_add (toSemi K) _ (a + (n + n + 1)) b, sum_rng_add (toSemi K) _ a (n + n + 1)]
  have z1 : sum (toSemi K) (fun i => F (Int.ofNat i - Int.ofNat (n + a))) (rng a) = K.zero := by
    apply sum_zero_of K _ a
    intro i hi
    obtain ⟨j, hj⟩ := LibMacMahon.exists_add (Nat.succ_le_of_lt hi)
    rw [show Int.ofNat i - Int.ofNat (n + a) = - Int.ofNat (n + 1 + j) by
      rw [hj]; show Int.ofNat i - (Int.ofNat n + (Int.ofNat i + 1 + Int.ofNat j)) = -(Int.ofNat n + 1 + Int.ofNat j); lib_int]
    exact (hS j).2
  have z2 : sum (toSemi K) (fun j => F (Int.ofNat (a + (n + n + 1) + j) - Int.ofNat (n + a))) (rng b) = K.zero := by
    apply sum_zero_of K _ b
    intro j _
    rw [show Int.ofNat (a + (n + n + 1) + j) - Int.ofNat (n + a) = Int.ofNat (n + 1 + j) by
      show Int.ofNat a + (Int.ofNat n + Int.ofNat n + 1) + Int.ofNat j - (Int.ofNat n + Int.ofNat a) = Int.ofNat n + 1 + Int.ofNat j; lib_int]
    exact (hS j).1
  have mid : sum (toSemi K) (fun j => F (Int.ofNat (a + j) - Int.ofNat (n + a))) (rng (n + n + 1)) = zs K F n := by
    unfold zs
    exact sum_ext (toSemi K) _ _ (fun j => congrArg F (show Int.ofNat (a + j) - Int.ofNat (n + a) = Int.ofNat j - Int.ofNat n by
      show Int.ofNat a + Int.ofNat j - (Int.ofNat n + Int.ofNat a) = _; lib_int)) _
  rw [z1, z2, mid]
  show K.add (K.add K.zero (zs K F n)) K.zero = zs K F n
  lib_ring

theorem zs_extend (F : Int → R) (n e : Nat) (hS : Supp K F n) : zs K F (n + e) = zs K F n := by
  have h := zs_window K F n hS e e
  rw [show e + (n + n + 1) + e = (n + e) + (n + e) + 1 by lib_nat, show n + e = n + e from rfl] at h
  exact h

theorem zs_shift_pos (F : Int → R) (n d e : Nat) (hS : Supp K F n) :
    zs K (fun x => F (x + Int.ofNat d)) (n + (d + e)) = zs K F n := by
  have h := zs_window K F n hS e (e + d + d)
  rw [← h]
  unfold zs
  rw [show n + (d + e) + (n + (d + e)) + 1 = e + (n + n + 1) + (e + d + d) by lib_nat]
  exact sum_ext (toSemi K) _ _ (fun i => congrArg F (show Int.ofNat i - Int.ofNat (n + (d + e)) + Int.ofNat d = Int.ofNat i - Int.ofNat (n + e) by
    show Int.ofNat i - (Int.ofNat n + (Int.ofNat d + Int.ofNat e)) + Int.ofNat d = Int.ofNat i - (Int.ofNat n + Int.ofNat e); lib_int)) _

theorem zs_shift_neg (F : Int → R) (n d e : Nat) (hS : Supp K F n) :
    zs K (fun x => F (x - Int.ofNat d)) (n + (d + e)) = zs K F n := by
  have h := zs_window K F n hS (d + d + e) e
  rw [← h]
  unfold zs
  rw [show n + (d + e) + (n + (d + e)) + 1 = (d + d + e) + (n + n + 1) + e by lib_nat]
  exact sum_ext (toSemi K) _ _ (fun i => congrArg F (show Int.ofNat i - Int.ofNat (n + (d + e)) - Int.ofNat d = Int.ofNat i - Int.ofNat (n + (d + d + e)) by
    show Int.ofNat i - (Int.ofNat n + (Int.ofNat d + Int.ofNat e)) - Int.ofNat d = Int.ofNat i - (Int.ofNat n + (Int.ofNat d + Int.ofNat d + Int.ofNat e)); lib_int)) _

theorem ofNat_sub (a b : Nat) (h : b ≤ a) : Int.ofNat (a - b) = Int.ofNat a - Int.ofNat b := by
  obtain ⟨e, he⟩ := LibMacMahon.exists_add h
  rw [he, LibNatSub.add_sub_l]
  show Int.ofNat e = Int.ofNat b + Int.ofNat e - Int.ofNat b
  lib_int

theorem zs_neg (F : Int → R) (n : Nat) : zs K (fun x => F (- x)) n = zs K F n := by
  unfold zs
  rw [sum_rev K (fun i => F (Int.ofNat i - Int.ofNat n)) (n + n)]
  exact sum_ext_mem (toSemi K) _ _ _ (fun i hi => congrArg F (by
    have hi' : i ≤ n + n := Nat.le_of_lt_succ (LibBinom.mem_rng hi)
    rw [ofNat_sub (n + n) i hi']
    show -(Int.ofNat i - Int.ofNat n) = Int.ofNat n + Int.ofNat n - Int.ofNat i - Int.ofNat n
    lib_int))

theorem zs_swap (G : Int → Int → R) (n m : Nat) :
    zs K (fun x => zs K (fun y => G x y) m) n = zs K (fun y => zs K (fun x => G x y) n) m := by
  unfold zs
  exact sum_swap (toSemi K) _ _ _

theorem supp_mono (F : Int → R) (n e : Nat) (hS : Supp K F n) : Supp K F (n + e) := by
  intro i
  rw [show n + e + 1 + i = n + 1 + (e + i) by lib_nat]
  exact hS (e + i)

end LibZSum

#print axioms LibZSum.zs_window
#print axioms LibZSum.zs_extend
#print axioms LibZSum.zs_shift_pos
#print axioms LibZSum.zs_shift_neg
#print axioms LibZSum.zs_neg
#print axioms LibZSum.zs_swap

#print axioms LibZSum.sum_zero_of
#print axioms LibZSum.sum_shift_zero
#print axioms LibZSum.ofNat_sub
#print axioms LibZSum.supp_mono

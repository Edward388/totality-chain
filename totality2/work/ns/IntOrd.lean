/-
  ns/IntOrd.lean — T37 cycle 689 (goal G402): the integers as an ordered ring (DyadicSmallGlobal.OrdR) without
  axioms, so that the ordered-ring theorems of the dyadic model (small_data_global, DyadicLargeData.cn_large_data)
  apply to integer data.

  Lean 4 core plus lib/IntRing (LibInt.intR, int_noZD, lib_int). nn x := ∃ n : Nat, x = ofNat n.
    nn_or_neg   every integer z has nn z or nn (−z)
    intOrd      OrdR LibInt.intR (cone, total, antisymmetric, no zero divisors)
    int_large_data   DyadicLargeData.cn_large_data for integer data (CN dyadic model over ℤ)
-/
import ns.DyadicLargeData
import lib.IntRing

namespace IntOrd
open DetChain NSChain DyadicSmallGlobal LibInt

def NN (x : Int) : Prop := ∃ n : Nat, x = Int.ofNat n

theorem nn_or_neg : ∀ z : Int, NN z ∨ NN (-z)
  | Int.ofNat m => Or.inl ⟨m, rfl⟩
  | Int.negSucc m => Or.inr ⟨m + 1, rfl⟩

theorem nn_sq' : ∀ x : Int, NN (x * x)
  | Int.ofNat m => ⟨m * m, rfl⟩
  | Int.negSucc m => ⟨(m + 1) * (m + 1), rfl⟩

def intCone : Cone intR where
  nn := NN
  nn_zero := ⟨0, rfl⟩
  nn_add := fun x y hx hy => by
    cases hx with
    | intro m hm => cases hy with
      | intro n hn => exact ⟨m + n, by rw [hm, hn]; rfl⟩
  nn_mul := fun x y hx hy => by
    cases hx with
    | intro m hm => cases hy with
      | intro n hn => exact ⟨m * n, by rw [hm, hn]; rfl⟩
  nn_sq := nn_sq'

theorem nat_add_eq_zero : ∀ m n : Nat, m + n = 0 → m = 0
  | 0, _, _ => rfl
  | _ + 1, 0, h => Nat.noConfusion h
  | _ + 1, _ + 1, h => Nat.noConfusion h

theorem int_total (x y : Int) : Le intR intCone x y ∨ Le intR intCone y x := by
  cases nn_or_neg (y + -x) with
  | inl h => exact Or.inl ⟨y + -x, h, show x + (y + -x) = y by lib_int⟩
  | inr h => exact Or.inr ⟨-(y + -x), h, show y + -(y + -x) = x by lib_int⟩

theorem int_antisym (x y : Int) (h1 : Le intR intCone x y) (h2 : Le intR intCone y x) : x = y := by
  cases h1 with
  | intro d hd => cases h2 with
    | intro e he =>
      have e1 : x + d = y := hd.2
      have e2 : y + e = x := he.2
      have s : d + e = 0 := by
        have t : x + (d + e) = x := by
          rw [show x + (d + e) = (x + d) + e by lib_int, e1, e2]
        rw [show d + e = (x + (d + e)) + -x by lib_int, t]
        lib_int
      cases hd.1 with
      | intro m hm => cases he.1 with
        | intro n hn =>
          rw [hm, hn] at s
          have m0 : m = 0 := nat_add_eq_zero m n (Int.ofNat.inj s)
          rw [← e1, hm, m0]
          show x = x + 0
          lib_int

def intOrd : OrdR intR where
  toCone := intCone
  total := int_total
  antisym := int_antisym
  noZD := int_noZD

open DyadicHs DyadicCN DyadicLarge DyadicLargeCN DyadicLargeEnergy DyadicLargeData in
theorem int_large_data (w c k M : Nat → Int) (a : Nat → Nat → Int) (h nu A : Int) (n0 N : Nat)
    (hh : NN h) (hnu : NN nu) (hk : ∀ n, NN (k n)) (hw : ∀ n, NN (w n))
    (h0 : ∀ t, a t 0 = 0) (hz : ∀ t n, N + 1 ≤ n → a t n = 0)
    (step : ∀ t n, intR.add (a (t + 1) (n + 1)) (intR.neg (a t (n + 1)))
      = intR.mul h (intR.add (intR.neg (intR.mul nu (intR.mul (k (n + 1)) (intR.add (a (t + 1) (n + 1)) (a t (n + 1))))))
          (dyN intR c (fun i => intR.add (a (t + 1) i) (a t i)) n)))
    (hq : ∀ n, NN (qq intR w c n))
    (hcrit : ∀ n, n0 ≤ n → intR.mul (qq intR w c n) (M n) = intR.mul nu (intR.mul (w n) (k n)))
    (hA2 : Le intR intCone (four intR (E0 intR a N)) (intR.mul A A)) (hAnn : NN A)
    (hM : ∀ n, n0 ≤ n → Le intR intCone A (M n)) :
    ∀ t, Le intR intCone (Ew intR w (a t) N)
      (intR.add (Ew intR w (a 0) N) (sumN intR (fun _ => intR.mul h (headB intR w c (four intR (E0 intR a N)) A n0 N)) t)) :=
  cn_large_data intR intOrd w c k M a h nu A n0 N hh hnu hk hw h0 hz step hq hcrit hA2 hAnn hM

end IntOrd

#print axioms IntOrd.nn_or_neg
#print axioms IntOrd.nn_sq'
#print axioms IntOrd.nat_add_eq_zero
#print axioms IntOrd.int_total
#print axioms IntOrd.int_antisym
#print axioms IntOrd.intOrd
#print axioms IntOrd.int_large_data

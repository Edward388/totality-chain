/-
  ns/RealArch.lean — T37 cycle 1870 (goal G860c, generic part): in an ordered ring with inverses where every element
  is below some n·1 (Archimedean), a halving rate D·(1/2)^j gives the Archimedean choice of RealBridge:
    pwr_mul2      aⁿ·bⁿ = (ab)ⁿ
    pwr_one'      1ⁿ = 1
    cast_le_pow   1 ≤ 2ⁿ and n·1 ≤ 2ⁿ
    arch_half     for every e > 0 some q, N with q + q ≤ e and D·hᴺ ≤ q²   (h·2 = 1, q = e·h)
    cauchy_half   (s_{j+J} − s_j)² ≤ D·hʲ for all j, J  ⇒  s is Cauchy (lib/CauchySeq)
  The Archimedean hypothesis for ℚ itself is G860c2.
  Lean 4 core plus ns/RealBridge, ns/EnstGronwall, ns/DyadicLarge, ns/RatModel.
-/
import ns.RealBridge
import ns.EnstGronwall
import ns.DyadicLarge
import ns.RatModel

namespace RealArch
open DetChain NSChain DyadicSmallGlobal LibRing LibCS LibGron LibCauchy RealBridge EnstGronwall DyadicLarge

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

def tw : R := K.add K.one K.one

theorem pwr_mul2 (a b : R) : ∀ n, K.mul (pwr K a n) (pwr K b n) = pwr K (K.mul a b) n
  | 0 => by show K.mul K.one K.one = K.one; lib_ring
  | n + 1 => by
    show K.mul (K.mul a (pwr K a n)) (K.mul b (pwr K b n)) = K.mul (K.mul a b) (pwr K (K.mul a b) n)
    rw [← pwr_mul2 a b n]; lib_ring

theorem pwr_one' : ∀ n, pwr K K.one n = K.one
  | 0 => rfl
  | n + 1 => by
    show K.mul K.one (pwr K K.one n) = K.one
    rw [pwr_one' n]; lib_ring

theorem cast_le_pow : ∀ n, Le K O.toCone K.one (pwr K (tw K) n) ∧ Le K O.toCone (castN K n) (pwr K (tw K) n)
  | 0 => ⟨le_refl' K O.toCone _, ⟨K.one, RatModel.nn_one' K O.toCone, by show K.add K.zero K.one = K.one; lib_ring⟩⟩
  | n + 1 => by
    cases cast_le_pow n with
    | intro h1 h2 =>
      cases h1 with
      | intro d1 hd1 =>
        cases h2 with
        | intro d2 hd2 =>
          constructor
          · refine ⟨K.add (pwr K (tw K) n) d1, O.nn_add _ _ (pwr_nn K O _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone)
              (RatModel.nn_one' K O.toCone)) n) hd1.1, ?_⟩
            show K.add K.one (K.add (pwr K (tw K) n) d1) = K.mul (tw K) (pwr K (tw K) n)
            rw [← hd1.2]; unfold tw; lib_ring
          · refine ⟨K.add d1 d2, O.nn_add _ _ hd1.1 hd2.1, ?_⟩
            show K.add (K.add K.one (castN K n)) (K.add d1 d2) = K.mul (tw K) (pwr K (tw K) n)
            calc K.add (K.add K.one (castN K n)) (K.add d1 d2)
                = K.add (K.add K.one d1) (K.add (castN K n) d2) := by lib_ring
              _ = K.add (pwr K (tw K) n) (pwr K (tw K) n) := by rw [hd1.2, hd2.2]
              _ = K.mul (tw K) (pwr K (tw K) n) := by unfold tw; lib_ring

variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
theorem arch_half (arch : ∀ x, ∃ n, Le K O.toCone x (castN K n)) (D hh : R) (hhn : O.nn hh)
    (hh2 : K.mul hh (tw K) = K.one) :
    ∀ e, PosE K (posO K O) e → ∃ q N, O.nn q ∧ Le K O.toCone (K.add q q) e
      ∧ Le K O.toCone (K.mul D (pwr K hh N)) (K.mul q q) := by
  intro e he
  have hen : O.nn e := he.1
  have hE0 : K.mul (K.mul e e) (K.mul hh hh) ≠ K.zero := by
    intro z
    cases O.noZD _ _ z with
    | inl a =>
      cases O.noZD _ _ a with
      | inl b => exact he.2 b
      | inr b => exact he.2 b
    | inr a =>
      have hz : hh = K.zero := by
        cases O.noZD _ _ a with
        | inl b => exact b
        | inr b => exact b
      apply h10
      rw [← hh2, hz]; lib_ring
  have hEn : O.nn (K.mul (K.mul e e) (K.mul hh hh)) := O.nn_mul _ _ (O.nn_sq e) (O.nn_sq hh)
  have hy := mul_inv _ hE0
  cases arch (K.mul D (inv (K.mul (K.mul e e) (K.mul hh hh)))) with
  | intro n hn =>
    have h := le_trans' K O.toCone _ _ _ hn (cast_le_pow K O n).2
    have m1 := le_mul_nn K O.toCone (pwr K hh n) _ _ (pwr_nn K O hh hhn n)
      (le_mul_nn K O.toCone (K.mul (K.mul e e) (K.mul hh hh)) _ _ hEn h)
    have e1 : K.mul (pwr K hh n) (K.mul (K.mul (K.mul e e) (K.mul hh hh)) (K.mul D (inv (K.mul (K.mul e e) (K.mul hh hh)))))
        = K.mul D (pwr K hh n) := by
      calc _ = K.mul (K.mul D (pwr K hh n)) (K.mul (K.mul (K.mul e e) (K.mul hh hh)) (inv (K.mul (K.mul e e) (K.mul hh hh)))) := by
            lib_ring
        _ = K.mul D (pwr K hh n) := by rw [hy]; lib_ring
    have e2 : K.mul (pwr K hh n) (K.mul (K.mul (K.mul e e) (K.mul hh hh)) (pwr K (tw K) n)) = K.mul (K.mul e hh) (K.mul e hh) := by
      calc _ = K.mul (K.mul (K.mul e e) (K.mul hh hh)) (K.mul (pwr K hh n) (pwr K (tw K) n)) := by lib_ring
        _ = K.mul (K.mul (K.mul e e) (K.mul hh hh)) K.one := by rw [pwr_mul2, hh2, pwr_one']
        _ = K.mul (K.mul e hh) (K.mul e hh) := by lib_ring
    rw [e1, e2] at m1
    refine ⟨K.mul e hh, n, O.nn_mul _ _ hen hhn, ⟨K.zero, O.nn_zero, ?_⟩, m1⟩
    calc K.add (K.add (K.mul e hh) (K.mul e hh)) K.zero = K.mul e (K.mul hh (tw K)) := by unfold tw; lib_ring
      _ = e := by rw [hh2]; lib_ring

include mul_inv h10 in
theorem cauchy_half (arch : ∀ x, ∃ n, Le K O.toCone x (castN K n)) (D hh : R) (hhn : O.nn hh)
    (hh2 : K.mul hh (tw K) = K.one) (s : Nat → R)
    (hb : ∀ j J, Le K O.toCone (K.mul (sub K (s (j + J)) (s j)) (sub K (s (j + J)) (s j))) (K.mul D (pwr K hh j))) :
    Cauchy K (posO K O) s :=
  cauchy_of_sq_rate K O s (fun j => K.mul D (pwr K hh j)) hb (arch_half K O inv mul_inv h10 arch D hh hhn hh2)

end Gen
end RealArch

#print axioms RealArch.pwr_mul2
#print axioms RealArch.pwr_one'
#print axioms RealArch.cast_le_pow
#print axioms RealArch.arch_half
#print axioms RealArch.cauchy_half

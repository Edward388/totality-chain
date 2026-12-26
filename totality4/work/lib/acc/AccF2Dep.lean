/-
  lib/acc/AccF2Dep.lean — T46 shared library, P vs NP cell 5' (round 1308, linear dependency over F2 as XOR sums).
  dep_f2: r + 1 Boolean vectors A i (i < r + 1) of length r have a nonempty subset x whose XOR sum is zero in every
  coordinate (xs from AccF2Alt). From AccDepModP.dep_modp at p = 2 (prime1_one), through natS over rng = sumN
  (natS_rng) and the mod-2 / XOR bridge AccWinAlt.md2_sum.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDepModP
import lib.acc.AccWinAlt
import lib.acc.AccBBR
namespace LibAccF2Dep
open LibMod (md)
open LibAccCoverB (sumN)
open LibAccDepModP (natS dep_modp)
open LibAccF2Alt (xs)
open LibAccWinAlt (od md2_sum)

theorem natS_app (f : Nat → Nat) (b : List Nat) : ∀ a : List Nat, natS f (a ++ b) = natS f a + natS f b
  | [] => (Nat.zero_add _).symm
  | i :: a => by show f i + natS f (a ++ b) = f i + natS f a + natS f b; rw [natS_app f b a, Nat.add_assoc]

theorem natS_rng (f : Nat → Nat) : ∀ n : Nat, natS f (LibSum.rng n) = sumN f n
  | 0 => rfl
  | n + 1 => by
    show natS f (LibSum.rng n ++ [n]) = sumN f n + f n
    rw [natS_app, natS_rng f n]; show sumN f n + (f n + 0) = sumN f n + f n; rw [Nat.add_zero]

theorem od_cond (b : Bool) : od (cond b 1 0) = b := by cases b <;> rfl

theorem lt2 (c : Nat) (h : c < 2) : c = cond (Nat.beq c 1) 1 0 := by
  match c, h with
  | 0, _ => rfl
  | 1, _ => rfl
  | c + 2, h => exact absurd h (Nat.not_lt_of_le (Nat.le_add_left 2 c))

theorem sumN_congr (f g : Nat → Nat) (h : ∀ p, f p = g p) : ∀ S : Nat, sumN f S = sumN g S
  | 0 => rfl
  | S + 1 => by show sumN f S + f S = sumN g S + g S; rw [sumN_congr f g h S, h S]

/-- **dep_f2.** -/
theorem dep_f2 (r : Nat) (A : Nat → Nat → Bool) :
    ∃ x : Nat → Bool, (∃ i, i < r + 1 ∧ x i = true) ∧ ∀ j, j < r → xs (fun i => x i && A i j) (r + 1) = false := by
  obtain ⟨c, hc, ⟨i0, hi0, hc0⟩, hz⟩ := dep_modp 1 (Nat.le_refl 1) LibAccBBR.prime1_one r (fun i j => cond (A i j) 1 0)
  refine ⟨fun i => Nat.beq (c i) 1, ⟨i0, hi0, ?_⟩, fun j hj => ?_⟩
  · have e := lt2 (c i0) (hc i0)
    cases hb : Nat.beq (c i0) 1
    · rw [hb] at e; exact absurd e hc0
    · exact hb
  · have e := hz j hj
    rw [natS_rng, sumN_congr _ (fun i => cond (Nat.beq (c i) 1) 1 0 * cond (A i j) 1 0)
      (fun i => by rw [← lt2 (c i) (hc i)]) (r + 1), md2_sum] at e
    have e2 : xs (fun i => Nat.beq (c i) 1 && od (cond (A i j) 1 0)) (r + 1) = false := by
      generalize xs (fun i => Nat.beq (c i) 1 && od (cond (A i j) 1 0)) (r + 1) = z at e
      cases z
      · rfl
      · exact Nat.noConfusion e
    rw [LibAccF2Alt.xs_congr _ (fun i => Nat.beq (c i) 1 && A i j) (r + 1) (fun i _ => by rw [od_cond])] at e2
    exact e2

end LibAccF2Dep

#print axioms LibAccF2Dep.natS_app
#print axioms LibAccF2Dep.natS_rng
#print axioms LibAccF2Dep.od_cond
#print axioms LibAccF2Dep.lt2
#print axioms LibAccF2Dep.sumN_congr
#print axioms LibAccF2Dep.dep_f2

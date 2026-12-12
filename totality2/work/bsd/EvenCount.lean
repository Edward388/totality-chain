/-
  bsd/EvenCount.lean — T39 cycle 124: #E_n(F_p) is even for y² = x³ + Dx with three distinct roots.

  Lean 4 core plus bsd/SqCount (sq_count), bsd/Supersingular2 (legV_congr), QRChain (roots_le).
  For p = h + h + 1 prime and f(x) = x³ + Dx having the three distinct roots 0, r, s in [0, p)
  (D ≡ −n², r = ⟨n⟩, s = p − r for the congruent curves), and no other:
    legV_split    legV(c) = [c ≡ 0] + 2k                 (values 1 / 0, 2)
    count_even    #{x : f(x) ≡ 0} = 3  ⇒  #{(x,y) : y² = f(x)} + 1 is even   (rational 2-torsion E[2])
  (the root count = 3 for D ≡ −n², p ∤ 2n is the next piece)
-/
import bsd.SqCount
import bsd.Supersingular2
import lib.Semi

namespace EvenCount
open FTAChain FrobChain QRChain ESChain SqCount Supersingular2

def par2 (n : Nat) : Nat := n % 2

/-- odd indicator of legV: 1 iff legV = 1 iff c ≡ 0 -/
def zi (p c : Nat) : Nat := if rem p c = 0 then 1 else 0

theorem legV_split (p c : Nat) : ∃ k, legV p c = zi p c + 2 * k := by
  unfold legV zi
  by_cases h : rem p c = 0
  · exact ⟨0, by rw [ite_eq_left h, ite_eq_left h]⟩
  · rw [Supersingular.ite_no _ _ _ h, Supersingular.ite_no _ _ _ h]
    cases legB p c
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

theorem sum_split (p : Nat) (f : Nat → Nat) : ∀ n, ∃ k, sumTo n (fun x => legV p (f x)) = sumTo n (fun x => zi p (f x)) + 2 * k
  | 0 => ⟨0, rfl⟩
  | n + 1 => by
    have ⟨k, hk⟩ := sum_split p f n
    have ⟨j, hj⟩ := legV_split p (f n)
    refine ⟨k + j, ?_⟩
    show sumTo n (fun x => legV p (f x)) + legV p (f n) = sumTo n (fun x => zi p (f x)) + zi p (f n) + 2 * (k + j)
    rw [hk, hj]; lib_nat

/-- With exactly three roots, the affine count is odd, so #E is even. -/
theorem count_even (h D : Nat) (hp : Pr (h + h + 1))
    (h3 : sumTo (h + h + 1) (fun x => zi (h + h + 1) (x * x * x + D * x)) = 3) :
    ∃ k, sumTo (h + h + 1) (fun x => sqCnt (h + h + 1) (x * x * x + D * x)) + 1 = 2 * k := by
  have e : sumTo (h + h + 1) (fun x => sqCnt (h + h + 1) (x * x * x + D * x))
      = sumTo (h + h + 1) (fun x => legV (h + h + 1) (x * x * x + D * x)) :=
    sum_ext _ _ _ (fun x _ => sq_count h _ hp)
  have ⟨k, hk⟩ := sum_split (h + h + 1) (fun x => x * x * x + D * x) (h + h + 1)
  refine ⟨k + 2, ?_⟩
  rw [e, hk, h3]; lib_nat

end EvenCount

#print axioms EvenCount.legV_split
#print axioms EvenCount.sum_split
#print axioms EvenCount.count_even

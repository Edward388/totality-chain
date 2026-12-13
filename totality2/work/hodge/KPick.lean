/-
  hodge/KPick.lean — HODGE goal HC-T1c-e4f (onto, lower case, choosing the depth): for a positive rational E and any
  rational B some natural number n has E·n ≥ B (ℚ is Archimedean, ns/RatArch.rat_arch, and E·E⁻¹ = 1,
  lib/RatField.mul_invQ). The lower-case angle bound uses it to pick the bisection depth k.
    k_pick     E ≥ 0, E ≠ 0  ⇒  ∃ n, E·n − B ≥ 0
    pw_one, pw_ge   2^k ≥ 1 and 2^k ≥ k   (pw of hodge/Bisect)
    k_pick2    E ≥ 0, E ≠ 0  ⇒  ∃ k, E·2^k − B ≥ 0
  Lean 4 core plus ns/RatArch, hodge/Bisect. Proofs by hand.
-/
import ns.RatArch
import hodge.Bisect

namespace KPick
open DetChain NSChain LibRing LibRat RatModel RatArch

/-- **Some multiple of a positive rational exceeds B.** -/
theorem k_pick (E B : Q) (hE : ratPos.nn E) (hE0 : E ≠ zeroQ) :
    ∃ n : Nat, ratPos.nn (ratR.add (ratR.mul E (castN ratR n)) (ratR.neg B)) := by
  obtain ⟨n, d, hd, he⟩ := rat_arch (ratR.mul B (invQ E))
  refine ⟨n, ?_⟩
  have h1 : ratR.mul E (invQ E) = ratR.one := mul_invQ E hE0
  have key : ratR.add (ratR.mul E (castN ratR n)) (ratR.neg B) = ratR.mul E d := by
    rw [← he]
    have e2 : ratR.add (ratR.mul E (ratR.add (ratR.mul B (invQ E)) d)) (ratR.neg B)
        = ratR.add (ratR.mul (ratR.mul E (invQ E)) B) (ratR.add (ratR.mul E d) (ratR.neg B)) := by lib_ring
    rw [e2, h1]
    lib_ring
  rw [key]
  exact ratPos.nn_mul _ _ hE hd

theorem pw_one : ∀ k : Nat, ratPos.nn (ratR.add (Bisect.pw k) (ratR.neg ratR.one))
  | 0 => by
    show ratPos.nn (ratR.add ratR.one (ratR.neg ratR.one))
    have e : ratR.add ratR.one (ratR.neg ratR.one) = ratR.zero := by lib_ring
    rw [e]
    exact ratPos.nn_zero
  | k + 1 => by
    show ratPos.nn (ratR.add (ratR.mul (ratR.add ratR.one ratR.one) (Bisect.pw k)) (ratR.neg ratR.one))
    have e : ratR.add (ratR.mul (ratR.add ratR.one ratR.one) (Bisect.pw k)) (ratR.neg ratR.one)
        = ratR.add (ratR.add (ratR.add (Bisect.pw k) (ratR.neg ratR.one)) (ratR.add (Bisect.pw k) (ratR.neg ratR.one)))
          ratR.one := by lib_ring
    rw [e]
    exact ratPos.nn_add _ _ (ratPos.nn_add _ _ (pw_one k) (pw_one k)) P1OctBox.one_nn

/-- **2^k ≥ k.** -/
theorem pw_ge : ∀ k : Nat, ratPos.nn (ratR.add (Bisect.pw k) (ratR.neg (castN ratR k)))
  | 0 => by
    show ratPos.nn (ratR.add ratR.one (ratR.neg ratR.zero))
    have e : ratR.add ratR.one (ratR.neg ratR.zero) = ratR.one := by lib_ring
    rw [e]
    exact P1OctBox.one_nn
  | k + 1 => by
    show ratPos.nn (ratR.add (ratR.mul (ratR.add ratR.one ratR.one) (Bisect.pw k))
      (ratR.neg (ratR.add ratR.one (castN ratR k))))
    have e : ratR.add (ratR.mul (ratR.add ratR.one ratR.one) (Bisect.pw k)) (ratR.neg (ratR.add ratR.one (castN ratR k)))
        = ratR.add (ratR.add (Bisect.pw k) (ratR.neg (castN ratR k))) (ratR.add (Bisect.pw k) (ratR.neg ratR.one)) := by
      lib_ring
    rw [e]
    exact ratPos.nn_add _ _ (pw_ge k) (pw_one k)

/-- **Some 2^k multiple of a positive rational exceeds B.** -/
theorem k_pick2 (E B : Q) (hE : ratPos.nn E) (hE0 : E ≠ zeroQ) :
    ∃ k : Nat, ratPos.nn (ratR.add (ratR.mul E (Bisect.pw k)) (ratR.neg B)) := by
  obtain ⟨n, h⟩ := k_pick E B hE hE0
  refine ⟨n, ?_⟩
  have e : ratR.add (ratR.mul E (Bisect.pw n)) (ratR.neg B)
      = ratR.add (ratR.add (ratR.mul E (castN ratR n)) (ratR.neg B))
        (ratR.mul E (ratR.add (Bisect.pw n) (ratR.neg (castN ratR n)))) := by lib_ring
  rw [e]
  exact ratPos.nn_add _ _ h (ratPos.nn_mul _ _ hE (pw_ge n))

end KPick

#print axioms KPick.k_pick
#print axioms KPick.pw_one
#print axioms KPick.pw_ge
#print axioms KPick.k_pick2

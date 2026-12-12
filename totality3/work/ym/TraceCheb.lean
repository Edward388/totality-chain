/-
  ym/TraceCheb — T45, G35b-2 (step D2j): T_n(A) = S_n(tr A, −det A) for EVERY A, without case analysis: in the family
  A_s = (p₁, q₁; s + β, q₂) (β = p₂ + c) the difference T − S is a polynomial of degree ≤ n in s that vanishes at the
  IdThm points (where s + β is invertible, ConjComp.T_cheb), hence everywhere, in particular at s = −c.
  Lean 4 core only, no axioms.
-/
import ym.TPoly

namespace TraceCheb

open DetChain LibRing LibSum Homog HomogId IsPoly MatTrace ChebSum ConjComp TPoly

variable {R : Type} (K : CRing R)

theorem trace_cheb (n : Nat) (pts : List R) (hI : IdThm K n pts) (A : M2 R) (c : R)
    (hinv : ∀ x, x ∈ pts → ∃ w, K.mul (ps K (K.add A.p2 c) x) w = K.one) :
    T K A n = S K (tr K A) (K.neg (det K A)) n := by
  let β := K.add A.p2 c
  -- G(s) = T(A_s) + (−1)·S(tr, q₁ s + (q₁β − p₁q₂))
  have hG : IsPoly K n (fun s => K.add (T K (As K A.p1 A.q1 β A.q2 s) n)
      (K.mul (K.neg K.one) (S K (tr K A) (K.add (K.mul A.q1 s) (K.add (K.mul A.q1 β) (K.neg (K.mul A.p1 A.q2)))) n))) :=
    poly_add K (T_poly K A.p1 A.q1 β A.q2 n) (poly_smul K (K.neg K.one) (S_poly K (tr K A) A.q1 _ n))
  have he : ∀ s, K.neg (det K (As K A.p1 A.q1 β A.q2 s))
      = K.add (K.mul A.q1 s) (K.add (K.mul A.q1 β) (K.neg (K.mul A.p1 A.q2))) := fun s => by
    unfold det As ps; dsimp only; lib_ring
  have ht : ∀ s, tr K (As K A.p1 A.q1 β A.q2 s) = tr K A := fun s => rfl
  have hz : ∀ x, x ∈ pts → K.add (T K (As K A.p1 A.q1 β A.q2 x) n)
      (K.mul (K.neg K.one) (S K (tr K A) (K.add (K.mul A.q1 x) (K.add (K.mul A.q1 β) (K.neg (K.mul A.p1 A.q2)))) n)) = K.zero := by
    intro x hx
    obtain ⟨w, hw⟩ := hinv x hx
    rw [T_cheb K n pts hI (As K A.p1 A.q1 β A.q2 x) w hw, he, ht]; lib_ring
  have g := poly_zero K pts hI hG hz (K.neg c)
  have hA : As K A.p1 A.q1 β A.q2 (K.neg c) = A := by
    unfold As ps
    cases A with
    | mk p1 q1 p2 q2 => dsimp only; congr 1; show K.add (K.mul K.one (K.neg c)) (K.add p2 c) = p2; lib_ring
  have hS : K.add (K.mul A.q1 (K.neg c)) (K.add (K.mul A.q1 β) (K.neg (K.mul A.p1 A.q2))) = K.neg (det K A) := by
    unfold det; show _ = K.neg (K.add (K.mul A.p1 A.q2) (K.neg (K.mul A.q1 A.p2)))
    show K.add (K.mul A.q1 (K.neg c)) (K.add (K.mul A.q1 (K.add A.p2 c)) (K.neg (K.mul A.p1 A.q2))) = _; lib_ring

  rw [hA, hS] at g
  have : T K A n = K.add (K.add (T K A n) (K.mul (K.neg K.one) (S K (tr K A) (K.neg (det K A)) n)))
      (S K (tr K A) (K.neg (det K A)) n) := by lib_ring
  rw [this, g, K.zero_add]

end TraceCheb

#print axioms TraceCheb.trace_cheb

/-
  hodge/NegLambda.lean — T41 (goal G529b, piece a, step 2b): the eigenvalue of hodge/NegEigen for the Maillet
  entries a(k) = 2γ_k − P (γ_k the residues in discrete-log order, P = p), over a commutative ring. For ζ^q = −1:
    sum_sub     Σ_{k<n} (f k − g k) = Σ f − Σ g
    lam_split   λ_ζ = 2·Σ_{k<q} ζ^k γ_k − P·Σ_{k<q} ζ^k
    lam_gamma   (1 − ζ)·λ_ζ = 2·(1 − ζ)·Σ_{k<q} ζ^k γ_k − 2P,
  so λ_ζ ≠ 0 exactly when (1 − ζ)·Σ ζ^k γ_k ≠ P, the Bernoulli-number form B_{1,χ̄} ≠ 0 (χ(g^k) = ζ^k).
  Lean 4 core plus hodge/NegOrth.
-/
import hodge.NegOrth

namespace NegLambda
open DetChain NSChain LibRing

section Gen
variable {R : Type} (K : CRing R)

theorem sum_sub (f g : Nat → R) : ∀ n,
    sumN K (fun k => K.add (f k) (K.neg (g k))) n = K.add (sumN K f n) (K.neg (sumN K g n))
  | 0 => by show K.zero = K.add K.zero (K.neg K.zero); lib_ring
  | n + 1 => by
    show K.add (sumN K (fun k => K.add (f k) (K.neg (g k))) n) (K.add (f n) (K.neg (g n)))
      = K.add (K.add (sumN K f n) (f n)) (K.neg (K.add (sumN K g n) (g n)))
    rw [sum_sub f g n]
    generalize sumN K f n = A
    generalize sumN K g n = B
    lib_ring

theorem lam_split (q : Nat) (z P : R) (γ : Nat → R) :
    sumN K (fun k => K.mul (pw K z k) (K.add (K.add (γ k) (γ k)) (K.neg P))) q
      = K.add (K.add (sumN K (fun k => K.mul (pw K z k) (γ k)) q) (sumN K (fun k => K.mul (pw K z k) (γ k)) q))
          (K.neg (K.mul P (sumN K (fun k => pw K z k) q))) := by
  have e1 := NegEigen.sum_congr K (fun k => K.mul (pw K z k) (K.add (K.add (γ k) (γ k)) (K.neg P)))
    (fun k => K.add (K.add (K.mul (pw K z k) (γ k)) (K.mul (pw K z k) (γ k))) (K.neg (K.mul P (pw K z k))))
    (fun k => by
      show K.mul (pw K z k) (K.add (K.add (γ k) (γ k)) (K.neg P))
        = K.add (K.add (K.mul (pw K z k) (γ k)) (K.mul (pw K z k) (γ k))) (K.neg (K.mul P (pw K z k)))
      generalize pw K z k = w
      lib_ring) q
  rw [e1, sum_sub K (fun k => K.add (K.mul (pw K z k) (γ k)) (K.mul (pw K z k) (γ k))) (fun k => K.mul P (pw K z k)) q,
    ← NegEigen.sum_mul K P (fun k => pw K z k) q]
  have e2 : ∀ n, sumN K (fun k => K.add (K.mul (pw K z k) (γ k)) (K.mul (pw K z k) (γ k))) n
      = K.add (sumN K (fun k => K.mul (pw K z k) (γ k)) n) (sumN K (fun k => K.mul (pw K z k) (γ k)) n) := by
    intro n
    induction n with
    | zero => show K.zero = K.add K.zero K.zero; lib_ring
    | succ n ih =>
      show K.add (sumN K (fun k => K.add (K.mul (pw K z k) (γ k)) (K.mul (pw K z k) (γ k))) n)
          (K.add (K.mul (pw K z n) (γ n)) (K.mul (pw K z n) (γ n)))
        = K.add (K.add (sumN K (fun k => K.mul (pw K z k) (γ k)) n) (K.mul (pw K z n) (γ n)))
            (K.add (sumN K (fun k => K.mul (pw K z k) (γ k)) n) (K.mul (pw K z n) (γ n)))
      rw [ih]
      generalize sumN K (fun k => K.mul (pw K z k) (γ k)) n = S
      generalize K.mul (pw K z n) (γ n) = t
      lib_ring
  rw [e2]

/-- **The eigenvalue in Bernoulli form**: (1 − ζ)λ_ζ = 2(1 − ζ)Σ ζ^k γ_k − 2P. -/
theorem lam_gamma (q : Nat) (z P : R) (γ : Nat → R) (hz : pw K z q = K.neg K.one) :
    K.mul (K.add K.one (K.neg z)) (sumN K (fun k => K.mul (pw K z k) (K.add (K.add (γ k) (γ k)) (K.neg P))) q)
      = K.add (K.mul (K.add K.one K.one) (K.mul (K.add K.one (K.neg z)) (sumN K (fun k => K.mul (pw K z k) (γ k)) q)))
          (K.neg (K.mul (K.add K.one K.one) P)) := by
  rw [lam_split K q z P γ]
  have g := NegOrth.geo_neg K q z hz
  have e : K.mul (K.add K.one (K.neg z))
      (K.add (K.add (sumN K (fun k => K.mul (pw K z k) (γ k)) q) (sumN K (fun k => K.mul (pw K z k) (γ k)) q))
        (K.neg (K.mul P (sumN K (fun k => pw K z k) q))))
      = K.add (K.mul (K.add K.one K.one) (K.mul (K.add K.one (K.neg z)) (sumN K (fun k => K.mul (pw K z k) (γ k)) q)))
          (K.neg (K.mul P (K.mul (K.add K.one (K.neg z)) (sumN K (fun k => pw K z k) q)))) := by
    generalize sumN K (fun k => K.mul (pw K z k) (γ k)) q = S
    generalize sumN K (fun k => pw K z k) q = G
    lib_ring
  rw [e, g]
  lib_ring

end Gen
end NegLambda

#print axioms NegLambda.sum_sub
#print axioms NegLambda.lam_split
#print axioms NegLambda.lam_gamma

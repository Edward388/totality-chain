/-
  lib/FinProb.lean — T46 shared library, cycle 115: finite probability — Markov and Chebyshev inequalities (counting form, no division).

  Over an ordered ring (K, P) and a finite list l (sample space; equal weights), events given by a Bool predicate p:
    cntK p l                 #{x ∈ l : p x} (in K)
    sum_ind_le               p x = true ⇒ a ≤ f x, f ≥ 0 ⇒ a · #{p} ≤ Σ f        (Markov)
    chebyshev                p x = true ⇒ a² ≤ (f x − μ)² ⇒ a² · #{p} ≤ Σ (f − μ)²   (Chebyshev)
    var_identity             Σ (f − μ)² = Σ f² − 2μ Σ f + |l| μ²   (ring identity)
  (Priority (f): finite probability. Over a field, dividing both sides by |l| gives the form P(A) ≤ E[f]/a.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Gronwall
import lib.Sum

namespace LibFinProb
open DetChain LibRing LibCS LibGron LibSum

variable {R : Type} (K : CRing R) (P : Pos K) {A : Type}

def ind (b : Bool) : R := cond b K.one K.zero

def cntK (p : A → Bool) (l : List A) : R := sum (toSemi K) (fun x => ind K (p x)) l

theorem sum_le' {f g : A → R} (h : ∀ x, le K P (f x) (g x)) : ∀ l : List A,
    le K P (sum (toSemi K) f l) (sum (toSemi K) g l)
  | [] => le_refl K P _
  | x :: l => by
    show le K P (K.add (f x) (sum (toSemi K) f l)) (K.add (g x) (sum (toSemi K) g l))
    exact le_add2 K P (h x) (sum_le' h l)

/-- **Markov (counting form).** -/
theorem markov (f : A → R) (p : A → Bool) (a : R) (hf : ∀ x, P.nn (f x))
    (hp : ∀ x, p x = true → le K P a (f x)) (l : List A) :
    le K P (K.mul a (cntK K p l)) (sum (toSemi K) f l) := by
  have pt : ∀ x, le K P (K.mul a (ind K (p x))) (f x) := by
    intro x
    cases h : p x with
    | true =>
      show le K P (K.mul a K.one) (f x)
      rw [show K.mul a K.one = a by lib_ring]; exact hp x h
    | false =>
      show le K P (K.mul a K.zero) (f x)
      unfold le; rw [show sub K (f x) (K.mul a K.zero) = f x by lib_ring]; exact hf x
  have := sum_le' K P pt l
  unfold cntK
  rw [show K.mul a (sum (toSemi K) (fun x => ind K (p x)) l) = (toSemi K).mul a (sum (toSemi K) (fun x => ind K (p x)) l) from rfl,
    mul_sum]
  exact this

/-- **Chebyshev (counting form).** -/
theorem chebyshev (f : A → R) (μ a : R) (p : A → Bool)
    (hp : ∀ x, p x = true → le K P (K.mul a a) (K.mul (sub K (f x) μ) (sub K (f x) μ))) (l : List A) :
    le K P (K.mul (K.mul a a) (cntK K p l)) (sum (toSemi K) (fun x => K.mul (sub K (f x) μ) (sub K (f x) μ)) l) :=
  markov K P (fun x => K.mul (sub K (f x) μ) (sub K (f x) μ)) p (K.mul a a) (fun x => P.nn_sq _) hp l

/-- **Variance identity.** Σ (f − μ)² = Σ f² − 2μ Σ f + |l| μ². -/
theorem var_identity (f : A → R) (μ : R) : ∀ l : List A,
    sum (toSemi K) (fun x => K.mul (sub K (f x) μ) (sub K (f x) μ)) l
      = K.add (K.add (sum (toSemi K) (fun x => K.mul (f x) (f x)) l)
          (K.neg (K.mul (K.add μ μ) (sum (toSemi K) f l))))
          (K.mul (castN K l.length) (K.mul μ μ))
  | [] => by show K.zero = K.add (K.add K.zero (K.neg (K.mul (K.add μ μ) K.zero))) (K.mul K.zero (K.mul μ μ)); lib_ring
  | x :: l => by
    show K.add (K.mul (sub K (f x) μ) (sub K (f x) μ)) (sum (toSemi K) _ l)
      = K.add (K.add (K.add (K.mul (f x) (f x)) (sum (toSemi K) (fun x => K.mul (f x) (f x)) l))
          (K.neg (K.mul (K.add μ μ) (K.add (f x) (sum (toSemi K) f l)))))
          (K.mul (K.add K.one (castN K l.length)) (K.mul μ μ))
    rw [var_identity f μ l]; lib_ring

end LibFinProb

#print axioms LibFinProb.markov
#print axioms LibFinProb.chebyshev
#print axioms LibFinProb.var_identity

#print axioms LibFinProb.sum_le'

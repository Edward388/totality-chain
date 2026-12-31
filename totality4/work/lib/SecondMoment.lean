/-
  lib/SecondMoment.lean — T46 shared library, cycle 245: second-moment inequality (counting form).

  positive cone (LibCS.Pos), finite sample list l, event p (Bool), support of f inside p (p x = false ⇒ f x = 0):
    second_moment   (Σ f)² ≤ #{p} · Σ f²
  (dividing by |l| over a field gives P(p) ≥ E[f]² / E[f²] — Paley–Zygmund / second moment method. Companion of LibFinProb (Markov, Chebyshev).)
  Lean 4 core only, no axioms.
-/
import lib.FinProb

namespace LibSecondMoment
open DetChain LibRing LibCS LibGron LibSum LibFinProb

variable {R : Type} (K : CRing R) (P : Pos K) {A : Type}

def pairs (p : A → Bool) (f : A → R) (l : List A) : List (R × R) := l.map (fun x => (ind K (p x), f x))

theorem ind_sq (b : Bool) : K.mul (ind K b) (ind K b) = ind K b := by
  cases b
  · show K.mul K.zero K.zero = K.zero; lib_ring
  · show K.mul K.one K.one = K.one; lib_ring

theorem sA_pairs (p : A → Bool) (f : A → R) : ∀ l : List A, sA K (pairs K p f l) = cntK K p l
  | [] => rfl
  | x :: l => by
    show K.add (K.mul (ind K (p x)) (ind K (p x))) (sA K (pairs K p f l)) = K.add (ind K (p x)) (cntK K p l)
    rw [ind_sq, sA_pairs p f l]

theorem sB_pairs (p : A → Bool) (f : A → R) : ∀ l : List A, sB K (pairs K p f l) = sum (toSemi K) (fun x => K.mul (f x) (f x)) l
  | [] => rfl
  | x :: l => by
    show K.add (K.mul (f x) (f x)) (sB K (pairs K p f l)) = K.add (K.mul (f x) (f x)) (sum (toSemi K) (fun x => K.mul (f x) (f x)) l)
    rw [sB_pairs p f l]

theorem sC_pairs (p : A → Bool) (f : A → R) (hs : ∀ x, p x = false → f x = K.zero) :
    ∀ l : List A, sC K (pairs K p f l) = sum (toSemi K) f l
  | [] => rfl
  | x :: l => by
    show K.add (K.mul (ind K (p x)) (f x)) (sC K (pairs K p f l)) = K.add (f x) (sum (toSemi K) f l)
    rw [sC_pairs p f hs l]
    cases hp : p x with
    | false => rw [hs x hp]; show K.add (K.mul K.zero K.zero) _ = K.add K.zero _; lib_ring
    | true => show K.add (K.mul K.one (f x)) _ = _; lib_ring

/-- **(Σ f)² ≤ #{p} · Σ f²** (support of f ⊆ p). -/
theorem second_moment (p : A → Bool) (f : A → R) (hs : ∀ x, p x = false → f x = K.zero) (l : List A) :
    le K P (K.mul (sum (toSemi K) f l) (sum (toSemi K) f l))
      (K.mul (cntK K p l) (sum (toSemi K) (fun x => K.mul (f x) (f x)) l)) := by
  have h := cauchy_schwarz K P (pairs K p f l)
  rw [sA_pairs, sB_pairs, sC_pairs K p f hs] at h
  exact h

end LibSecondMoment

#print axioms LibSecondMoment.ind_sq
#print axioms LibSecondMoment.sA_pairs
#print axioms LibSecondMoment.sC_pairs
#print axioms LibSecondMoment.second_moment

#print axioms LibSecondMoment.sB_pairs

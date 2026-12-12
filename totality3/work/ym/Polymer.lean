/-
  ym/Polymer — T45, cycle 6 (towards S2, the strong-coupling cluster bound): the polymer expansion.

  Write each plaquette weight as 1 + x_p (x_p = e^{−β(1 − Re U_p)} − 1 in the Wilson case, or the
  defect activity). In any commutative ring:
    subs l            all sublists of l (2^|l| of them)
    prod_one_add      Π_{p ∈ l} (1 + x_p) = Σ_{S ⊆ l} Π_{p ∈ S} x_p          (the expansion)
    len_subs          |subs l| = 2^|l|
    expand_through    the sublists that contain the first plaquette p0 sum to x_{p0} · Π_{rest} (1 + x_p)
  The bound S2 then needs: integration over links kills every S whose plaquettes do not form closed
  surfaces (YMChain.factor_sum at β = 0), and connected surfaces through a plaquette number ≤ 441^A
  (YMChain.surface_count). Those two steps are the remaining parts of S2.

  Lean 4 core only, proofs by hand, no axioms.
-/
import YMChain

namespace Polymer

open YMChain

variable {R : Type} (K : DetChain.CRing R)

def subs {A : Type} : List A → List (List A)
  | [] => [[]]
  | a :: l => subs l ++ (subs l).map (List.cons a)

def prodX {A : Type} (x : A → R) : List A → R
  | [] => K.one
  | a :: l => K.mul (x a) (prodX x l)

theorem sumK_app {A : Type} (f : A → R) : ∀ l m : List A, sumK K f (l ++ m) = K.add (sumK K f l) (sumK K f m)
  | [], m => (K.zero_add _).symm
  | a :: l, m => by
    show K.add (f a) (sumK K f (l ++ m)) = K.add (K.add (f a) (sumK K f l)) (sumK K f m)
    rw [sumK_app f l m, K.add_assoc]

theorem sumK_map' {A B : Type} (f : B → R) (g : A → B) : ∀ l : List A, sumK K f (l.map g) = sumK K (fun a => f (g a)) l
  | [] => rfl
  | a :: l => by
    show K.add (f (g a)) (sumK K f (l.map g)) = K.add (f (g a)) (sumK K (fun a => f (g a)) l)
    rw [sumK_map' f g l]

/-- **The polymer expansion.** -/
theorem prod_one_add {A : Type} (x : A → R) : ∀ l : List A,
    prodX K (fun p => K.add K.one (x p)) l = sumK K (prodX K x) (subs l)
  | [] => by
    show K.one = K.add K.one K.zero
    rw [DetChain.add_zero']
  | a :: l => by
    show K.mul (K.add K.one (x a)) (prodX K (fun p => K.add K.one (x p)) l)
      = sumK K (prodX K x) (subs l ++ (subs l).map (List.cons a))
    rw [sumK_app, sumK_map', prod_one_add x l, DetChain.right_distrib, K.one_mul]
    congr 1
    show K.mul (x a) (sumK K (prodX K x) (subs l)) = sumK K (fun S => K.mul (x a) (prodX K x S)) (subs l)
    exact mul_sumK K (x a) (prodX K x) (subs l)

theorem len_app' {A : Type} : ∀ l m : List A, (l ++ m).length = l.length + m.length
  | [], m => (Nat.zero_add _).symm
  | a :: l, m => by
    show (l ++ m).length + 1 = l.length + 1 + m.length
    rw [len_app' l m, Nat.add_right_comm]

theorem len_map'' {A B : Type} (g : A → B) : ∀ l : List A, (l.map g).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_map'' g l)

theorem len_subs {A : Type} : ∀ l : List A, (subs l).length = 2 ^ l.length
  | [] => rfl
  | a :: l => by
    show (subs l ++ (subs l).map (List.cons a)).length = 2 ^ (l.length + 1)
    rw [len_app', len_map'', len_subs l, Nat.pow_succ, Nat.mul_two]

/-- **Polymers through a fixed plaquette**: the terms containing `p0` sum to `x p0 · Π_rest (1 + x)`. -/
theorem expand_through {A : Type} (x : A → R) (p0 : A) (l : List A) :
    sumK K (prodX K x) ((subs l).map (List.cons p0)) = K.mul (x p0) (prodX K (fun p => K.add K.one (x p)) l) := by
  rw [sumK_map', prod_one_add K x l, mul_sumK]
  rfl

end Polymer

#print axioms Polymer.sumK_app
#print axioms Polymer.sumK_map'
#print axioms Polymer.prod_one_add
#print axioms Polymer.len_app'
#print axioms Polymer.len_map''
#print axioms Polymer.len_subs
#print axioms Polymer.expand_through

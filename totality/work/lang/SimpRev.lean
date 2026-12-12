/-
  lang/SimpRev — SC_MAP step S4b, toward graded commutativity of the cup product: the reversal of simplices
      (ρφ)(v0, …, vn) = φ(vn, …, v0)
  turns the Alexander–Whitney cup product around at the cochain level (no signs yet):
      ρ(φ ∪_p ψ) = ρψ ∪_q ρφ        on simplices of p + q + 1 vertices.
  With the signs ε_n = (−1)^{n(n+1)/2} (next piece) ρ becomes a cochain map, chain homotopic to the identity, which
  gives φ ∪ ψ = (−1)^{pq} ψ ∪ φ in cohomology.
    rev, rev_app, rev_rev, len_rev        reversal of lists (own definition, by induction)
    take_mid, drop_mid                    front and back faces of A ++ y :: B at the vertex y
    split_len                             every list of length q + p + 1 is E ++ y :: F with |E| = q, |F| = p
    cup_rev                               ρ(φ ∪_p ψ) = ρψ ∪_q ρφ
  Lean 4 core plus lang/SimpCob; proofs by hand, no axioms.
-/
import lang.SimpCob

namespace SimpRev

open DetChain SimpCup

section
variable {α : Type}

/-- reversal. -/
def rev : List α → List α
  | [] => []
  | a :: l => rev l ++ [a]

theorem app_nil' : ∀ l : List α, l ++ [] = l
  | [] => rfl
  | a :: l => congrArg (List.cons a) (app_nil' l)

theorem app_assoc' : ∀ (a b c : List α), (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | x :: a, b, c => congrArg (List.cons x) (app_assoc' a b c)

theorem rev_app : ∀ (a b : List α), rev (a ++ b) = rev b ++ rev a
  | [], b => (app_nil' (rev b)).symm
  | x :: a, b => by
    show rev (a ++ b) ++ [x] = rev b ++ (rev a ++ [x])
    rw [rev_app a b, app_assoc']

theorem rev_rev : ∀ l : List α, rev (rev l) = l
  | [] => rfl
  | a :: l => by
    show rev (rev l ++ [a]) = a :: l
    rw [rev_app, rev_rev l]
    rfl

theorem len_app : ∀ (a b : List α), (a ++ b).length = a.length + b.length
  | [], b => (SimpCob.nzero_add b.length).symm
  | x :: a, b => by
    show (a ++ b).length + 1 = (a.length + 1) + b.length
    rw [len_app a b, SimpCup.succ_add']

theorem len_rev : ∀ l : List α, (rev l).length = l.length
  | [] => rfl
  | a :: l => by
    show (rev l ++ [a]).length = l.length + 1
    rw [len_app, len_rev l]
    rfl

/-- the front face of A ++ y :: B up to y. -/
theorem take_mid (y : α) (B : List α) : ∀ A : List α, (A ++ y :: B).take (A.length + 1) = A ++ [y]
  | [] => rfl
  | a :: A => congrArg (List.cons a) (take_mid y B A)

/-- the back face of A ++ y :: B from y. -/
theorem drop_mid (y : α) (B : List α) : ∀ A : List α, (A ++ y :: B).drop A.length = y :: B
  | [] => rfl
  | _ :: A => drop_mid y B A

/-- a list of length q + p + 1 splits at its vertex q. -/
theorem split_len (p : Nat) : ∀ (σ : List α) (q : Nat), σ.length = q + p + 1 →
    Exists fun E : List α => Exists fun y : α => Exists fun F : List α =>
      σ = E ++ y :: F ∧ E.length = q ∧ F.length = p
  | [], _, h => Nat.noConfusion h
  | y :: F, q, h =>
    match q with
    | 0 => ⟨[], y, F, rfl, rfl, Nat.succ.inj (h.trans (congrArg Nat.succ (SimpCob.nzero_add p)))⟩
    | q + 1 =>
      match split_len p F q (Nat.succ.inj (h.trans (congrArg Nat.succ (SimpCup.succ_add' q p)))) with
      | ⟨E, z, G, hs, hE, hF⟩ => ⟨y :: E, z, G, by rw [hs]; rfl, congrArg Nat.succ hE, hF⟩

end

variable {R : Type} (K : CRing R)

/-- reversal of a cochain. -/
def rho (φ : List Nat → R) : List Nat → R := fun σ => φ (rev σ)

/-- **reversal turns the cup product around**: ρ(φ ∪_p ψ) = ρψ ∪_q ρφ on simplices of p + q + 1 vertices. -/
theorem cup_rev (p q : Nat) (φ ψ : List Nat → R) (σ : List Nat) (h : σ.length = q + p + 1) :
    rho (cup K p φ ψ) σ = cup K q (rho ψ) (rho φ) σ :=
  match split_len p σ q h with
  | ⟨E, y, F, hs, hE, hF⟩ => by
    subst hs
    show K.mul (φ ((rev (E ++ y :: F)).take (p + 1))) (ψ ((rev (E ++ y :: F)).drop p))
      = K.mul (ψ (rev ((E ++ y :: F).take (q + 1)))) (φ (rev ((E ++ y :: F).drop q)))
    have hr : rev (E ++ y :: F) = rev F ++ y :: rev E := by
      rw [rev_app]
      show (rev F ++ [y]) ++ rev E = rev F ++ y :: rev E
      rw [app_assoc']
      rfl
    have hp : p = (rev F).length := by rw [len_rev, hF]
    have hq : q = E.length := hE.symm
    rw [hr, hp, take_mid, drop_mid, hq, take_mid, drop_mid, rev_app]
    show K.mul (φ (rev F ++ [y])) (ψ (y :: rev E)) = K.mul (ψ (y :: rev E)) (φ (rev F ++ [y]))
    exact K.mul_comm _ _

end SimpRev

#print axioms SimpRev.app_nil'
#print axioms SimpRev.app_assoc'
#print axioms SimpRev.rev_app
#print axioms SimpRev.rev_rev
#print axioms SimpRev.len_app
#print axioms SimpRev.len_rev
#print axioms SimpRev.take_mid
#print axioms SimpRev.drop_mid
#print axioms SimpRev.split_len
#print axioms SimpRev.cup_rev

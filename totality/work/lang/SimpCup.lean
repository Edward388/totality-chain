/-
  lang/SimpCup — SC_MAP step S4b (cup product of the Betti Weil cohomology over ℂ), first piece: the
  Alexander–Whitney cup product of simplicial cochains is associative and unital at the cochain level.
  Simplices are ordered vertex lists (as in the triangulations of window 2, stmt/hodgef/Chains: increasing lists of
  vertices); a p-cochain with values in a commutative ring R is any function φ : List Nat → R (read on simplices of
  p + 1 vertices). The cup product of a p-cochain φ and a cochain ψ is
      (φ ∪_p ψ)(σ) = φ(front p-face of σ) · ψ(back face of σ from vertex p) = φ(take (p+1) σ) · ψ(drop p σ).
    take_nil', drop_nil', take_take', drop_take, drop_drop, succ_add'      list and Nat lemmas (by induction)
    cup, cup_assoc        (φ ∪_p ψ) ∪_(q+p) χ = φ ∪_p (ψ ∪_q χ)
    one0, one_cup, cup_one   the unit 0-cochain 1: 1 ∪_0 φ = φ, and φ ∪_p 1 = φ on simplices of p + 1 vertices
  Lean 4 core only; proofs by hand, no axioms.
-/
import DetChain

namespace SimpCup

open DetChain

theorem take_nil' {α : Type} : ∀ n : Nat, ([] : List α).take n = []
  | 0 => rfl
  | _ + 1 => rfl

theorem drop_nil' {α : Type} : ∀ n : Nat, ([] : List α).drop n = []
  | 0 => rfl
  | _ + 1 => rfl

/-- (l.take (q + p)).take p = l.take p. -/
theorem take_take' {α : Type} (q : Nat) : ∀ (p : Nat) (l : List α), (l.take (q + p)).take p = l.take p
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | p + 1, x :: l => congrArg (List.cons x) (take_take' q p l)

/-- (l.take (q + p)).drop p = (l.drop p).take q. -/
theorem drop_take {α : Type} (q : Nat) : ∀ (p : Nat) (l : List α), (l.take (q + p)).drop p = (l.drop p).take q
  | 0, _ => rfl
  | p + 1, [] => by
    show ([] : List α).drop (p + 1) = ([] : List α).take q
    exact (take_nil' q).symm
  | p + 1, _ :: l => drop_take q p l

/-- (l.drop p).drop q = l.drop (q + p). -/
theorem drop_drop {α : Type} (q : Nat) : ∀ (p : Nat) (l : List α), (l.drop p).drop q = l.drop (q + p)
  | 0, _ => rfl
  | p + 1, [] => by
    show ([] : List α).drop q = ([] : List α).drop (q + p + 1)
    exact (drop_nil' q).trans (drop_nil' (q + p + 1)).symm
  | p + 1, _ :: l => drop_drop q p l

theorem succ_add' (q : Nat) : ∀ p : Nat, (q + 1) + p = (q + p) + 1
  | 0 => rfl
  | p + 1 => congrArg Nat.succ (succ_add' q p)

variable {R : Type} (K : CRing R)

/-- the Alexander–Whitney cup product of a p-cochain φ with ψ. -/
def cup (p : Nat) (φ ψ : List Nat → R) : List Nat → R :=
  fun σ => K.mul (φ (σ.take (p + 1))) (ψ (σ.drop p))

/-- **associativity of the cup product** (at the cochain level). -/
theorem cup_assoc (p q : Nat) (φ ψ χ : List Nat → R) (σ : List Nat) :
    cup K (q + p) (cup K p φ ψ) χ σ = cup K p φ (cup K q ψ χ) σ := by
  have h1 : (σ.take (q + p + 1)).take (p + 1) = σ.take (p + 1) := take_take' q (p + 1) σ
  have h2 : (σ.take (q + p + 1)).drop p = (σ.drop p).take (q + 1) := by
    rw [← succ_add' q p]; exact drop_take (q + 1) p σ
  have h3 : σ.drop (q + p) = (σ.drop p).drop q := (drop_drop q p σ).symm
  show K.mul (K.mul (φ ((σ.take (q + p + 1)).take (p + 1))) (ψ ((σ.take (q + p + 1)).drop p))) (χ (σ.drop (q + p)))
    = K.mul (φ (σ.take (p + 1))) (K.mul (ψ ((σ.drop p).take (q + 1))) (χ ((σ.drop p).drop q)))
  rw [h1, h2, h3]
  exact K.mul_assoc _ _ _

/-- the unit 0-cochain. -/
def one0 : List Nat → R := fun _ => K.one

theorem one_cup (φ : List Nat → R) (σ : List Nat) : cup K 0 (one0 K) φ σ = φ σ := by
  show K.mul K.one (φ σ) = φ σ
  exact K.one_mul _

theorem take_len {α : Type} : ∀ (l : List α), l.take l.length = l
  | [] => rfl
  | x :: l => congrArg (List.cons x) (take_len l)

theorem cup_one (p : Nat) (φ : List Nat → R) (σ : List Nat) (h : σ.length = p + 1) :
    cup K p φ (one0 K) σ = φ σ := by
  show K.mul (φ (σ.take (p + 1))) K.one = φ σ
  rw [← h, take_len, K.mul_comm]
  exact K.one_mul _

end SimpCup

#print axioms SimpCup.take_nil'
#print axioms SimpCup.drop_nil'
#print axioms SimpCup.take_take'
#print axioms SimpCup.drop_take
#print axioms SimpCup.drop_drop
#print axioms SimpCup.succ_add'
#print axioms SimpCup.cup
#print axioms SimpCup.cup_assoc
#print axioms SimpCup.one0
#print axioms SimpCup.one_cup
#print axioms SimpCup.take_len
#print axioms SimpCup.cup_one

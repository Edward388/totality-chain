/-
  ym/FarDisj — T45, G19d: plaquettes at ℓ∞ distance ≥ 2 share no link, so their incidence vectors are disjoint
  (the hypothesis hpq of CauchyBox). A shared link puts both base points within one step of its base point.
  Lean 4 core only, no axioms.
-/
import ym.LinfDist
import ym.ZdDegree

namespace FarDisj

open YMChain Degree ZdLinks ZdDist ZdDegree Factor

theorem shf_ge : ∀ (x : List Nat) (c i : Nat), nthN x i ≤ nthN (shf x c) i
  | [], _, _ => Nat.le_refl _
  | _ :: _, 0, 0 => Nat.le_succ _
  | _ :: _, 0, _ + 1 => Nat.le_refl _
  | _ :: _, _ + 1, 0 => Nat.le_refl _
  | _ :: x, c + 1, i + 1 => shf_ge x c i

theorem shf_le : ∀ (x : List Nat) (c i : Nat), nthN (shf x c) i ≤ nthN x i + 1
  | [], _, _ => Nat.le_succ _
  | _ :: _, 0, 0 => Nat.le_refl _
  | _ :: _, 0, _ + 1 => Nat.le_succ _
  | _ :: _, _ + 1, 0 => Nat.le_succ _
  | _ :: x, c + 1, i + 1 => shf_le x c i

/-- the base of a link of the plaquette (x, a, b) is x, x + e_a or x + e_b: within one step of x -/
theorem base_near (z x : List Nat) (μ a b : Nat) (h : linkIn (z, μ) (x, a, b) = true) :
    ∀ i, nthN x i ≤ nthN z i ∧ nthN z i ≤ nthN x i + 1 := by
  intro i
  rcases linkIn_cases z μ x a b h with ⟨_, e | e⟩ | ⟨_, e | e⟩
  · rw [e]; exact ⟨Nat.le_refl _, Nat.le_succ _⟩
  · rw [e]; exact ⟨shf_ge x b i, shf_le x b i⟩
  · rw [e]; exact ⟨Nat.le_refl _, Nat.le_succ _⟩
  · rw [e]; exact ⟨shf_ge x a i, shf_le x a i⟩

theorem near_of_shared (l : Lk) (p q : Pq) (hp : linkIn l p = true) (hq : linkIn l q = true) : dcl 1 p.1 q.1 := by
  intro i
  have a := base_near l.1 p.1 l.2 p.2.1 p.2.2 hp i
  have b := base_near l.1 q.1 l.2 q.2.1 q.2.2 hq i
  exact ⟨Nat.le_trans a.1 b.2, Nat.le_trans b.1 a.2⟩

theorem disj_vec : ∀ (LL : List Lk) (p q : Pq), (∀ l, linkIn l p = true → linkIn l q = true → False) →
    disjN (vec LL p) (vec LL q)
  | [], _, _, _ => trivial
  | l :: LL, p, q, h => by
    show (((if linkIn l p = true then 1 else 0) = 0 ∨ (if linkIn l q = true then 1 else 0) = 0) ∧ disjN (vec LL p) (vec LL q))
    refine ⟨?_, disj_vec LL p q h⟩
    cases hp : linkIn l p with
    | false => exact Or.inl rfl
    | true =>
      cases hq : linkIn l q with
      | false => exact Or.inr rfl
      | true => exact False.elim (h l hp hq)

/-- **Far plaquettes are link-disjoint.** -/
theorem far_disj (LL : List Lk) (p q : Pq) (h : 2 ≤ LinfDist.dist p.1 q.1) : disjN (vec LL p) (vec LL q) :=
  disj_vec LL p q (fun l hp hq => by
    have := LinfDist.dist_le 1 p.1 q.1 (near_of_shared l p q hp hq)
    exact Nat.not_succ_le_self 1 (Nat.le_trans h this))

end FarDisj

#print axioms FarDisj.near_of_shared
#print axioms FarDisj.far_disj

/-
  lib/acc/AccNechProj.lean — T46 shared library, P vs NP cell 5' (combination C3 of work/PNP_MAG.md): the ED lower bound
  (AccNechED.ed_lb) transfers along projections. A projection σ sends every variable to a literal (var j or neg (var j))
  or a constant (empty AND / OR). Substituting σ into an ACC0 formula (AccAFSubst.subA) does not increase the number of
  leaves and at most doubles the number of nodes, so if F' ∘ σ = ED then every ACC0 formula for F' has
    2^(w·K·(K+1)) ≤ 4^(K+1) · (2·nodes + 5)^(3·leaves)   (proj_lb).
  Together with a projection of co-ED into CNF-SAT of length O(n log n) this gives the m^(2−o(1)) leaf bound for SAT.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMagNof
import lib.acc.AccAFSubst

namespace LibAccNechProj
open Found.Pnp815 LibAccNechAF LibAccNechCount LibAccNechED LibAccAFSubst

def IsLit (f : AF) : Prop :=
  (∃ j, f = .var j) ∨ (∃ j, f = .neg (.var j)) ∨ f = .andG .nil ∨ f = .orG .nil

theorem lit_bl (f : AF) (h : IsLit f) : blA (fun _ => true) f ≤ 1 := by
  match h with
  | .inl ⟨j, e⟩ => rw [e]; exact Nat.le_refl 1
  | .inr (.inl ⟨j, e⟩) => rw [e]; exact Nat.le_refl 1
  | .inr (.inr (.inl e)) => rw [e]; exact Nat.zero_le 1
  | .inr (.inr (.inr e)) => rw [e]; exact Nat.zero_le 1

theorem lit_nd (f : AF) (h : IsLit f) : ndA f ≤ 2 := by
  match h with
  | .inl ⟨j, e⟩ => rw [e]; exact Nat.le_succ 1
  | .inr (.inl ⟨j, e⟩) => rw [e]; exact Nat.le_refl 2
  | .inr (.inr (.inl e)) => rw [e]; exact Nat.le_succ 1
  | .inr (.inr (.inr e)) => rw [e]; exact Nat.le_succ 1

mutual
theorem bl_sub (σ : Nat → AF) (hσ : ∀ i, IsLit (σ i)) : ∀ f : AF, blA (fun _ => true) (subA σ f) ≤ blA (fun _ => true) f
  | .var i => lit_bl (σ i) (hσ i)
  | .neg f => bl_sub σ hσ f
  | .andG l => blL_sub σ hσ l
  | .orG l => blL_sub σ hσ l
  | .modG _ l => blL_sub σ hσ l
theorem blL_sub (σ : Nat → AF) (hσ : ∀ i, IsLit (σ i)) : ∀ l : AFL, blL (fun _ => true) (subL σ l) ≤ blL (fun _ => true) l
  | .nil => Nat.le_refl 0
  | .cons f l => Nat.add_le_add (bl_sub σ hσ f) (blL_sub σ hσ l)
end

theorem dbl (a : Nat) (h : a ≤ 2 * a) : a + 1 ≤ 2 * (a + 1) := by
  have e : 2 * (a + 1) = 2 * a + 2 := by lib_nat
  rw [e]; exact Nat.add_le_add h (Nat.le_succ 1)

mutual
theorem nd_sub (σ : Nat → AF) (hσ : ∀ i, IsLit (σ i)) : ∀ f : AF, ndA (subA σ f) ≤ 2 * ndA f
  | .var i => lit_nd (σ i) (hσ i)
  | .neg f => by
    show ndA (subA σ f) + 1 ≤ 2 * (ndA f + 1)
    have e : 2 * (ndA f + 1) = 2 * ndA f + 2 := by generalize ndA f = a; lib_nat
    rw [e]; exact Nat.add_le_add (nd_sub σ hσ f) (Nat.le_succ 1)
  | .andG l => by
    show ndL (subL σ l) + 1 ≤ 2 * (ndL l + 1)
    have e : 2 * (ndL l + 1) = 2 * ndL l + 2 := by generalize ndL l = a; lib_nat
    rw [e]; exact Nat.add_le_add (ndL_sub σ hσ l) (Nat.le_succ 1)
  | .orG l => by
    show ndL (subL σ l) + 1 ≤ 2 * (ndL l + 1)
    have e : 2 * (ndL l + 1) = 2 * ndL l + 2 := by generalize ndL l = a; lib_nat
    rw [e]; exact Nat.add_le_add (ndL_sub σ hσ l) (Nat.le_succ 1)
  | .modG _ l => by
    show ndL (subL σ l) + 1 ≤ 2 * (ndL l + 1)
    have e : 2 * (ndL l + 1) = 2 * ndL l + 2 := by generalize ndL l = a; lib_nat
    rw [e]; exact Nat.add_le_add (ndL_sub σ hσ l) (Nat.le_succ 1)
theorem ndL_sub (σ : Nat → AF) (hσ : ∀ i, IsLit (σ i)) : ∀ l : AFL, ndL (subL σ l) ≤ 2 * ndL l
  | .nil => Nat.le_refl 0
  | .cons f l => by
    show ndA (subA σ f) + ndL (subL σ l) ≤ 2 * (ndA f + ndL l)
    have e : 2 * (ndA f + ndL l) = 2 * ndA f + 2 * ndL l := by generalize ndA f = a; generalize ndL l = b; lib_nat
    rw [e]; exact Nat.add_le_add (nd_sub σ hσ f) (ndL_sub σ hσ l)
end

theorem pow_le_base (a b e : Nat) (h : a ≤ b) : a ^ e ≤ b ^ e := by
  induction e with
  | zero => exact Nat.le_refl 1
  | succ e ih => exact Nat.mul_le_mul ih h

/-- **ED lower bound along projections.** -/
theorem proj_lb (K w u : Nat) (hw : 0 < w) (hK : 0 < K) (hu : K + 1 ≤ 2 ^ u)
    (σ : Nat → AF) (hσ : ∀ i, IsLit (σ i)) (F' : (Nat → Bool) → Bool)
    (hF : ∀ x, F' (fun i => evA x (σ i)) = edB K (w + u) x) (g : AF) (hg : ∀ x, evA x g = F' x) :
    2 ^ (w * K * (K + 1)) ≤ 4 ^ (K + 1) * (2 * ndA g + 5) ^ (3 * blA (fun _ => true) g) := by
  have h := ed_lb K w u hw hK hu (subA σ g) (fun x => by rw [ev_sub, hg, hF])
  refine Nat.le_trans h (Nat.mul_le_mul_left _ ?_)
  refine Nat.le_trans (pow_le_base _ _ _ (Nat.add_le_add_right (nd_sub σ hσ g) 5)) ?_
  match Nat.le.dest (Nat.mul_le_mul_left 3 (bl_sub σ hσ g)) with
  | ⟨d, e⟩ => rw [← e]; exact pow_mono (2 * ndA g + 4) _ d

end LibAccNechProj

#print axioms LibAccNechProj.lit_bl
#print axioms LibAccNechProj.lit_nd
#print axioms LibAccNechProj.bl_sub
#print axioms LibAccNechProj.blL_sub
#print axioms LibAccNechProj.dbl
#print axioms LibAccNechProj.nd_sub
#print axioms LibAccNechProj.ndL_sub
#print axioms LibAccNechProj.pow_le_base
#print axioms LibAccNechProj.proj_lb

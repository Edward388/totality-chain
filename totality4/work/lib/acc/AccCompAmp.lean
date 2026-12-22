/-
  lib/acc/AccCompAmp.lean — T46 shared library, P vs NP cell 5' (round 9, compression route of work/PNP_MAG.md): the
  ED lower bound (AccNechED.ed_lb) through a reduction whose output bits are ACC0 formulas, not just literals.
    bl_subC, nd_subC   substituting formulas with at most c leaves and at most d nodes (d ≥ 1) multiplies leaves by at
                       most c and nodes by at most d
    comp_amp           if every output bit σ i of a reduction is an ACC0 formula with ≤ c leaves and ≤ d nodes and
                       F' ∘ σ = ED on (K+1) blocks of w+u bits, then every ACC0 formula g for F' has
                         2^(w·K·(K+1)) ≤ 4^(K+1) · (d·nodes g + 5)^(3·c·leaves g)
  Reading: a compression of the ED instances (length n) into F'-instances of length l = n^θ whose output bits are
  formulas of n^(1−θ+o(1)) leaves forces leaves(g) ≥ n^(2−o(1)) / n^(1−θ) = l^((1+θ)/θ − o(1)) — the exponent grows as θ
  shrinks (amplification). Whether such a compression exists is the open statement CompED θ of work/PNP_MAG.md.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccW5

namespace LibAccCompAmp
open Found.Pnp815 LibAccNechAF LibAccNechCount LibAccNechED LibAccNechProj LibAccAFSubst

mutual
theorem bl_subC (σ : Nat → AF) (c : Nat) (hσ : ∀ i, blA (fun _ => true) (σ i) ≤ c) :
    ∀ f : AF, blA (fun _ => true) (subA σ f) ≤ c * blA (fun _ => true) f
  | .var i => by
    show blA (fun _ => true) (σ i) ≤ c * 1
    rw [Nat.mul_one]; exact hσ i
  | .neg f => bl_subC σ c hσ f
  | .andG l => blL_subC σ c hσ l
  | .orG l => blL_subC σ c hσ l
  | .modG _ l => blL_subC σ c hσ l
theorem blL_subC (σ : Nat → AF) (c : Nat) (hσ : ∀ i, blA (fun _ => true) (σ i) ≤ c) :
    ∀ l : AFL, blL (fun _ => true) (subL σ l) ≤ c * blL (fun _ => true) l
  | .nil => Nat.zero_le _
  | .cons f l => by
    show blA (fun _ => true) (subA σ f) + blL (fun _ => true) (subL σ l) ≤ c * (blA (fun _ => true) f + blL (fun _ => true) l)
    rw [Nat.left_distrib]
    exact Nat.add_le_add (bl_subC σ c hσ f) (blL_subC σ c hσ l)
end

theorem step1 (a b d : Nat) (hd : 1 ≤ d) (h : a ≤ d * b) : a + 1 ≤ d * (b + 1) := by
  rw [Nat.left_distrib, Nat.mul_one]; exact Nat.add_le_add h hd

mutual
theorem nd_subC (σ : Nat → AF) (d : Nat) (hd : 1 ≤ d) (hσ : ∀ i, ndA (σ i) ≤ d) :
    ∀ f : AF, ndA (subA σ f) ≤ d * ndA f
  | .var i => by show ndA (σ i) ≤ d * 1; rw [Nat.mul_one]; exact hσ i
  | .neg f => step1 _ _ d hd (nd_subC σ d hd hσ f)
  | .andG l => step1 _ _ d hd (ndL_subC σ d hd hσ l)
  | .orG l => step1 _ _ d hd (ndL_subC σ d hd hσ l)
  | .modG _ l => step1 _ _ d hd (ndL_subC σ d hd hσ l)
theorem ndL_subC (σ : Nat → AF) (d : Nat) (hd : 1 ≤ d) (hσ : ∀ i, ndA (σ i) ≤ d) :
    ∀ l : AFL, ndL (subL σ l) ≤ d * ndL l
  | .nil => Nat.zero_le _
  | .cons f l => by
    show ndA (subA σ f) + ndL (subL σ l) ≤ d * (ndA f + ndL l)
    rw [Nat.left_distrib]
    exact Nat.add_le_add (nd_subC σ d hd hσ f) (ndL_subC σ d hd hσ l)
end

/-- **Compression amplification.** -/
theorem comp_amp (K w u : Nat) (hw : 0 < w) (hK : 0 < K) (hu : K + 1 ≤ 2 ^ u)
    (σ : Nat → AF) (c d : Nat) (hd : 1 ≤ d) (hσb : ∀ i, blA (fun _ => true) (σ i) ≤ c) (hσn : ∀ i, ndA (σ i) ≤ d)
    (F' : (Nat → Bool) → Bool) (hF : ∀ x, F' (fun i => evA x (σ i)) = edB K (w + u) x)
    (g : AF) (hg : ∀ x, evA x g = F' x) :
    2 ^ (w * K * (K + 1)) ≤ 4 ^ (K + 1) * (d * ndA g + 5) ^ (3 * (c * blA (fun _ => true) g)) := by
  have h := ed_lb K w u hw hK hu (subA σ g) (fun x => by rw [ev_sub, hg, hF])
  refine Nat.le_trans h (Nat.mul_le_mul_left _ ?_)
  refine Nat.le_trans (pow_le_base _ _ _ (Nat.add_le_add_right (nd_subC σ d hd hσn g) 5)) ?_
  match Nat.le.dest (Nat.mul_le_mul_left 3 (bl_subC σ c hσb g)) with
  | ⟨k, e⟩ => rw [← e]; exact pow_mono (d * ndA g + 4) _ k

end LibAccCompAmp

#print axioms LibAccCompAmp.bl_subC
#print axioms LibAccCompAmp.blL_subC
#print axioms LibAccCompAmp.step1
#print axioms LibAccCompAmp.nd_subC
#print axioms LibAccCompAmp.ndL_subC
#print axioms LibAccCompAmp.comp_amp

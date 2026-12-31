/-
  lib/OrbitGrp.lean — T46 shared library, cycle 641 (G430): orbit counting for free actions of finite groups (general version of agent1 OrbitV4).

  Any commutative ring, group elements g 0 … g q (A → A), code injective:
    hsurj   ∀ j l, ∃ i, g_i ∘ g_j = g_l              (left multiplication is surjective — orbits are closed)
    hperm   the sum is invariant under each g_i,  hH  H∘g_i = H,  hfree  g_i x = g_j x (i ≠ j) ⇒ H x = 0
    grp_orbit   Σ_x H x = Σ_{i ≤ q} Σ_x H x·[x orbit representative]       (= (q+1)·Σ H·[representative])
  (OrbitP/OrbitGen are the case g_i = τ^i.)
  Lean 4 core only, no axioms.
-/
import lib.DiagCoef

namespace LibOrbitGrp
open DetChain LibRing LibSum LibSemi LibLegSum LibOrbitP

variable {R : Type} (K : CRing R) {A : Type} (g : Nat → A → A) (code : A → Nat) (q : Nat)

def mo (x : A) : Nat := mnf (q + 1) (fun i => code (g i x))
def Ls (y : A) : R := indK (toSemi K) (decide (code y = mo g code q y))

theorem mo_g (hsurj : ∀ j l, j < q + 1 → l < q + 1 → ∃ i, i < q + 1 ∧ ∀ x, g i (g j x) = g l x)
    (hclos : ∀ i j, i < q + 1 → j < q + 1 → ∃ l, l < q + 1 ∧ ∀ x, g i (g j x) = g l x)
    (x : A) (j : Nat) (hj : j < q + 1) : mo g code q (g j x) = mo g code q x := by
  unfold mo
  apply mnf_eq
  · intro i hi
    obtain ⟨l, hl, e⟩ := hclos i j hi hj
    exact ⟨l, hl, by show code (g i (g j x)) = code (g l x); rw [e]⟩
  · intro l hl
    obtain ⟨i, hi, e⟩ := hsurj j l hj hl
    exact ⟨i, hi, by show code (g l x) = code (g i (g j x)); rw [e]⟩

/-- Collision test (Bool): is there i < a, j < b with i ≠ j and g_i x = g_j x? -/
def colB (dec : DecidableEq A) (x : A) (b : Nat) : Nat → Bool
  | 0 => false
  | a + 1 => cond (colB dec x b a) true (colRow a b)
where colRow (i : Nat) : Nat → Bool
  | 0 => false
  | j + 1 => cond (colRow i j) true (cond (Nat.beq i j) false (@decide (g i x = g j x) (dec _ _)))

theorem colRow_true (dec : DecidableEq A) (x : A) (i : Nat) : ∀ b, colB.colRow g dec x i b = true → ∃ j, j < b ∧ i ≠ j ∧ g i x = g j x
  | 0, h => Bool.noConfusion h
  | b + 1, h => by
    have h' : cond (colB.colRow g dec x i b) true (cond (Nat.beq i b) false (@decide (g i x = g b x) (dec _ _))) = true := h
    cases hc : colB.colRow g dec x i b
    · rw [hc] at h'
      cases hb : Nat.beq i b
      · rw [hb] at h'
        exact ⟨b, Nat.lt_succ_self b, fun e => by rw [e, LibDqRows.beq_self] at hb; exact Bool.noConfusion hb, @of_decide_eq_true _ (dec _ _) h'⟩
      · rw [hb] at h'; exact Bool.noConfusion h'
    · obtain ⟨j, hj, hne, e⟩ := colRow_true dec x i b hc
      exact ⟨j, Nat.lt_succ_of_lt hj, hne, e⟩

theorem colRow_false (dec : DecidableEq A) (x : A) (i : Nat) : ∀ b, colB.colRow g dec x i b = false → ∀ j, j < b → i ≠ j → g i x ≠ g j x
  | 0, _, j, hj, _, _ => absurd hj (Nat.not_lt_zero j)
  | b + 1, h, j, hj, hne, e => by
    have h' : cond (colB.colRow g dec x i b) true (cond (Nat.beq i b) false (@decide (g i x = g b x) (dec _ _))) = false := h
    cases hc : colB.colRow g dec x i b
    · rw [hc] at h'
      cases Nat.lt_or_ge j b with
      | inl hl => exact colRow_false dec x i b hc j hl hne e
      | inr hg =>
        have ej : j = b := Nat.le_antisymm (Nat.le_of_lt_succ hj) hg
        rw [ej] at hne e
        rw [LibDetAlt.beq_ne hne, @decide_eq_true _ (dec _ _) e] at h'; exact Bool.noConfusion h'
    · rw [hc] at h'; exact Bool.noConfusion h'

theorem colB_true (dec : DecidableEq A) (x : A) (b : Nat) : ∀ a, colB g dec x b a = true → ∃ i j, i < a ∧ j < b ∧ i ≠ j ∧ g i x = g j x
  | 0, h => Bool.noConfusion h
  | a + 1, h => by
    have h' : cond (colB g dec x b a) true (colB.colRow g dec x a b) = true := h
    cases hc : colB g dec x b a
    · rw [hc] at h'
      obtain ⟨j, hj, hne, e⟩ := colRow_true g dec x a b h'
      exact ⟨a, j, Nat.lt_succ_self a, hj, hne, e⟩
    · obtain ⟨i, j, hi, hj, hne, e⟩ := colB_true dec x b a hc
      exact ⟨i, j, Nat.lt_succ_of_lt hi, hj, hne, e⟩

theorem colB_false (dec : DecidableEq A) (x : A) (b : Nat) : ∀ a, colB g dec x b a = false → ∀ i j, i < a → j < b → i ≠ j → g i x ≠ g j x
  | 0, _, i, _, hi, _, _ => absurd hi (Nat.not_lt_zero i)
  | a + 1, h, i, j, hi, hj, hne => by
    have h' : cond (colB g dec x b a) true (colB.colRow g dec x a b) = false := h
    cases hc : colB g dec x b a
    · rw [hc] at h'
      cases Nat.lt_or_ge i a with
      | inl hl => exact colB_false dec x b a hc i j hl hj hne
      | inr hg =>
        have ei : i = a := Nat.le_antisymm (Nat.le_of_lt_succ hi) hg
        rw [ei] at hne ⊢; exact colRow_false g dec x a b h' j hj hne
    · rw [hc] at h'; exact Bool.noConfusion h'

theorem count1g (hinj : ∀ u v, code u = code v → u = v)
    (hsurj : ∀ j l, j < q + 1 → l < q + 1 → ∃ i, i < q + 1 ∧ ∀ x, g i (g j x) = g l x)
    (hclos : ∀ i j, i < q + 1 → j < q + 1 → ∃ l, l < q + 1 ∧ ∀ x, g i (g j x) = g l x)
    (x : A) (hx : ∀ i j, i < q + 1 → j < q + 1 → i ≠ j → g i x ≠ g j x) :
    sum (toSemi K) (fun i => Ls K g code q (g i x)) (rng (q + 1)) = K.one := by
  obtain ⟨i0, hi0, e0⟩ := mnf_att' q (fun i => code (g i x))
  have hpt : ∀ i, i ∈ rng (q + 1) → Ls K g code q (g i x) = K.mul (indK (toSemi K) (decide (i = i0))) K.one := by
    intro i hi
    have hi' := LibBinom.mem_rng hi
    show indK (toSemi K) (decide (code (g i x) = mo g code q (g i x))) = _
    rw [mo_g g code q hsurj hclos x i hi']
    have hm : mo g code q x = code (g i0 x) := e0
    rw [hm, LibGS.decide_congr (p := code (g i x) = code (g i0 x)) (q := i = i0)
      (fun h => by
        cases Nat.decEq i i0 with
        | isTrue e => exact e
        | isFalse e => exact absurd (hinj _ _ h) (hx i i0 hi' hi0 e))
      (fun h => by rw [h])]
    generalize indK (toSemi K) (decide (i = i0)) = d; lib_ring
  rw [sum_ext_mem (toSemi K) _ _ _ hpt]
  exact LibDetKernel.pick_rng K (q + 1) i0 hi0 (fun _ => K.one)

/-- **Σ_x H x = Σ_{i ≤ q} Σ_x H x·[x orbit representative]** (on the free part of the action). -/
theorem grp_orbit (els : List A) (hinj : ∀ u v, code u = code v → u = v)
    (hsurj : ∀ j l, j < q + 1 → l < q + 1 → ∃ i, i < q + 1 ∧ ∀ x, g i (g j x) = g l x)
    (hclos : ∀ i j, i < q + 1 → j < q + 1 → ∃ l, l < q + 1 ∧ ∀ x, g i (g j x) = g l x)
    (hperm : ∀ i, i < q + 1 → ∀ f : A → R, sum (toSemi K) f els = sum (toSemi K) (fun x => f (g i x)) els)
    (H : A → R) (hH : ∀ i x, i < q + 1 → H (g i x) = H x)
    (hfree : ∀ x i j, i < q + 1 → j < q + 1 → i ≠ j → g i x = g j x → H x = K.zero) (dec : DecidableEq A) :
    sum (toSemi K) H els
      = sum (toSemi K) (fun _ => sum (toSemi K) (fun x => K.mul (H x) (Ls K g code q x)) els) (rng (q + 1)) := by
  have step1 : sum (toSemi K) H els
      = sum (toSemi K) (fun x => sum (toSemi K) (fun i => K.mul (H x) (Ls K g code q (g i x))) (rng (q + 1))) els := by
    apply sum_ext (toSemi K); intro x
    refine Eq.trans ?_ (mul_sum (toSemi K) (H x) _ _)
    cases hb : colB g dec x (q + 1) (q + 1) with
    | true =>
      obtain ⟨i, j, hi, hj, hne, e⟩ := colB_true g dec x (q + 1) (q + 1) hb
      rw [hfree x i j hi hj hne e]; show K.zero = K.mul K.zero _
      generalize sum (toSemi K) (fun i => Ls K g code q (g i x)) (rng (q + 1)) = S; lib_ring
    | false =>
      rw [count1g K g code q hinj hsurj hclos x (fun i j hi hj hne => colB_false g dec x (q + 1) (q + 1) hb i j hi hj hne)]
      show H x = K.mul (H x) K.one; lib_ring
  rw [step1, sum_swap (toSemi K)]
  apply sum_ext_mem (toSemi K); intro i hi
  have hi' := LibBinom.mem_rng hi
  refine Eq.trans (sum_ext (toSemi K) _ (fun x => (fun y => K.mul (H y) (Ls K g code q y)) (g i x)) (fun x => by
    show K.mul (H x) _ = K.mul (H (g i x)) _; rw [hH i x hi']) _) ?_
  exact (hperm i hi' (fun y => K.mul (H y) (Ls K g code q y))).symm

end LibOrbitGrp

#print axioms LibOrbitGrp.mo_g
#print axioms LibOrbitGrp.colB_true
#print axioms LibOrbitGrp.colB_false
#print axioms LibOrbitGrp.grp_orbit

#print axioms LibOrbitGrp.colRow_true
#print axioms LibOrbitGrp.colRow_false
#print axioms LibOrbitGrp.count1g

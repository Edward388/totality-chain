/-
  lib/acc/AccEch.lean — T46 shared library, P vs NP cell 5' (round 584, Yu ladder Y4b). Reduced echelon lists over a
  field with a decidable zero test (DF): an echelon list E is a list of pivots (p, v) with p < N, v p = 1, and every
  other entry vanishing at p (Ech). Reduction red E w subtracts w(p) v for each pivot. Then w = red E w + (combination of
  E) (red_split), red E w vanishes at every pivot (red_piv), red E is linear and kills span(E) (red_span), so
  membership in span(E) is decidable: red E w = 0 on [0, N) iff w in span(E) (mem_iff_red; mem_dec).
    DF, vs, red, Ech, red_split, red_zero_at, red_piv, red_add, red_smul, red_congr, red_gen, red_span, mem_dec
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccVecSp
namespace LibAccEch
set_option autoImplicit false
open DetChain
open LibAccVecSp (lcF lcF_inSp InSp)

variable {R : Type} (K : CRing R)

/-- A field with a decidable zero test. -/
structure DF where
  dz : R → Bool
  hz : ∀ c, dz c = true → c = K.zero
  hnz : ∀ c, dz c = false → c ≠ K.zero
  inv : R → R
  hinv : ∀ c, dz c = false → K.mul (inv c) c = K.one

/-- The vectors of an echelon list. -/
def vs : List (Nat × (Nat → R)) → List (Nat → R)
  | [] => []
  | e :: E => e.2 :: vs E

/-- Reduce w by the pivots of E, head first. -/
def red : List (Nat × (Nat → R)) → (Nat → R) → Nat → R
  | [], w => w
  | e :: E, w => red E (fun j => K.add (w j) (K.neg (K.mul (w e.1) (e.2 j))))

/-- Reduced echelon invariant on N coordinates. -/
def Ech (N : Nat) : List (Nat × (Nat → R)) → Prop
  | [] => True
  | e :: E => e.1 < N ∧ e.2 e.1 = K.one ∧ (∀ f, f ∈ E → e.2 f.1 = K.zero ∧ f.2 e.1 = K.zero) ∧ Ech N E

theorem red_split : ∀ (E : List (Nat × (Nat → R))) (w : Nat → R), ∃ a : Nat → R, ∀ j, w j = K.add (red K E w j) (lcF K (vs E) a j)
  | [], w => ⟨fun _ => K.zero, fun j => by
      show w j = K.add (w j) K.zero; lib_ring⟩
  | e :: E, w => by
    obtain ⟨a, ha⟩ := red_split E (fun j => K.add (w j) (K.neg (K.mul (w e.1) (e.2 j))))
    refine ⟨fun i => Nat.casesOn (motive := fun _ => R) i (w e.1) a, fun j => ?_⟩
    show w j = K.add (red K E (fun j => K.add (w j) (K.neg (K.mul (w e.1) (e.2 j)))) j) (K.add (K.mul (w e.1) (e.2 j)) (lcF K (vs E) a j))
    have h := ha j
    have r : w j = K.add (K.add (w j) (K.neg (K.mul (w e.1) (e.2 j)))) (K.mul (w e.1) (e.2 j)) := by lib_ring
    rw [h] at r
    rw [r]; lib_ring

theorem red_zero_at (q : Nat) : ∀ (E : List (Nat × (Nat → R))) (w : Nat → R), (∀ f, f ∈ E → f.2 q = K.zero) → w q = K.zero →
    red K E w q = K.zero
  | [], _, _, hw => hw
  | e :: E, w, hE, hw => by
    show red K E (fun j => K.add (w j) (K.neg (K.mul (w e.1) (e.2 j)))) q = K.zero
    apply red_zero_at q E _ (fun f hf => hE f (List.Mem.tail e hf))
    show K.add (w q) (K.neg (K.mul (w e.1) (e.2 q))) = K.zero
    rw [hw, hE e (List.Mem.head E)]; lib_ring

/-- **The reduction vanishes at every pivot.** -/
theorem red_piv (N : Nat) : ∀ (E : List (Nat × (Nat → R))), Ech K N E → ∀ (w : Nat → R) f, f ∈ E → red K E w f.1 = K.zero
  | [], _, _, _, h => nomatch h
  | e :: E, hE, w, f, hf => by
    obtain ⟨_, h1, h2, h3⟩ := hE
    show red K E (fun j => K.add (w j) (K.neg (K.mul (w e.1) (e.2 j)))) f.1 = K.zero
    cases hf with
    | head =>
      apply red_zero_at K e.1 E _ (fun g hg => (h2 g hg).2)
      show K.add (w e.1) (K.neg (K.mul (w e.1) (e.2 e.1))) = K.zero
      rw [h1]; lib_ring
    | tail _ hm => exact red_piv N E h3 _ f hm

theorem red_add : ∀ (E : List (Nat × (Nat → R))) (v w : Nat → R) j,
    red K E (fun i => K.add (v i) (w i)) j = K.add (red K E v j) (red K E w j)
  | [], _, _, _ => rfl
  | e :: E, v, w, j => by
    show red K E (fun i => K.add (K.add (v i) (w i)) (K.neg (K.mul (K.add (v e.1) (w e.1)) (e.2 i)))) j
      = K.add (red K E (fun i => K.add (v i) (K.neg (K.mul (v e.1) (e.2 i)))) j) (red K E (fun i => K.add (w i) (K.neg (K.mul (w e.1) (e.2 i)))) j)
    rw [← red_add E _ _ j]
    exact red_congr_all E _ _ (fun i => by lib_ring) j
where
  red_congr_all : ∀ (E : List (Nat × (Nat → R))) (v w : Nat → R), (∀ i, v i = w i) → ∀ j, red K E v j = red K E w j
    | [], _, _, h, j => h j
    | e :: E, v, w, h, j => by
      show red K E (fun i => K.add (v i) (K.neg (K.mul (v e.1) (e.2 i)))) j = red K E (fun i => K.add (w i) (K.neg (K.mul (w e.1) (e.2 i)))) j
      exact red_congr_all E _ _ (fun i => by rw [h i, h e.1]) j

theorem red_smul (c : R) : ∀ (E : List (Nat × (Nat → R))) (w : Nat → R) j,
    red K E (fun i => K.mul c (w i)) j = K.mul c (red K E w j)
  | [], _, _ => rfl
  | e :: E, w, j => by
    show red K E (fun i => K.add (K.mul c (w i)) (K.neg (K.mul (K.mul c (w e.1)) (e.2 i)))) j
      = K.mul c (red K E (fun i => K.add (w i) (K.neg (K.mul (w e.1) (e.2 i)))) j)
    rw [← red_smul c E _ j]
    exact red_add.red_congr_all K E _ _ (fun i => by lib_ring) j

/-- Reduction only reads w on [0, N) when the pivots are below N. -/
theorem red_congr (N : Nat) : ∀ (E : List (Nat × (Nat → R))), Ech K N E → ∀ (v w : Nat → R), (∀ i, i < N → v i = w i) →
    ∀ j, j < N → red K E v j = red K E w j
  | [], _, _, _, h, j, hj => h j hj
  | e :: E, hE, v, w, h, j, hj => by
    show red K E (fun i => K.add (v i) (K.neg (K.mul (v e.1) (e.2 i)))) j = red K E (fun i => K.add (w i) (K.neg (K.mul (w e.1) (e.2 i)))) j
    exact red_congr N E hE.2.2.2 _ _ (fun i hi => by rw [h i hi, h e.1 hE.1]) j hj

theorem red_zero : ∀ (E : List (Nat × (Nat → R))) j, red K E (fun _ => K.zero) j = K.zero
  | [], _ => rfl
  | e :: E, j => by
    show red K E (fun i => K.add K.zero (K.neg (K.mul K.zero (e.2 i)))) j = K.zero
    rw [red_add.red_congr_all K E _ (fun _ => K.zero) (fun i => by lib_ring) j, red_zero E j]

/-- Each echelon vector reduces to zero. -/
theorem red_gen (N : Nat) : ∀ (E : List (Nat × (Nat → R))), Ech K N E → ∀ v, v ∈ vs E → ∀ j, red K E v j = K.zero
  | [], _, _, h, _ => nomatch h
  | e :: E, hE, v, hv, j => by
    obtain ⟨_, h1, h2, h3⟩ := hE
    show red K E (fun i => K.add (v i) (K.neg (K.mul (v e.1) (e.2 i)))) j = K.zero
    cases hv with
    | head =>
      rw [h1, red_add.red_congr_all K E _ (fun _ => K.zero) (fun i => by lib_ring) j, red_zero K E j]
    | tail _ hm =>
      have hf : ∀ v, v ∈ vs E → ∃ f, f ∈ E ∧ f.2 = v := by
        intro v hv
        clear h1 h2 h3 hm
        induction E with
        | nil => exact nomatch hv
        | cons g G ih =>
          cases hv with
          | head => exact ⟨g, List.Mem.head G, rfl⟩
          | tail _ hm => obtain ⟨f, hf, he⟩ := ih hm; exact ⟨f, List.Mem.tail g hf, he⟩
      obtain ⟨f, hfE, hfv⟩ := hf v hm
      have z : v e.1 = K.zero := by rw [← hfv]; exact (h2 f hfE).2
      rw [z, red_add.red_congr_all K E _ v (fun i => by lib_ring) j]
      exact red_gen N E h3 v hm j

/-- **The reduction kills the span of E.** -/
theorem red_span (N : Nat) (E : List (Nat × (Nat → R))) (hE : Ech K N E) :
    ∀ w, InSp K N (vs E) w → ∀ j, j < N → red K E w j = K.zero := by
  intro w hw
  induction hw with
  | zero => exact fun j _ => red_zero K E j
  | gen v hv => exact fun j _ => red_gen K N E hE v hv j
  | add v w _ _ i1 i2 => exact fun j hj => by rw [red_add, i1 j hj, i2 j hj]; lib_ring
  | smul c v _ i1 => exact fun j hj => by rw [red_smul, i1 j hj]; lib_ring
  | congr v w _ he i1 => exact fun j hj => by rw [← red_congr K N E hE v w he j hj]; exact i1 j hj

/-- **Decidable membership.** Either w is in span(E), or some coordinate j < N of its reduction is nonzero
    (and then w is not in span(E)). -/
theorem mem_dec (F : DF K) (N : Nat) (E : List (Nat × (Nat → R))) (hE : Ech K N E) (w : Nat → R) :
    InSp K N (vs E) w ∨ (∃ j, j < N ∧ F.dz (red K E w j) = false ∧ ¬ InSp K N (vs E) w) := by
  have key : ∀ M, M ≤ N → (∀ j, j < M → F.dz (red K E w j) = true) ∨ (∃ j, j < M ∧ F.dz (red K E w j) = false) := by
    intro M
    induction M with
    | zero => exact fun _ => Or.inl (fun j hj => absurd hj (Nat.not_lt_zero j))
    | succ M ih =>
      intro hM
      cases ih (Nat.le_of_succ_le hM) with
      | inr h => obtain ⟨j, hj, hz⟩ := h; exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, hz⟩
      | inl h =>
        cases hd : F.dz (red K E w M)
        · exact Or.inr ⟨M, Nat.lt_succ_self M, hd⟩
        · refine Or.inl (fun j hj => ?_)
          match Nat.le.dest (Nat.le_of_lt_succ hj) with
          | ⟨0, hk⟩ => have e : j = M := hk; rw [e]; exact hd
          | ⟨k + 1, hk⟩ => exact h j (Nat.le.intro ((Nat.succ_add j k).trans hk))
  cases key N (Nat.le_refl N) with
  | inl h =>
    left
    obtain ⟨a, ha⟩ := red_split K E w
    refine InSp.congr _ _ (lcF_inSp K N (vs E) a) (fun j hj => ?_)
    rw [ha j, F.hz _ (h j hj)]; lib_ring
  | inr h =>
    obtain ⟨j, hj, hz⟩ := h
    exact Or.inr ⟨j, hj, hz, fun hm => F.hnz _ hz (red_span K N E hE w hm j hj)⟩

end LibAccEch

#print axioms LibAccEch.DF
#print axioms LibAccEch.vs
#print axioms LibAccEch.red
#print axioms LibAccEch.Ech
#print axioms LibAccEch.red_split
#print axioms LibAccEch.red_zero_at
#print axioms LibAccEch.red_piv
#print axioms LibAccEch.red_add
#print axioms LibAccEch.red_smul
#print axioms LibAccEch.red_congr
#print axioms LibAccEch.red_zero
#print axioms LibAccEch.red_gen
#print axioms LibAccEch.red_span
#print axioms LibAccEch.mem_dec

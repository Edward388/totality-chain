/-
  ym/AnimalSum — T27, cycle 48 (area law, lattice-animal count, step 9): the sum over connected masks by injection into codes.
    upTo M           all bit strings of length ≤ M;   mem_upTo
    rangeL k         0, …, k;                         mem_rangeL
    bindL            concatenation of a family of lists; mem_bindL
    filt lemmas      mem_filt_inv, distinct_filt
    cnt_le_len       #C ≤ |C|
    animal_sum       Σ_{C connected} t^#C ≤ Σ_{(A, b) ∈ U} t^A,  U = {(A, b) : A ≤ |P|, |b| ≤ D(|supp n| + wA)}
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.AnimalCode

namespace AnimalSum

open YMChain LinkIntegral GKS StrongZ2 S2cMask S2cComp S2cIter S2cSplit S2cDec S2cIdem S2cFinal AnimalInj AnimalDeg AnimalSupp AnimalCode

theorem le_succ_cases (a M : Nat) (h : a ≤ M + 1) : a = M + 1 ∨ a ≤ M :=
  (Nat.lt_or_eq_of_le h).elim (fun l => Or.inr (Nat.le_of_lt_succ l)) Or.inl

def upTo : Nat → List (List Bool)
  | 0 => masks 0
  | M + 1 => masks (M + 1) ++ upTo M

theorem mem_upTo : ∀ (M : Nat) (b : List Bool), b.length ≤ M → memL b (upTo M)
  | 0, b, h => by
    cases b with
    | nil => exact Or.inl rfl
    | cons _ _ => exact nomatch h
  | M + 1, b, h => by
    rcases le_succ_cases _ _ h with hL | h'
    · have := mem_masks b
      rw [hL] at this
      exact mem_append_l _ _ _ this
    · exact mem_append_r _ _ _ (mem_upTo M b h')

def rangeL : Nat → List Nat
  | 0 => [0]
  | k + 1 => (k + 1) :: rangeL k

theorem mem_rangeL : ∀ (k a : Nat), a ≤ k → memL a (rangeL k)
  | 0, a, h => by
    cases a with
    | zero => exact Or.inl rfl
    | succ _ => exact nomatch h
  | k + 1, a, h => by
    rcases le_succ_cases _ _ h with hA | h'
    · exact Or.inl hA
    · exact Or.inr (mem_rangeL k _ h')

def bindL {A B : Type} : List A → (A → List B) → List B
  | [], _ => []
  | a :: l, f => f a ++ bindL l f

theorem mem_bindL {A B : Type} (f : A → List B) (y : B) (a : A) (hy : memL y (f a)) : ∀ l : List A, memL a l → memL y (bindL l f)
  | [], h => absurd h id
  | x :: l, h => by
    rcases h with e | e
    · rw [← e]; exact mem_append_l _ _ _ hy
    · exact mem_append_r _ _ _ (mem_bindL f y a hy l e)

theorem mem_filt_inv {A : Type} (p : A → Bool) (a : A) : ∀ l : List A, memL a (filt p l) → memL a l ∧ p a = true
  | [], h => absurd h id
  | x :: l, h => by
    by_cases hx : p x = true
    · have h' : memL a (x :: filt p l) := by
        have e : filt p (x :: l) = x :: filt p l := by
          show (if p x = true then x :: filt p l else filt p l) = _
          rw [FiniteRecChain.ite_pos' _ _ hx]
        rw [e] at h; exact h
      rcases h' with e | e
      · exact ⟨Or.inl e, by rw [e]; exact hx⟩
      · have r := mem_filt_inv p a l e
        exact ⟨Or.inr r.1, r.2⟩
    · have h' : memL a (filt p l) := by
        have e : filt p (x :: l) = filt p l := by
          show (if p x = true then x :: filt p l else filt p l) = _
          rw [FiniteRecChain.ite_neg' _ _ hx]
        rw [e] at h; exact h
      have r := mem_filt_inv p a l h'
      exact ⟨Or.inr r.1, r.2⟩

theorem distinct_filt {A : Type} (p : A → Bool) : ∀ l : List A, distinctL l → distinctL (filt p l)
  | [], _ => trivial
  | x :: l, h => by
    by_cases hx : p x = true
    · show distinctL (if p x = true then x :: filt p l else filt p l)
      rw [FiniteRecChain.ite_pos' _ _ hx]
      exact ⟨fun hm => h.1 (mem_filt_inv p x l hm).1, distinct_filt p l h.2⟩
    · show distinctL (if p x = true then x :: filt p l else filt p l)
      rw [FiniteRecChain.ite_neg' _ _ hx]
      exact distinct_filt p l h.2

theorem cnt_le_len : ∀ C : List Bool, cnt C ≤ C.length
  | [] => Nat.le_refl 0
  | x :: C => by
    show (if x = true then 1 else 0) + cnt C ≤ C.length + 1
    rw [Nat.add_comm]
    apply Nat.add_le_add (cnt_le_len C)
    cases x
    · exact Nat.zero_le 1
    · exact Nat.le_refl 1

def codeSet (P : List (List Nat)) (n : List Nat) (D w : Nat) : List (Nat × List Bool) :=
  bindL (rangeL P.length) (fun A => (upTo (D * (nz n + w * A))).map (fun b => (A, b)))

section Main
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- **Σ_{C connected to n} t^#C ≤ Σ_{(A, b) ∈ codeSet} t^A.** -/
theorem animal_sum (h1 : O.le K.zero K.one) (t : R) (ht : O.le K.zero t) (P : List (List Nat)) (n : List Nat) (D w : Nat)
    (hD : allLe (degV P) D) (hw : allQ P w) :
    O.le (sumK K (fun C => pwR K t (cnt C)) (filt (conn P n) (masks P.length)))
      (sumK K (fun y => pwR K t y.1) (codeSet P n D w)) := by
  have hconn : ∀ C, memL C (filt (conn P n) (masks P.length)) → P.length = C.length ∧ (iter P C n P.length).1 = C := by
    intro C hC
    have r := mem_filt_inv _ C _ hC
    exact ⟨(len_masks _ C r.1).symm, of_decide_eq_true r.2⟩
  refine InjSum.inj_le K O (fun y : Nat × List Bool => pwR K t y.1) (fun y => pw_nn K O h1 t ht y.1)
    (fun C => (cnt C, code P C n)) _ _ (distinct_filt _ _ (distinct_masks _)) ?_ ?_
  · intro C hC
    obtain ⟨hm, hc⟩ := hconn C hC
    have hA : cnt C ≤ P.length := by rw [hm]; exact cnt_le_len C
    exact mem_bindL _ (cnt C, code P C n) (cnt C)
      (mem_map (fun b => (cnt C, b)) (code P C n) _ (mem_upTo _ _ (code_short P C n D w hm hD hw hc)))
      _ (mem_rangeL _ _ hA)
  · intro C C' hC hC' e
    obtain ⟨hm, hc⟩ := hconn C hC
    obtain ⟨hm', hc'⟩ := hconn C' hC'
    exact code_inj P n C C' hm hm' hc hc' (congrArg (fun y : Nat × List Bool => y.2) e)

end Main

end AnimalSum

#print axioms AnimalSum.le_succ_cases
#print axioms AnimalSum.upTo
#print axioms AnimalSum.mem_upTo
#print axioms AnimalSum.rangeL
#print axioms AnimalSum.mem_rangeL
#print axioms AnimalSum.bindL
#print axioms AnimalSum.mem_bindL
#print axioms AnimalSum.mem_filt_inv
#print axioms AnimalSum.distinct_filt
#print axioms AnimalSum.cnt_le_len
#print axioms AnimalSum.codeSet
#print axioms AnimalSum.animal_sum

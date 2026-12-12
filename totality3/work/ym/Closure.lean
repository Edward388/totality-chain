/-
  ym/Closure — T45, cycle 29 (Lad1, ℤ₂, any dimension): the connected part of a plaquette set, abstractly.

  Masks are List Bool of a fixed length N. V : mask → mask is inflationary (A ≤ V A). For a mask S,
    iter S 0 = ∅,   iter S (k+1) = S ∧ V (iter S k)          ("add every plaquette of S reached from what we have")
    cl S = iter S N.
  Results:
    iter_le_S, iter_mono      iter S k ⊆ S and the iterates increase
    iter_step                 either iter S (k+1) = iter S k, or iter S (k+1) has ≥ k+1 elements
    cl_fix                    S ∧ V (cl S) = cl S      (after N steps nothing more is reached)
    cl_le                     cl S ⊆ S
    cl_idem                   cl (cl S) = cl S         (the connected part of the connected part is itself)
  With V A = A ∨ {plaquettes touching the loop or a plaquette of A} (cycle 30) cl S is the part of S connected to the
  loop, and cl_fix says that S \ cl S touches neither the loop nor cl S — the hypothesis of Decouple.

  Lean 4 core only, proofs by hand, no axioms.
-/

namespace Closure

def leB : List Bool → List Bool → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | a :: x, b :: y => (a = true → b = true) ∧ leB x y

def cnt : List Bool → Nat
  | [] => 0
  | true :: x => cnt x + 1
  | false :: x => cnt x

def andB : List Bool → List Bool → List Bool
  | [], _ => []
  | _ :: _, [] => []
  | a :: x, b :: y => (a && b) :: andB x y

def fz : Nat → List Bool
  | 0 => []
  | N + 1 => false :: fz N

theorem leB_refl : ∀ x : List Bool, leB x x
  | [] => trivial
  | _ :: x => ⟨id, leB_refl x⟩

theorem leB_trans : ∀ x y z : List Bool, leB x y → leB y z → leB x z
  | [], [], [], _, _ => trivial
  | [], [], _ :: _, _, h => h.elim
  | [], _ :: _, _, h, _ => h.elim
  | _ :: _, [], _, h, _ => h.elim
  | _ :: _, _ :: _, [], _, h => h.elim
  | _ :: x, _ :: y, _ :: z, h1, h2 => ⟨fun h => h2.1 (h1.1 h), leB_trans x y z h1.2 h2.2⟩

theorem leB_len : ∀ x y : List Bool, leB x y → x.length = y.length
  | [], [], _ => rfl
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | _ :: x, _ :: y, h => congrArg Nat.succ (leB_len x y h.2)

theorem cnt_le_len : ∀ x : List Bool, cnt x ≤ x.length
  | [] => Nat.le_refl 0
  | true :: x => Nat.succ_le_succ (cnt_le_len x)
  | false :: x => Nat.le_succ_of_le (cnt_le_len x)

theorem leB_cnt : ∀ x y : List Bool, leB x y → cnt x ≤ cnt y
  | [], [], _ => Nat.le_refl 0
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | false :: x, false :: y, h => leB_cnt x y h.2
  | false :: x, true :: y, h => Nat.le_succ_of_le (leB_cnt x y h.2)
  | true :: _, false :: _, h => absurd (h.1 rfl) Bool.noConfusion
  | true :: x, true :: y, h => Nat.succ_le_succ (leB_cnt x y h.2)

theorem leB_cnt_lt : ∀ x y : List Bool, leB x y → x ≠ y → cnt x < cnt y
  | [], [], _, hne => absurd rfl hne
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim
  | false :: x, false :: y, h, hne => leB_cnt_lt x y h.2 (fun e => hne (by rw [e]))
  | false :: x, true :: y, h, _ => Nat.lt_succ_of_le (leB_cnt x y h.2)
  | true :: _, false :: _, h, _ => absurd (h.1 rfl) Bool.noConfusion
  | true :: x, true :: y, h, hne => Nat.succ_lt_succ (leB_cnt_lt x y h.2 (fun e => hne (by rw [e])))

theorem andB_le : ∀ S X : List Bool, S.length = X.length → leB (andB S X) S
  | [], _, _ => trivial
  | _ :: _, [], h => absurd h Nat.noConfusion
  | a :: S, b :: X, h => ⟨fun e => by cases a <;> cases b <;> first | rfl | exact e, andB_le S X (Nat.succ.inj h)⟩

theorem le_andB : ∀ A S X : List Bool, leB A S → leB A X → leB A (andB S X)
  | [], [], [], _, _ => trivial
  | [], [], _ :: _, _, h => h.elim
  | [], _ :: _, _, h, _ => h.elim
  | _ :: _, [], _, h, _ => h.elim
  | _ :: _, _ :: _, [], _, h => h.elim
  | a :: A, s :: S, x :: X, h1, h2 => ⟨fun e => by rw [h1.1 e, h2.1 e]; rfl, le_andB A S X h1.2 h2.2⟩

theorem andB_congr : ∀ S S' X : List Bool, leB (andB S X) S' → leB S' S → andB S' X = andB S X
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => h.elim
  | _ :: _, [], _, _, h => h.elim
  | _ :: _, _ :: _, [], _, _ => rfl
  | s :: S, s' :: S', x :: X, h1, h2 => by
    show (s' && x) :: andB S' X = (s && x) :: andB S X
    rw [andB_congr S S' X h1.2 h2.2]
    have k1 : (s && x) = true → s' = true := h1.1
    have k2 : s' = true → s = true := h2.1
    cases s <;> cases s' <;> cases x <;> first | rfl | exact absurd (k2 rfl) Bool.noConfusion | exact absurd (k1 rfl) Bool.noConfusion

theorem fz_le : ∀ (N : Nat) (S : List Bool), S.length = N → leB (fz N) S
  | 0, [], _ => trivial
  | 0, _ :: _, h => absurd h Nat.noConfusion
  | _ + 1, [], h => absurd h Nat.noConfusion
  | N + 1, _ :: S, h => ⟨fun e => absurd e Bool.noConfusion, fz_le N S (Nat.succ.inj h)⟩

section
variable (V : List Bool → List Bool) (N : Nat)

def iter (S : List Bool) : Nat → List Bool
  | 0 => fz N
  | k + 1 => andB S (V (iter S k))

def cl (S : List Bool) : List Bool := iter V N S N


theorem iter_le_S (hV : ∀ A : List Bool, A.length = N → leB A (V A)) (S : List Bool) (hS : S.length = N) : ∀ k, leB (iter V N S k) S
  | 0 => fz_le N S hS
  | k + 1 => by
    have hl : (iter V N S k).length = N := (leB_len _ _ (iter_le_S hV S hS k)).trans hS
    exact andB_le S _ (hS.trans (hl.symm.trans (leB_len _ _ (hV _ hl))))

theorem iter_len (hV : ∀ A : List Bool, A.length = N → leB A (V A)) (S : List Bool) (hS : S.length = N) (k : Nat) : (iter V N S k).length = N :=
  (leB_len _ _ (iter_le_S V N hV S hS k)).trans hS

theorem iter_succ_ge (hV : ∀ A : List Bool, A.length = N → leB A (V A)) (S : List Bool) (hS : S.length = N) (k : Nat) : leB (iter V N S k) (iter V N S (k + 1)) :=
  le_andB _ S _ (iter_le_S V N hV S hS k) (hV _ (iter_len V N hV S hS k))

theorem iter_step (hV : ∀ A : List Bool, A.length = N → leB A (V A)) (S : List Bool) (hS : S.length = N) :
    ∀ k, iter V N S (k + 1) = iter V N S k ∨ k + 1 ≤ cnt (iter V N S (k + 1))
  | 0 => by
    by_cases e : iter V N S 1 = iter V N S 0
    · exact Or.inl e
    · exact Or.inr (Nat.lt_of_le_of_lt (Nat.zero_le _)
        (leB_cnt_lt _ _ (iter_succ_ge V N hV S hS 0) (fun h => e h.symm)))
  | k + 1 => by
    cases iter_step hV S hS k with
    | inl e =>
      refine Or.inl ?_
      show andB S (V (iter V N S (k + 1))) = andB S (V (iter V N S k))
      rw [e]
    | inr h =>
      by_cases e : iter V N S (k + 2) = iter V N S (k + 1)
      · exact Or.inl e
      · exact Or.inr (Nat.lt_of_le_of_lt h
          (leB_cnt_lt _ _ (iter_succ_ge V N hV S hS (k + 1)) (fun h' => e h'.symm)))

/-- **Fixpoint**: after N steps nothing more is reached. -/
theorem cl_fix (hV : ∀ A : List Bool, A.length = N → leB A (V A)) (S : List Bool) (hS : S.length = N) : andB S (V (cl V N S)) = cl V N S := by
  show iter V N S (N + 1) = iter V N S N
  cases iter_step V N hV S hS N with
  | inl e => exact e
  | inr h =>
    have h2 := cnt_le_len (iter V N S (N + 1))
    rw [iter_len V N hV S hS] at h2
    exact absurd (Nat.le_trans h h2) (Nat.not_succ_le_self N)

theorem cl_le (hV : ∀ A : List Bool, A.length = N → leB A (V A)) (S : List Bool) (hS : S.length = N) : leB (cl V N S) S := iter_le_S V N hV S hS N

theorem cl_len (hV : ∀ A : List Bool, A.length = N → leB A (V A)) (S : List Bool) (hS : S.length = N) : (cl V N S).length = N := iter_len V N hV S hS N

theorem iter_late (hV : ∀ A : List Bool, A.length = N → leB A (V A)) (S : List Bool) (hS : S.length = N) : ∀ j, iter V N S (N + j) = cl V N S
  | 0 => rfl
  | j + 1 => by
    show andB S (V (iter V N S (N + j))) = cl V N S
    rw [iter_late hV S hS j]
    exact cl_fix V N hV S hS

theorem iter_chain (hV : ∀ A : List Bool, A.length = N → leB A (V A)) (S : List Bool) (hS : S.length = N) (k : Nat) : ∀ j, leB (iter V N S k) (iter V N S (k + j))
  | 0 => leB_refl _
  | j + 1 => leB_trans _ _ _ (iter_chain hV S hS k j) (iter_succ_ge V N hV S hS (k + j))

theorem split_nat : ∀ k N : Nat, (∃ d, k + d = N) ∨ (∃ j, k = N + j)
  | k, 0 => Or.inr ⟨k, (Nat.zero_add k).symm⟩
  | 0, N + 1 => Or.inl ⟨N + 1, Nat.zero_add _⟩
  | k + 1, N + 1 => by
    cases split_nat k N with
    | inl h => obtain ⟨d, h⟩ := h; exact Or.inl ⟨d, by rw [Nat.succ_add, h]⟩
    | inr h => obtain ⟨j, h⟩ := h; exact Or.inr ⟨j, by rw [h, Nat.succ_add]⟩

theorem iter_le_cl (hV : ∀ A : List Bool, A.length = N → leB A (V A)) (S : List Bool) (hS : S.length = N) (k : Nat) :
    leB (iter V N S k) (cl V N S) := by
  cases split_nat k N with
  | inl h =>
    obtain ⟨d, h⟩ := h
    have := iter_chain V N hV S hS k d
    rw [h] at this
    exact this
  | inr h =>
    obtain ⟨j, h⟩ := h
    rw [h, iter_late V N hV S hS j]
    exact leB_refl _

/-- **Idempotence**: the connected part of the connected part is itself. -/
theorem cl_idem (hV : ∀ A : List Bool, A.length = N → leB A (V A)) (S : List Bool) (hS : S.length = N) : cl V N (cl V N S) = cl V N S := by
  have key : ∀ k, iter V N (cl V N S) k = iter V N S k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      show andB (cl V N S) (V (iter V N (cl V N S) k)) = andB S (V (iter V N S k))
      rw [ih]
      exact andB_congr S (cl V N S) _ (iter_le_cl V N hV S hS (k + 1)) (cl_le V N hV S hS)
  exact key N

end

end Closure

#print axioms Closure.leB_trans
#print axioms Closure.cnt_le_len
#print axioms Closure.leB_cnt_lt
#print axioms Closure.andB_congr
#print axioms Closure.iter_step
#print axioms Closure.cl_fix
#print axioms Closure.cl_le
#print axioms Closure.iter_le_cl
#print axioms Closure.cl_idem

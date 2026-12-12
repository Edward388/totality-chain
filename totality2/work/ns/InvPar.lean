/-
  ns/InvPar.lean — T37 goal NS-CN1c-2 (parity tool): for an involution τ of a duplicate-free list l (τ maps members
  to members and τ(τ y) = y on l), |l| = #{fixed points of τ in l} + 2c. Proved by strong induction on |l|: a fixed
  head is removed alone, a non-fixed head a is removed together with τ a. With two involutions on the same list the
  numbers of fixed points have the same parity (the door-in/door-out argument of Sperner's lemma).
    fb, fixC, erase1, ND               fixed-point indicator and count, removal of one element, no duplicates
    mem_erase_of, mem_of_mem_erase, ne_of_mem_erase, len_erase, nd_erase, fixC_erase
    parity                             ∃ c, |l| = fixC τ l + 2c
    parity2                            fixC τ l + 2a = fixC σ l + 2b for some a, b
  Lean 4 core only. Proofs by hand.
-/

namespace InvPar

section
variable {A : Type} (dec : DecidableEq A)

/-- 1 if τ fixes a, else 0. -/
def fb (τ : A → A) (a : A) : Nat :=
  match dec (τ a) a with
  | isTrue _ => 1
  | isFalse _ => 0

/-- The number of fixed points of τ in l. -/
def fixC (τ : A → A) : List A → Nat
  | [] => 0
  | a :: l => fixC τ l + fb dec τ a

/-- Remove the first occurrence of x. -/
def erase1 (x : A) : List A → List A
  | [] => []
  | a :: l =>
    match dec a x with
    | isTrue _ => l
    | isFalse _ => a :: erase1 x l

/-- No duplicates. -/
def ND : List A → Prop
  | [] => True
  | a :: l => ¬ a ∈ l ∧ ND l

theorem fb_fix (τ : A → A) (a : A) (h : τ a = a) : fb dec τ a = 1 := by
  unfold fb
  cases dec (τ a) a with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

theorem fb_nfix (τ : A → A) (a : A) (h : ¬ τ a = a) : fb dec τ a = 0 := by
  unfold fb
  cases dec (τ a) a with
  | isTrue hy => exact absurd hy h
  | isFalse _ => rfl

theorem erase_eq (x a : A) (l : List A) (h : a = x) : erase1 dec x (a :: l) = l := by
  show (match dec a x with
    | isTrue _ => l
    | isFalse _ => a :: erase1 dec x l) = l
  cases dec a x with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

theorem erase_ne (x a : A) (l : List A) (h : ¬ a = x) : erase1 dec x (a :: l) = a :: erase1 dec x l := by
  show (match dec a x with
    | isTrue _ => l
    | isFalse _ => a :: erase1 dec x l) = a :: erase1 dec x l
  cases dec a x with
  | isTrue hy => exact absurd hy h
  | isFalse _ => rfl

theorem mem_erase_of (x y : A) : ∀ l : List A, y ∈ l → ¬ y = x → y ∈ erase1 dec x l
  | [], h, _ => nomatch h
  | a :: l, h, hne => by
    cases dec a x with
    | isTrue hax =>
      rw [erase_eq dec x a l hax]
      cases h with
      | head => exact absurd hax hne
      | tail _ h' => exact h'
    | isFalse hax =>
      rw [erase_ne dec x a l hax]
      cases h with
      | head => exact List.Mem.head _
      | tail _ h' => exact List.Mem.tail _ (mem_erase_of x y l h' hne)

theorem mem_of_mem_erase (x y : A) : ∀ l : List A, y ∈ erase1 dec x l → y ∈ l
  | [], h => nomatch h
  | a :: l, h => by
    cases dec a x with
    | isTrue hax =>
      rw [erase_eq dec x a l hax] at h
      exact List.Mem.tail _ h
    | isFalse hax =>
      rw [erase_ne dec x a l hax] at h
      cases h with
      | head => exact List.Mem.head _
      | tail _ h' => exact List.Mem.tail _ (mem_of_mem_erase x y l h')

theorem len_erase (x : A) : ∀ l : List A, x ∈ l → (erase1 dec x l).length + 1 = l.length
  | [], h => nomatch h
  | a :: l, h => by
    cases dec a x with
    | isTrue hax =>
      show (erase1 dec x (a :: l)).length + 1 = l.length + 1
      rw [erase_eq dec x a l hax]
    | isFalse hax =>
      rw [erase_ne dec x a l hax]
      cases h with
      | head => exact absurd rfl hax
      | tail _ h' =>
        show (erase1 dec x l).length + 1 + 1 = l.length + 1
        rw [len_erase x l h']

theorem nd_erase (x : A) : ∀ l : List A, ND l → ND (erase1 dec x l)
  | [], _ => trivial
  | a :: l, nd => by
    cases dec a x with
    | isTrue hax =>
      rw [erase_eq dec x a l hax]
      exact nd.2
    | isFalse hax =>
      rw [erase_ne dec x a l hax]
      exact ⟨fun h => nd.1 (mem_of_mem_erase dec x a l h), nd_erase x l nd.2⟩

theorem fixC_erase (τ : A → A) (x : A) (hx : ¬ τ x = x) : ∀ l : List A, x ∈ l →
    fixC dec τ (erase1 dec x l) = fixC dec τ l
  | [], h => nomatch h
  | a :: l, h => by
    cases dec a x with
    | isTrue hax =>
      rw [erase_eq dec x a l hax]
      show fixC dec τ l = fixC dec τ l + fb dec τ a
      rw [hax, fb_nfix dec τ x hx, Nat.add_zero]
    | isFalse hax =>
      rw [erase_ne dec x a l hax]
      cases h with
      | head => exact absurd rfl hax
      | tail _ h' =>
        show fixC dec τ (erase1 dec x l) + fb dec τ a = fixC dec τ l + fb dec τ a
        rw [fixC_erase τ x hx l h']

theorem mem_cons {x a : A} {l : List A} (h : x ∈ a :: l) : x = a ∨ x ∈ l := by
  cases h with
  | head => exact Or.inl rfl
  | tail _ h' => exact Or.inr h'

theorem ne_of_mem_erase (x y : A) : ∀ l : List A, ND l → y ∈ erase1 dec x l → ¬ y = x
  | [], _, h => nomatch h
  | a :: l, nd, h => by
    cases dec a x with
    | isTrue hax =>
      rw [erase_eq dec x a l hax] at h
      intro e
      rw [e, ← hax] at h
      exact nd.1 h
    | isFalse hax =>
      rw [erase_ne dec x a l hax] at h
      cases mem_cons h with
      | inl h1 => exact fun e => hax (h1.symm.trans e)
      | inr h1 => exact ne_of_mem_erase x y l nd.2 h1

/-- **Parity of the fixed points of an involution of a list.** -/
theorem parity (τ : A → A) : ∀ (n : Nat) (l : List A), l.length ≤ n → ND l → (∀ y, y ∈ l → τ y ∈ l) →
    (∀ y, y ∈ l → τ (τ y) = y) → ∃ c, l.length = fixC dec τ l + 2 * c
  | _, [], _, _, _, _ => ⟨0, rfl⟩
  | 0, _ :: _, hn, _, _, _ => absurd hn (Nat.not_succ_le_zero _)
  | n + 1, a :: l, hn, nd, hcl, hinv => by
    have hn' : l.length ≤ n := Nat.le_of_succ_le_succ hn
    have hinvl : ∀ y, y ∈ l → τ (τ y) = y := fun y hy => hinv y (List.Mem.tail _ hy)
    have haa : τ (τ a) = a := hinv a (List.Mem.head _)
    cases dec (τ a) a with
    | isTrue hfix =>
      have hcl' : ∀ y, y ∈ l → τ y ∈ l := fun y hy => by
        cases mem_cons (hcl y (List.Mem.tail _ hy)) with
        | inr h' => exact h'
        | inl e =>
          exfalso
          have ya : y = a := (hinvl y hy).symm.trans ((congrArg τ e).trans hfix)
          rw [ya] at hy
          exact nd.1 hy
      obtain ⟨c, hc⟩ := parity τ n l hn' nd.2 hcl' hinvl
      refine ⟨c, ?_⟩
      show l.length + 1 = fixC dec τ l + fb dec τ a + 2 * c
      calc l.length + 1 = fixC dec τ l + 2 * c + 1 := congrArg (· + 1) hc
        _ = fixC dec τ l + 1 + 2 * c := Nat.add_right_comm _ _ _
        _ = fixC dec τ l + fb dec τ a + 2 * c := by rw [fb_fix dec τ a hfix]
    | isFalse hnf =>
      have hta : τ a ∈ l := by
        cases mem_cons (hcl a (List.Mem.head _)) with
        | inl e => exact absurd e hnf
        | inr h' => exact h'
      have nd2 := nd_erase dec (τ a) l nd.2
      have hlen := len_erase dec (τ a) l hta
      have hn2 : (erase1 dec (τ a) l).length ≤ n := by
        rw [← hlen] at hn'
        exact Nat.le_trans (Nat.le_succ _) hn'
      have hcl2 : ∀ y, y ∈ erase1 dec (τ a) l → τ y ∈ erase1 dec (τ a) l := fun y hy => by
        have hy1 := mem_of_mem_erase dec (τ a) y l hy
        have hy2 := ne_of_mem_erase dec (τ a) y l nd.2 hy
        cases mem_cons (hcl y (List.Mem.tail _ hy1)) with
        | inl e =>
          exfalso
          exact hy2 ((hinvl y hy1).symm.trans (congrArg τ e))
        | inr h' =>
          apply mem_erase_of dec (τ a) (τ y) l h'
          intro e
          have ya : y = a := (hinvl y hy1).symm.trans ((congrArg τ e).trans haa)
          rw [ya] at hy1
          exact nd.1 hy1
      have hinv2 : ∀ y, y ∈ erase1 dec (τ a) l → τ (τ y) = y := fun y hy =>
        hinvl y (mem_of_mem_erase dec (τ a) y l hy)
      obtain ⟨c, hc⟩ := parity τ n (erase1 dec (τ a) l) hn2 nd2 hcl2 hinv2
      have hx : ¬ τ (τ a) = τ a := fun e => hnf (haa.symm.trans e).symm
      have e2 : fixC dec τ l = fixC dec τ (erase1 dec (τ a) l) := (fixC_erase dec τ (τ a) hx l hta).symm
      have e1 : l.length = fixC dec τ (erase1 dec (τ a) l) + 2 * c + 1 := by
        rw [← hlen, hc]
      refine ⟨c + 1, ?_⟩
      show l.length + 1 = fixC dec τ l + fb dec τ a + 2 * (c + 1)
      calc l.length + 1 = fixC dec τ (erase1 dec (τ a) l) + 2 * c + 1 + 1 := congrArg (· + 1) e1
        _ = fixC dec τ (erase1 dec (τ a) l) + 0 + 2 * (c + 1) := rfl
        _ = fixC dec τ l + fb dec τ a + 2 * (c + 1) := by rw [e2, fb_nfix dec τ a hnf]

/-- **Two involutions of the same list have fixed-point counts of the same parity.** -/
theorem parity2 (τ σ : A → A) (l : List A) (nd : ND l)
    (hτ : ∀ y, y ∈ l → τ y ∈ l) (hτ2 : ∀ y, y ∈ l → τ (τ y) = y)
    (hσ : ∀ y, y ∈ l → σ y ∈ l) (hσ2 : ∀ y, y ∈ l → σ (σ y) = y) :
    ∃ a b, fixC dec τ l + 2 * a = fixC dec σ l + 2 * b := by
  obtain ⟨a, ha⟩ := parity dec τ l.length l (Nat.le_refl _) nd hτ hτ2
  obtain ⟨b, hb⟩ := parity dec σ l.length l (Nat.le_refl _) nd hσ hσ2
  exact ⟨a, b, ha.symm.trans hb⟩

end

end InvPar

#print axioms InvPar.fb
#print axioms InvPar.fixC
#print axioms InvPar.erase1
#print axioms InvPar.ND
#print axioms InvPar.fb_fix
#print axioms InvPar.fb_nfix
#print axioms InvPar.erase_eq
#print axioms InvPar.erase_ne
#print axioms InvPar.mem_erase_of
#print axioms InvPar.mem_of_mem_erase
#print axioms InvPar.len_erase
#print axioms InvPar.nd_erase
#print axioms InvPar.fixC_erase
#print axioms InvPar.mem_cons
#print axioms InvPar.ne_of_mem_erase
#print axioms InvPar.parity
#print axioms InvPar.parity2

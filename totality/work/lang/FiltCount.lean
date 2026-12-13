/-
  lang/FiltCount — counting a decidable sublist (LGL P2d-0, T4, K7c, MG9d-3c-3b, toward choosing the roots of the
  layer polynomial in Tower.galois). For a Boolean test p on a list l:
      |filt p l| + |filt (not p) l| = |l|                                                        (filt_split)
      a + b = A + B, a ≤ A, b ≤ B  ⇒  a = A                                                       (eq_of_bounds)
      q ⇒ p on l and |filt q l| = |filt p l|  ⇒  p ⇒ q on l                                       (filt_eq_of_len)
  so a decreasing family of tests with constant count is constant. Sublists (filt, tk) keep the hypotheses of the
  root bound lang/HSplitE: pairwise distinctness AllPair and AllRoot (allPair_filt, allPair_tk, allRoot_sub).
    filt, tk, mem_filt, mem_filt_of, filt_len_le, filt_split, filt_mono_len, filt_eq_of_len, eq_of_bounds, tk_len,
    mem_tk, pair_sub, allPair_filt, allPair_tk, allRoot_sub
  Lean 4 core plus lang/HSplitC; proofs by hand, no axioms.
-/
import lang.HSplitC

namespace FiltCount

open DetChain
open HSplitC (PairInv AllPair AllRoot)

section
variable {A : Type}

/-- the entries passing p, in order. -/
def filt (p : A → Bool) : List A → List A
  | [] => []
  | a :: l =>
    match p a with
    | true => a :: filt p l
    | false => filt p l

/-- the first n entries. -/
def tk : Nat → List A → List A
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, a :: l => a :: tk n l

theorem filt_t (p : A → Bool) (a : A) (l : List A) (hp : p a = true) : filt p (a :: l) = a :: filt p l := by
  show (match p a with | true => a :: filt p l | false => filt p l) = _
  rw [hp]

theorem filt_f (p : A → Bool) (a : A) (l : List A) (hp : p a = false) : filt p (a :: l) = filt p l := by
  show (match p a with | true => a :: filt p l | false => filt p l) = _
  rw [hp]

theorem mem_filt (p : A → Bool) (x : A) : ∀ l : List A, x ∈ filt p l → x ∈ l ∧ p x = true
  | [], h => nomatch h
  | a :: l, h => by
    cases hp : p a with
    | true =>
      rw [filt_t p a l hp] at h
      cases h with
      | head => exact ⟨List.Mem.head l, hp⟩
      | tail _ h2 =>
        obtain ⟨h3, h4⟩ := mem_filt p x l h2
        exact ⟨List.Mem.tail a h3, h4⟩
    | false =>
      rw [filt_f p a l hp] at h
      obtain ⟨h3, h4⟩ := mem_filt p x l h
      exact ⟨List.Mem.tail a h3, h4⟩

theorem mem_filt_of (p : A → Bool) (x : A) : ∀ l : List A, x ∈ l → p x = true → x ∈ filt p l
  | [], h, _ => nomatch h
  | a :: l, h, hx => by
    cases h with
    | head => rw [filt_t p x l hx]; exact List.Mem.head _
    | tail _ h2 =>
      cases hp : p a with
      | true => rw [filt_t p a l hp]; exact List.Mem.tail a (mem_filt_of p x l h2 hx)
      | false => rw [filt_f p a l hp]; exact mem_filt_of p x l h2 hx

theorem filt_len_le (p : A → Bool) : ∀ l : List A, (filt p l).length ≤ l.length
  | [] => Nat.le_refl 0
  | a :: l => by
    cases hp : p a with
    | true => rw [filt_t p a l hp]; exact Nat.succ_le_succ (filt_len_le p l)
    | false => rw [filt_f p a l hp]; exact Nat.le_succ_of_le (filt_len_le p l)

/-- **the two parts add up.** -/
theorem filt_split (p : A → Bool) : ∀ l : List A, (filt p l).length + (filt (fun x => !p x) l).length = l.length
  | [] => rfl
  | a :: l => by
    cases hp : p a with
    | true =>
      rw [filt_t p a l hp, filt_f (fun x => !p x) a l (by show (!p a) = false; rw [hp]; rfl)]
      show (filt p l).length + 1 + _ = l.length + 1
      rw [Nat.add_right_comm, filt_split p l]
    | false =>
      rw [filt_f p a l hp, filt_t (fun x => !p x) a l (by show (!p a) = true; rw [hp]; rfl)]
      show _ + ((filt (fun x => !p x) l).length + 1) = l.length + 1
      rw [← Nat.add_assoc, filt_split p l]

theorem filt_mono_len (p q : A → Bool) : ∀ l : List A, (∀ x, x ∈ l → q x = true → p x = true) →
    (filt q l).length ≤ (filt p l).length
  | [], _ => Nat.le_refl 0
  | a :: l, h => by
    have h' : ∀ x, x ∈ l → q x = true → p x = true := fun x hx => h x (List.Mem.tail a hx)
    cases hq : q a with
    | true =>
      rw [filt_t q a l hq, filt_t p a l (h a (List.Mem.head l) hq)]
      exact Nat.succ_le_succ (filt_mono_len p q l h')
    | false =>
      rw [filt_f q a l hq]
      cases hp : p a with
      | true => rw [filt_t p a l hp]; exact Nat.le_succ_of_le (filt_mono_len p q l h')
      | false => rw [filt_f p a l hp]; exact filt_mono_len p q l h'

/-- **q ⇒ p with equal counts gives p ⇒ q.** -/
theorem filt_eq_of_len (p q : A → Bool) : ∀ l : List A, (∀ x, x ∈ l → q x = true → p x = true) →
    (filt q l).length = (filt p l).length → ∀ x, x ∈ l → p x = true → q x = true
  | [], _, _, _, hx, _ => nomatch hx
  | a :: l, h, hlen, x, hx, hpx => by
    have h' : ∀ x, x ∈ l → q x = true → p x = true := fun x hx => h x (List.Mem.tail a hx)
    cases hq : q a with
    | true =>
      rw [filt_t q a l hq, filt_t p a l (h a (List.Mem.head l) hq)] at hlen
      cases hx with
      | head => exact hq
      | tail _ hx2 => exact filt_eq_of_len p q l h' (Nat.succ.inj hlen) x hx2 hpx
    | false =>
      rw [filt_f q a l hq] at hlen
      cases hp : p a with
      | true =>
        rw [filt_t p a l hp] at hlen
        exact False.elim (Nat.not_succ_le_self _ (Nat.le_trans (Nat.le_of_eq hlen.symm) (filt_mono_len p q l h')))
      | false =>
        rw [filt_f p a l hp] at hlen
        cases hx with
        | head => rw [hp] at hpx; exact Bool.noConfusion hpx
        | tail _ hx2 => exact filt_eq_of_len p q l h' hlen x hx2 hpx

theorem tk_len : ∀ (n : Nat) (l : List A), n ≤ l.length → (tk n l).length = n
  | 0, _, _ => rfl
  | _ + 1, [], h => nomatch h
  | n + 1, _ :: l, h => congrArg Nat.succ (tk_len n l (Nat.le_of_succ_le_succ h))

theorem mem_tk (x : A) : ∀ (n : Nat) (l : List A), x ∈ tk n l → x ∈ l
  | 0, _, h => nomatch h
  | _ + 1, [], h => nomatch h
  | n + 1, a :: l, h => by
    cases h with
    | head => exact List.Mem.head l
    | tail _ h2 => exact List.Mem.tail a (mem_tk x n l h2)

end

/-- a + b = A + B, a ≤ A, b ≤ B ⇒ a = A. -/
theorem eq_of_bounds (a b A B : Nat) (h : a + b = A + B) (ha : a ≤ A) (hb : b ≤ B) : a = A :=
  match Nat.lt_or_ge a A with
  | Or.inl hlt => False.elim (Nat.lt_irrefl (A + B) (Nat.lt_of_le_of_lt (Nat.le_of_eq h.symm)
      (Nat.add_lt_add_of_lt_of_le hlt hb)))
  | Or.inr hge => Nat.le_antisymm ha hge

section
variable {R : Type} (K : CRing R)

theorem pair_sub (m D t : R) (L L' : List R) (hs : ∀ s, s ∈ L' → s ∈ L) (h : PairInv K m D t L) :
    PairInv K m D t L' := fun s hs' => h s (hs s hs')

theorem allPair_filt (m D : R) (p : R → Bool) : ∀ T : List R, AllPair K m D T → AllPair K m D (filt p T)
  | [], _ => trivial
  | a :: T, h => by
    cases hp : p a with
    | true =>
      rw [filt_t p a T hp]
      exact ⟨pair_sub K m D a T _ (fun s hs => (mem_filt p s T hs).1) h.1, allPair_filt m D p T h.2⟩
    | false =>
      rw [filt_f p a T hp]
      exact allPair_filt m D p T h.2

theorem allPair_tk (m D : R) : ∀ (n : Nat) (T : List R), AllPair K m D T → AllPair K m D (tk n T)
  | 0, _, _ => trivial
  | _ + 1, [], _ => trivial
  | n + 1, a :: T, h => ⟨pair_sub K m D a T _ (fun s hs => mem_tk s n T hs) h.1, allPair_tk m D n T h.2⟩

theorem allRoot_sub (m : R) (H T T' : List R) (hs : ∀ s, s ∈ T' → s ∈ T) (h : AllRoot K m H T) : AllRoot K m H T' :=
  fun t ht => h t (hs t ht)

end

end FiltCount

#print axioms FiltCount.filt
#print axioms FiltCount.tk
#print axioms FiltCount.filt_t
#print axioms FiltCount.filt_f
#print axioms FiltCount.mem_filt
#print axioms FiltCount.mem_filt_of
#print axioms FiltCount.filt_len_le
#print axioms FiltCount.filt_split
#print axioms FiltCount.filt_mono_len
#print axioms FiltCount.filt_eq_of_len
#print axioms FiltCount.tk_len
#print axioms FiltCount.mem_tk
#print axioms FiltCount.eq_of_bounds
#print axioms FiltCount.pair_sub
#print axioms FiltCount.allPair_filt
#print axioms FiltCount.allPair_tk
#print axioms FiltCount.allRoot_sub

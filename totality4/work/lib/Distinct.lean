/-
  lib/Distinct.lean — T46 shared library, cycle 41: lists of distinct elements and the pigeonhole principle.

  LANGLANDS_LOG: "needs a distinct list of the units of 𝔽_{p²}", "pigeonhole route". Using the root count (Poly.roots_lt) over an arbitrary finite field
  requires "a list of distinct units". Core List.filter/erase lemmas use propext, so a separate Bool filter filt is provided.
    filt p l                      Bool filter
    onehot_dist                   every element exactly once (OneHotK natS) ⇒ Dist (distinct)
    dist_filt                     Dist l ⇒ Dist (filt p l)
    len_filt_ne                   z occurs once in l ⇒ |filt (≠ z) l| + 1 = |l|
    mem_filt                      x ∈ filt p l ↔ x ∈ l ∧ p x
    dist_map                      Dist l, f injective on l ⇒ Dist (map f l)
    sub_len                       Dist l, l ⊆ m ⇒ |l| ≤ |m|          (pigeonhole)
    pigeon                        l distinct, f injective, f(l) ⊆ m ⇒ |l| ≤ |m|
  Dist is LibPoly.Dist (the same as in the root-count theorem).

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LegSum
import lib.Poly

namespace LibDist
open LibSum LibSemi LibLegSum LibPoly

variable {A : Type} [DecidableEq A]

def filt (p : A → Bool) : List A → List A
  | [] => []
  | a :: l => cond (p a) (a :: filt p l) (filt p l)

omit [DecidableEq A] in
theorem mem_filt {p : A → Bool} {x : A} : ∀ {l : List A}, x ∈ filt p l → x ∈ l ∧ p x = true
  | [], h => nomatch h
  | a :: l, h => by
    cases hp : p a with
    | false =>
      have h' : x ∈ filt p l := by unfold filt at h; rw [hp] at h; exact h
      have ⟨h1, h2⟩ := mem_filt h'
      exact ⟨.tail a h1, h2⟩
    | true =>
      have h' : x ∈ a :: filt p l := by unfold filt at h; rw [hp] at h; exact h
      cases h' with
      | head => exact ⟨.head l, hp⟩
      | tail _ h'' => have ⟨h1, h2⟩ := mem_filt h''; exact ⟨.tail a h1, h2⟩

omit [DecidableEq A] in
theorem filt_mem {p : A → Bool} {x : A} : ∀ {l : List A}, x ∈ l → p x = true → x ∈ filt p l
  | [], h, _ => nomatch h
  | a :: l, h, hx => by
    unfold filt
    cases h with
    | head => rw [hx]; exact .head _
    | tail _ h' =>
      cases p a
      · exact filt_mem h' hx
      · exact .tail a (filt_mem h' hx)

omit [DecidableEq A] in
theorem dist_filt (p : A → Bool) : ∀ {l : List A}, Dist l → Dist (filt p l)
  | [], _ => trivial
  | a :: l, ⟨h1, h2⟩ => by
    unfold filt
    cases p a
    · exact dist_filt p h2
    · exact ⟨fun b hb => h1 b (mem_filt hb).1, dist_filt p h2⟩

/-- Number of occurrences of z. -/
def cnt (z : A) (l : List A) : Nat := sum natS (fun x => indK natS (decide (x = z))) l

theorem cnt_pos {z : A} : ∀ {l : List A}, z ∈ l → 0 < cnt z l
  | [], h => nomatch h
  | a :: l, h => by
    show 0 < indK natS (decide (a = z)) + cnt z l
    cases h with
    | head =>
      rw [decide_eq_true rfl]
      show 0 < 1 + cnt z l
      exact Nat.lt_of_lt_of_le Nat.zero_lt_one (LibGcd.le_add' 1 _)
    | tail _ h' => exact Nat.lt_of_lt_of_le (cnt_pos h') (LibMod.le_add_l _ _)

/-- Each element occurs at most once ⇒ distinct. -/
theorem atmost_dist : ∀ (l : List A), (∀ z, cnt z l ≤ 1) → Dist l
  | [], _ => trivial
  | a :: l, h => by
    have ha : indK natS (decide (a = a)) + cnt a l ≤ 1 := h a
    rw [decide_eq_true rfl] at ha
    have ha' : 1 + cnt a l ≤ 1 := ha
    have notin : ∀ b, b ∈ l → b ≠ a := by
      intro b hb e
      rw [e] at hb
      have := cnt_pos hb
      have h2 : 1 + 1 ≤ 1 + cnt a l := LibSum.nat_add_le_add 1 1 1 _ Nat.le.refl this
      exact absurd (Nat.le_trans h2 ha') (by decide)
    refine ⟨notin, atmost_dist l (fun z => Nat.le_trans ?_ (h z))⟩
    show cnt z l ≤ indK natS (decide (a = z)) + cnt z l
    exact LibMod.le_add_l _ _

/-- Every element exactly once ⇒ distinct. -/
theorem onehot_dist (l : List A) (h : ∀ z, OneHotK natS l z) : Dist l :=
  atmost_dist l (fun z => by unfold cnt; rw [show sum natS _ l = 1 from h z]; exact Nat.le.refl)

theorem filt_keep (z : A) : ∀ (l : List A), cnt z l = 0 → filt (fun x => !decide (x = z)) l = l := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons b l ih =>
      intro hb
      have hb' : indK natS (decide (b = z)) + cnt z l = 0 := hb
      cases hbz : decide (b = z) with
      | true =>
        rw [hbz] at hb'
        have e1 : 1 + cnt z l = 0 := hb'
        rw [show 1 + cnt z l = cnt z l + 1 by lib_nat] at e1
        exact Nat.noConfusion e1
      | false =>
        rw [hbz] at hb'
        have e0 : 0 + cnt z l = 0 := hb'
        rw [FTAChain.nzero_add] at e0
        unfold filt; rw [hbz]
        show b :: filt _ l = b :: l
        rw [ih e0]

/-- z occurs once in l ⇒ |filt (≠ z) l| + 1 = |l|. -/
theorem len_filt_ne (z : A) : ∀ (l : List A), cnt z l = 1 →
    (filt (fun x => !decide (x = z)) l).length + 1 = l.length
  | [], h => absurd (show 0 = 1 from h) (by decide)
  | a :: l, h => by
    have h' : indK natS (decide (a = z)) + cnt z l = 1 := h
    unfold filt
    cases haz : decide (a = z) with
    | true =>
      rw [haz] at h'
      have h'' : 1 + cnt z l = 1 := h'
      have h0 : cnt z l = 0 := Nat.succ.inj (show cnt z l + 1 = 0 + 1 by
        rw [show cnt z l + 1 = 1 + cnt z l by lib_nat]; exact h'')
      show (filt (fun x => !decide (x = z)) l).length + 1 = l.length + 1
      rw [filt_keep z l h0]
    | false =>
      rw [haz] at h'
      have h1 : cnt z l = 1 := by
        rw [show indK natS false + cnt z l = cnt z l from FTAChain.nzero_add _] at h'; exact h'
      show (filt (fun x => !decide (x = z)) l).length + 1 + 1 = l.length + 1
      rw [len_filt_ne z l h1]

omit [DecidableEq A] in
theorem len_filt_le (p : A → Bool) : ∀ l : List A, (filt p l).length ≤ l.length
  | [] => Nat.le.refl
  | a :: l => by
    unfold filt
    cases p a
    · exact Nat.le.step (len_filt_le p l)
    · exact Nat.succ_le_succ (len_filt_le p l)

/-- a ∈ m ⇒ filtering out a makes the list shorter. -/
theorem len_filt_lt (a : A) : ∀ {m : List A}, a ∈ m → (filt (fun x => !decide (x = a)) m).length + 1 ≤ m.length
  | [], h => nomatch h
  | b :: m, h => by
    unfold filt
    cases hba : decide (b = a) with
    | true =>
      show (filt (fun x => !decide (x = a)) m).length + 1 ≤ m.length + 1
      exact Nat.succ_le_succ (len_filt_le _ m)
    | false =>
      show (filt (fun x => !decide (x = a)) m).length + 1 + 1 ≤ m.length + 1
      cases h with
      | head => rw [decide_eq_true rfl] at hba; exact Bool.noConfusion hba
      | tail _ h' => exact Nat.succ_le_succ (len_filt_lt a h')

/-- **Pigeonhole.** If a distinct l lies in m then |l| ≤ |m|. -/
theorem sub_len : ∀ (l m : List A), Dist l → (∀ x, x ∈ l → x ∈ m) → l.length ≤ m.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l, m, ⟨hd1, hd2⟩, hs => by
    have ham : a ∈ m := hs a (.head l)
    have sub' : ∀ x, x ∈ l → x ∈ filt (fun x => !decide (x = a)) m := by
      intro x hx
      apply filt_mem (hs x (.tail a hx))
      rw [decide_eq_false (hd1 x hx)]; rfl
    have ih := sub_len l (filt (fun x => !decide (x = a)) m) hd2 sub'
    exact Nat.le_trans (Nat.succ_le_succ ih) (len_filt_lt a ham)

omit [DecidableEq A] in
theorem mem_map' {B : Type} {f : A → B} {b : B} : ∀ {l : List A}, b ∈ l.map f → ∃ x, x ∈ l ∧ b = f x
  | [], h => nomatch h
  | a :: l, h => by
    cases h with
    | head => exact ⟨a, .head l, rfl⟩
    | tail _ h' => obtain ⟨x, hx, e⟩ := mem_map' h'; exact ⟨x, .tail a hx, e⟩

theorem dist_map {B : Type} (f : A → B) : ∀ (l : List A), Dist l →
    (∀ x y, x ∈ l → y ∈ l → f x = f y → x = y) → Dist (l.map f)
  | [], _, _ => trivial
  | a :: l, ⟨h1, h2⟩, hinj => ⟨fun b hb e => by
      obtain ⟨x, hx, rfl⟩ := mem_map' hb
      exact h1 x hx (hinj x a (.tail a hx) (.head l) e),
    dist_map f l h2 (fun x y hx hy => hinj x y (.tail a hx) (.tail a hy))⟩

omit [DecidableEq A] in
theorem len_map'' {B : Type} (f : A → B) : ∀ l : List A, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => congrArg (· + 1) (len_map'' f l)

/-- **Pigeonhole (with a map).** l distinct, f injective on l, f(l) ⊆ m ⇒ |l| ≤ |m|. -/
theorem pigeon {B : Type} [DecidableEq B] (f : A → B) (l : List A) (m : List B) (hd : Dist l)
    (hinj : ∀ x y, x ∈ l → y ∈ l → f x = f y → x = y) (hm : ∀ x, x ∈ l → f x ∈ m) : l.length ≤ m.length := by
  rw [← len_map'' f l]
  apply sub_len (l.map f) m (dist_map f l hd hinj)
  intro b hb
  obtain ⟨x, hx, rfl⟩ := mem_map' hb
  exact hm x hx

end LibDist

#print axioms LibDist.onehot_dist
#print axioms LibDist.filt_keep
#print axioms LibDist.len_filt_ne
#print axioms LibDist.sub_len
#print axioms LibDist.dist_map
#print axioms LibDist.pigeon

#print axioms LibDist.mem_filt
#print axioms LibDist.filt_mem
#print axioms LibDist.dist_filt
#print axioms LibDist.cnt_pos
#print axioms LibDist.atmost_dist
#print axioms LibDist.len_filt_le
#print axioms LibDist.len_filt_lt
#print axioms LibDist.mem_map'
#print axioms LibDist.len_map''

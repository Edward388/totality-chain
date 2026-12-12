/-
  hodge/AlgLat.lean — T41 goal G758a-5: the lattice closure of the algebraicity predicate and certificates for it.
  AlgL m G is Alg m G (pairs, generator table, concatenation, permutation) closed in addition under cancellation:
  AlgL a and AlgL (a ++ b) give AlgL b — so AlgL contains every character whose count vector lies in the Z-span of
  the generators (the cycle classes form a group). A certificate for l is a pair (N, P) of characters, both accepted
  by AlgCheck.chk, with N ++ l a permutation of P (checked as AlgCheck.sub (N ++ l) P = some []).
    AlgL, of_alg   the predicate; Alg ⊆ AlgL
    app_nil        l ++ [] = l (by hand)
    cert_sound     chk N, chk P, sub (N ++ l) P = some []  ⇒  AlgL l
    all_mem        L.all p = true, x ∈ L  ⇒  p x = true (by hand)
  Lean 4 core plus hodge/AlgCheck.
-/
import hodge.AlgCheck

namespace AlgLat
open AlgPred AlgPerm AlgCheck

/-- the lattice closure of Alg -/
inductive AlgL (m : Nat) (G : List (List Nat)) : List Nat → Prop
  | of (a : List Nat) : Alg m G a → AlgL m G a
  | app {a b : List Nat} : AlgL m G a → AlgL m G b → AlgL m G (a ++ b)
  | perm {a b : List Nat} : List.Perm a b → AlgL m G a → AlgL m G b
  | cancel {a b : List Nat} : AlgL m G a → AlgL m G (a ++ b) → AlgL m G b

theorem of_alg (m : Nat) (G : List (List Nat)) (a : List Nat) (h : Alg m G a) : AlgL m G a := AlgL.of a h

theorem app_nil : ∀ l : List Nat, l ++ [] = l
  | [] => rfl
  | x :: t => congrArg (x :: ·) (app_nil t)

/-- **Certificates are sound.** -/
theorem cert_sound (m : Nat) (G : List (List Nat)) (f : Nat) (l N P : List Nat)
    (hN : chk m G f N = true) (hP : chk m G f P = true) (hs : sub (N ++ l) P = some []) : AlgL m G l := by
  have p := sub_perm (N ++ l) P [] hs
  rw [app_nil] at p
  have aP : AlgL m G P := AlgL.of P (chk_sound m G f P hP)
  have aNl : AlgL m G (N ++ l) := AlgL.perm p aP
  exact AlgL.cancel (AlgL.of N (chk_sound m G f N hN)) aNl

theorem all_mem {α : Type} (p : α → Bool) : ∀ (L : List α) (x : α), L.all p = true → x ∈ L → p x = true
  | [], _, _, hx => nomatch hx
  | y :: t, x, h, hx => by
    have hy : p y = true := and_l h
    have ht : t.all p = true := and_r h
    cases hx with
    | head => exact hy
    | tail _ h' => exact all_mem p t x ht h'

/-- a certificate row (l, N, P) checks -/
def rowOk (m : Nat) (G : List (List Nat)) (f : Nat) (e : List Nat × List Nat × List Nat) : Bool :=
  chk m G f e.2.1 && chk m G f e.2.2 &&
    (match sub (e.2.1 ++ e.1) e.2.2 with
     | none => false
     | some [] => true
     | some (_ :: _) => false)

theorem row_sound (m : Nat) (G : List (List Nat)) (f : Nat) (e : List Nat × List Nat × List Nat)
    (h : rowOk m G f e = true) : AlgL m G e.1 := by
  have h12 := and_l h
  have h3 := and_r h
  cases hs : sub (e.2.1 ++ e.1) e.2.2 with
  | none =>
    have h3' : (match sub (e.2.1 ++ e.1) e.2.2 with | none => false | some [] => true | some (_ :: _) => false) = true := h3
    rw [hs] at h3'
    exact Bool.noConfusion h3'
  | some r =>
    cases r with
    | nil => exact cert_sound m G f e.1 e.2.1 e.2.2 (and_l h12) (and_r h12) hs
    | cons y t =>
      have h3' : (match sub (e.2.1 ++ e.1) e.2.2 with | none => false | some [] => true | some (_ :: _) => false) = true := h3
      rw [hs] at h3'
      exact Bool.noConfusion h3'

/-- **A checked table of certificates**: every first entry is in AlgL. -/
theorem table_sound (m : Nat) (G : List (List Nat)) (f : Nat) (T : List (List Nat × List Nat × List Nat))
    (h : T.all (rowOk m G f) = true) (e : List Nat × List Nat × List Nat) (he : e ∈ T) : AlgL m G e.1 :=
  row_sound m G f e (all_mem (rowOk m G f) T e h he)

theorem mem_map {α β : Type} (f : α → β) : ∀ (L : List α) (y : β), y ∈ L.map f → ∃ x, x ∈ L ∧ f x = y
  | [], _, h => nomatch h
  | x :: t, y, h => by
    cases h with
    | head => exact ⟨x, List.Mem.head t, rfl⟩
    | tail _ h' =>
      have ⟨z, hz, e⟩ := mem_map f t y h'
      exact ⟨z, List.Mem.tail x hz, e⟩

/-- **Coverage**: every first entry of a checked table is in AlgL. -/
theorem table_cover (m : Nat) (G : List (List Nat)) (f : Nat) (T : List (List Nat × List Nat × List Nat))
    (h : T.all (rowOk m G f) = true) (l : List Nat) (hl : l ∈ T.map (fun e => e.1)) : AlgL m G l := by
  have ⟨e, he, ee⟩ := mem_map (fun e : List Nat × List Nat × List Nat => e.1) T l hl
  rw [← ee]
  exact table_sound m G f T h e he

/-- concatenation of a list of lists -/
def cat : List (List (List Nat)) → List (List Nat)
  | [] => []
  | l :: t => l ++ cat t

/-- nondecreasing lists of length k with entries in [lo, m) -/
def nd (m : Nat) : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | k + 1, lo => cat (((List.range m).filter (fun x => Nat.ble lo x)).map (fun x => (nd m k x).map (fun l => x :: l)))

/-- the balanced sorted characters of length 1..6, entries in (0, m) -/
def balAll (m : Nat) : List (List Nat) :=
  (cat ((List.range 6).map (fun k => nd m (k + 1) 1))).filter (Indecomp.bal m)

end AlgLat

#print axioms AlgLat.of_alg
#print axioms AlgLat.app_nil
#print axioms AlgLat.cert_sound
#print axioms AlgLat.all_mem
#print axioms AlgLat.row_sound
#print axioms AlgLat.table_sound
#print axioms AlgLat.mem_map
#print axioms AlgLat.table_cover

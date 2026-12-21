/-
  lib/acc/AccNWPolys.lean — T46 shared library, P vs NP cell 4 (A3-EW), PRG counting side: the coefficient lists of
  the explicit generator (AccNWGen.polys q kk) have length kk, entries below q and are pairwise distinct, so the
  coefficient lists at two different output positions are different (needed for the design bound AccNWDesignQ).
    Nd, mem_app', nd_app, mem_mpN, nd_mpN_cons, mem_bindN, nd_bindN     distinct lists by own recursion
    mem_polys, nd_polys                                                 the lists of polys
    mem_ntL, ntL_ne                                                     different positions give different lists
    pp_facts                                                            the facts used by the reconstruction
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccNWDesignQ

namespace LibAccNWPolys
open LibAccNWGen LibAccNWPiece LibAccNWDesignQ

/-- pairwise distinct (own recursion). -/
def Nd {A : Type} : List A → Prop
  | [] => True
  | a :: l => (∀ b, b ∈ l → b ≠ a) ∧ Nd l

theorem mem_app' {A : Type} (x : A) : ∀ (P Q : List A), x ∈ P ++ Q → x ∈ P ∨ x ∈ Q
  | [], _, h => Or.inr h
  | a :: P, Q, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h2 =>
      cases mem_app' x P Q h2 with
      | inl h3 => exact Or.inl (List.Mem.tail _ h3)
      | inr h3 => exact Or.inr h3

theorem mem_app_l {A : Type} (x : A) : ∀ (P Q : List A), x ∈ P → x ∈ P ++ Q
  | [], _, h => nomatch h
  | _ :: P, Q, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h2 => exact List.Mem.tail _ (mem_app_l x P Q h2)

theorem mem_app_r {A : Type} (x : A) : ∀ (P Q : List A), x ∈ Q → x ∈ P ++ Q
  | [], _, h => h
  | _ :: P, Q, h => List.Mem.tail _ (mem_app_r x P Q h)

theorem nd_app {A : Type} : ∀ (P Q : List A), Nd P → Nd Q → (∀ x, x ∈ P → x ∈ Q → False) → Nd (P ++ Q)
  | [], _, _, hQ, _ => hQ
  | a :: P, Q, hP, hQ, hx => by
    refine ⟨fun b hb he => ?_, nd_app P Q hP.2 hQ (fun x h1 h2 => hx x (List.Mem.tail _ h1) h2)⟩
    cases mem_app' b P Q hb with
    | inl h => exact hP.1 b h he
    | inr h => exact hx a (List.Mem.head _) (he ▸ h)

theorem mem_mpN {A B : Type} (g : A → B) (x : B) : ∀ l : List A, x ∈ mpN g l → ∃ a, a ∈ l ∧ g a = x
  | [], h => nomatch h
  | a :: l, h => by
    cases h with
    | head => exact ⟨a, List.Mem.head _, rfl⟩
    | tail _ h2 =>
      match mem_mpN g x l h2 with
      | ⟨a', ha, he⟩ => exact ⟨a', List.Mem.tail _ ha, he⟩

theorem mem_mpN_of {A B : Type} (g : A → B) (a : A) : ∀ l : List A, a ∈ l → g a ∈ mpN g l
  | [], h => nomatch h
  | _ :: l, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h2 => exact List.Mem.tail _ (mem_mpN_of g a l h2)

theorem nd_mpN_cons (c : Nat) : ∀ P : List (List Nat), Nd P → Nd (mpN (fun p => c :: p) P)
  | [], _ => trivial
  | a :: P, hP => by
    refine ⟨fun b hb he => ?_, nd_mpN_cons c P hP.2⟩
    match mem_mpN (fun p => c :: p) b P hb with
    | ⟨a', ha, hg⟩ =>
      have e : a' = a := congrArg List.tail (hg.trans he)
      exact hP.1 a' ha e

theorem mem_bindN {A B : Type} (g : A → List B) (x : B) : ∀ l : List A, x ∈ bindN g l → ∃ a, a ∈ l ∧ x ∈ g a
  | [], h => nomatch h
  | a :: l, h => by
    cases mem_app' x (g a) (bindN g l) h with
    | inl h1 => exact ⟨a, List.Mem.head _, h1⟩
    | inr h1 =>
      match mem_bindN g x l h1 with
      | ⟨a', ha, hx⟩ => exact ⟨a', List.Mem.tail _ ha, hx⟩

def hdN : List Nat → Nat
  | [] => 0
  | c :: _ => c

theorem hd_mem (c : Nat) (P : List (List Nat)) (x : List Nat) (h : x ∈ mpN (fun p => c :: p) P) : hdN x = c :=
  match mem_mpN _ x P h with
  | ⟨_, _, hg⟩ => hg ▸ rfl

theorem nd_bindN (P : List (List Nat)) (hP : Nd P) : ∀ l : List Nat, Nd l →
    Nd (bindN (fun c => mpN (fun p => c :: p) P) l)
  | [], _ => trivial
  | c :: l, hl => by
    show Nd (mpN (fun p => c :: p) P ++ bindN (fun c => mpN (fun p => c :: p) P) l)
    refine nd_app _ _ (nd_mpN_cons c P hP) (nd_bindN P hP l hl.2) (fun x h1 h2 => ?_)
    match mem_bindN _ x l h2 with
    | ⟨c', hc', hx⟩ => exact hl.1 c' hc' ((hd_mem c' P x hx).symm.trans (hd_mem c P x h1))

theorem mem_polys (q : Nat) : ∀ (k : Nat) (p : List Nat), p ∈ polys q k → p.length = k ∧ ∀ c, c ∈ p → c < q
  | 0, p, h => by
    cases h with
    | head => exact ⟨rfl, fun c hc => nomatch hc⟩
    | tail _ h2 => exact nomatch h2
  | k + 1, p, h => by
    match mem_bindN _ p (rng q) h with
    | ⟨c, hc, hp⟩ =>
      match mem_mpN _ p (polys q k) hp with
      | ⟨p', hp', he⟩ =>
        have ih := mem_polys q k p' hp'
        rw [← he]
        refine ⟨congrArg (· + 1) ih.1, fun c' hc'' => ?_⟩
        cases hc'' with
        | head => exact LibAccNWView.rng_lt q c hc
        | tail _ h3 => exact ih.2 c' h3

theorem nd_polys (q : Nat) : ∀ k, Nd (polys q k)
  | 0 => ⟨(fun b hb => nomatch hb), trivial⟩
  | k + 1 => nd_bindN (polys q k) (nd_polys q k) (rng q) (nd_rng q)
where
  nd_rng (q : Nat) : Nd (rng q) := by
    have h := LibAccNWDesignQ.dist_rng q
    exact nd_of_dist (rng q) h
  nd_of_dist : ∀ l : List Nat, LibPoly.Dist l → Nd l
    | [], _ => trivial
    | _ :: l, h => ⟨h.1, nd_of_dist l h.2⟩

theorem mem_ntL : ∀ (l : List (List Nat)) (j : Nat), j < l.length → ntL l j ∈ l
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => List.Mem.head _
  | _ :: l, j + 1, h => List.Mem.tail _ (mem_ntL l j (Nat.lt_of_succ_lt_succ h))

theorem ntL_ne : ∀ (l : List (List Nat)) (j i : Nat), Nd l → j < i → i < l.length → ntL l j ≠ ntL l i
  | [], _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _ :: l, 0, i + 1, hl, _, hi => fun e => hl.1 _ (mem_ntL l i (Nat.lt_of_succ_lt_succ hi)) e.symm
  | _ :: l, j + 1, i + 1, hl, hj, hi => ntL_ne l j i hl.2 (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hi)

/-- **The facts about the generator's coefficient lists used by the reconstruction.** -/
theorem pp_facts (n kk j : Nat) (hj : j < (n + 1) ^ kk) :
    (pp n kk j).length = kk ∧ ∀ c, c ∈ pp n kk j → c < n + 1 :=
  mem_polys (n + 1) kk _ (mem_ntL _ j ((len_polys (n + 1) kk).symm ▸ hj))

theorem pp_ne (n kk j i : Nat) (hj : j < i) (hi : i < (n + 1) ^ kk) : pp n kk j ≠ pp n kk i :=
  ntL_ne _ j i (nd_polys (n + 1) kk) hj ((len_polys (n + 1) kk).symm ▸ hi)

end LibAccNWPolys

#print axioms LibAccNWPolys.mem_app'
#print axioms LibAccNWPolys.mem_app_l
#print axioms LibAccNWPolys.mem_app_r
#print axioms LibAccNWPolys.nd_app
#print axioms LibAccNWPolys.mem_mpN
#print axioms LibAccNWPolys.mem_mpN_of
#print axioms LibAccNWPolys.nd_mpN_cons
#print axioms LibAccNWPolys.mem_bindN
#print axioms LibAccNWPolys.hd_mem
#print axioms LibAccNWPolys.nd_bindN
#print axioms LibAccNWPolys.mem_polys
#print axioms LibAccNWPolys.nd_polys
#print axioms LibAccNWPolys.mem_ntL
#print axioms LibAccNWPolys.ntL_ne
#print axioms LibAccNWPolys.pp_facts
#print axioms LibAccNWPolys.pp_ne

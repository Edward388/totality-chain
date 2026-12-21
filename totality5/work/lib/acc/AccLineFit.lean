/-
  lib/acc/AccLineFit.lean — T46 shared library, P vs NP cell 4 (A3-EW), PCP soundness algebra (P2): the local
  check that given (point, value) pairs fit a polynomial with n coefficients. polysL els n lists every coefficient
  list of length n over the element list els; fitB checks by finite search whether one of them takes every given
  value at its point. The check reads only the given values. Sound: fitB accepts only if such a polynomial exists
  (fitB_sound). Complete: if some polynomial with n coefficients takes the values, fitB accepts (fitB_complete, when
  els lists every element). Unique: two such polynomials with d+1 coefficients that both fit the pairs at d+1 or more
  distinct points are equal as coefficient lists up to zeros (fit_unique, from nw_design).
    consA, bindA, polysL, mem_consA, mem_app_l, mem_app_r, mem_bindA, len_polysL_mem, mem_polysL, matchB,
    matchB_sound, matchB_complete, anyPL, anyPL_sound, anyPL_of, fitB, fitB_sound, fitB_complete, agr_all, fit_unique
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSumCheck1

namespace LibAccLineFit
open DetChain LibRing LibPoly LibAccNWDesign

variable {R : Type} [DecidableEq R] (K : CRing R)

/-- Prefix every list in ps with a. -/
def consA (a : R) : List (List R) → List (List R)
  | [] => []
  | p :: ps => (a :: p) :: consA a ps

def bindA (ps : List (List R)) : List R → List (List R)
  | [] => []
  | a :: els => consA a ps ++ bindA ps els

/-- All coefficient lists of length n over els. -/
def polysL (els : List R) : Nat → List (List R)
  | 0 => [[]]
  | n + 1 => bindA (polysL els n) els

omit [DecidableEq R] in
theorem mem_consA (a : R) : ∀ (ps : List (List R)) (p : List R), p ∈ ps → (a :: p) ∈ consA a ps
  | [], _, h => nomatch h
  | q :: ps, p, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h2 => exact List.Mem.tail _ (mem_consA a ps p h2)

omit [DecidableEq R] in
theorem mem_app_l : ∀ (l1 l2 : List (List R)) (p : List R), p ∈ l1 → p ∈ l1 ++ l2
  | [], _, _, h => nomatch h
  | q :: l1, l2, p, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h2 => exact List.Mem.tail _ (mem_app_l l1 l2 p h2)

omit [DecidableEq R] in
theorem mem_app_r : ∀ (l1 l2 : List (List R)) (p : List R), p ∈ l2 → p ∈ l1 ++ l2
  | [], _, _, h => h
  | _ :: l1, l2, p, h => List.Mem.tail _ (mem_app_r l1 l2 p h)

omit [DecidableEq R] in
theorem mem_bindA (ps : List (List R)) (p : List R) (hp : p ∈ ps) :
    ∀ (els : List R) (a : R), a ∈ els → (a :: p) ∈ bindA ps els
  | [], _, h => nomatch h
  | b :: els, a, h => by
    cases h with
    | head => exact mem_app_l _ _ _ (mem_consA _ ps p hp)
    | tail _ h2 => exact mem_app_r _ _ _ (mem_bindA ps p hp els a h2)

omit [DecidableEq R] in
/-- **Every coefficient list with entries in els is listed.** -/
theorem mem_polysL (els : List R) (hc : ∀ a, a ∈ els) : ∀ p : List R, p ∈ polysL els p.length
  | [] => List.Mem.head _
  | a :: p => mem_bindA (polysL els p.length) p (mem_polysL els hc p) els a (hc a)

/-- Every (point, value) pair agrees with p. -/
def matchB (p : List R) : List (R × R) → Bool
  | [] => true
  | c :: cs => (match decEq (ev K p c.1) c.2 with
    | isTrue _ => true
    | isFalse _ => false) && matchB p cs

theorem matchB_sound (p : List R) : ∀ cs : List (R × R), matchB K p cs = true → ∀ c, c ∈ cs → ev K p c.1 = c.2
  | [], _, _, h => nomatch h
  | c :: cs, h, d, hd => by
    revert h
    show ((match decEq (ev K p c.1) c.2 with | isTrue _ => true | isFalse _ => false) && matchB K p cs) = true → _
    cases decEq (ev K p c.1) c.2 with
    | isFalse _ => intro h; exact nomatch h
    | isTrue he =>
      intro h
      cases hd with
      | head => exact he
      | tail _ h2 => exact matchB_sound p cs h d h2

theorem matchB_complete (p : List R) : ∀ cs : List (R × R), (∀ c, c ∈ cs → ev K p c.1 = c.2) → matchB K p cs = true
  | [], _ => rfl
  | c :: cs, h => by
    show ((match decEq (ev K p c.1) c.2 with | isTrue _ => true | isFalse _ => false) && matchB K p cs) = true
    cases decEq (ev K p c.1) c.2 with
    | isFalse hn => exact absurd (h c (List.Mem.head _)) hn
    | isTrue _ => exact matchB_complete p cs (fun d hd => h d (List.Mem.tail _ hd))

def anyPL (c : List R → Bool) : List (List R) → Bool
  | [] => false
  | p :: ps => c p || anyPL c ps

omit [DecidableEq R] in
theorem anyPL_sound (c : List R → Bool) : ∀ ps : List (List R), anyPL c ps = true → ∃ p, p ∈ ps ∧ c p = true
  | [], h => nomatch h
  | p :: ps, h => by
    revert h
    show (c p || anyPL c ps) = true → _
    cases hc : c p with
    | true => intro _; exact ⟨p, List.Mem.head _, hc⟩
    | false =>
      intro h
      match anyPL_sound c ps h with
      | ⟨q, hq, hq'⟩ => exact ⟨q, List.Mem.tail _ hq, hq'⟩

omit [DecidableEq R] in
theorem anyPL_of (c : List R → Bool) (p : List R) (hp : c p = true) : ∀ ps : List (List R), p ∈ ps → anyPL c ps = true
  | [], h => nomatch h
  | q :: ps, h => by
    show (c q || anyPL c ps) = true
    cases h with
    | head => rw [hp]; rfl
    | tail _ h2 => rw [anyPL_of c p hp ps h2]; cases c q <;> rfl

omit [DecidableEq R] in
theorem len_polysL_mem (els : List R) : ∀ (n : Nat) (p : List R), p ∈ polysL els n → p.length = n := by
  intro n
  induction n with
  | zero => intro p h; cases h with
    | head => rfl
    | tail _ h2 => exact nomatch h2
  | succ n ih =>
    intro p h
    have key : ∀ (es : List R) (q : List R), q ∈ bindA (polysL els n) es → q.length = n + 1 := by
      intro es
      induction es with
      | nil => intro q hq; exact nomatch hq
      | cons a es ihe =>
        intro q hq
        have hsplit : ∀ (l1 l2 : List (List R)) (q : List R), q ∈ l1 ++ l2 → q ∈ l1 ∨ q ∈ l2 := by
          intro l1; induction l1 with
          | nil => intro l2 q h; exact Or.inr h
          | cons r l1 ih1 => intro l2 q h; cases h with
            | head => exact Or.inl (List.Mem.head _)
            | tail _ h2 => match ih1 l2 q h2 with
              | Or.inl h3 => exact Or.inl (List.Mem.tail _ h3)
              | Or.inr h3 => exact Or.inr h3
        match hsplit _ _ q hq with
        | Or.inr h2 => exact ihe q h2
        | Or.inl h2 =>
          have hc : ∀ (ps : List (List R)) (q : List R), q ∈ consA a ps → ∃ r, r ∈ ps ∧ q = a :: r := by
            intro ps; induction ps with
            | nil => intro q h; exact nomatch h
            | cons r ps ihp => intro q h; cases h with
              | head => exact ⟨r, List.Mem.head _, rfl⟩
              | tail _ h3 => match ihp q h3 with
                | ⟨r', hr', e⟩ => exact ⟨r', List.Mem.tail _ hr', e⟩
          match hc _ q h2 with
          | ⟨r, hr, e⟩ => rw [e]; exact congrArg (· + 1) (ih r hr)
    exact key els p h

/-- The local check: some polynomial with n coefficients from els fits all pairs. -/
def fitB (els : List R) (n : Nat) (cs : List (R × R)) : Bool := anyPL (fun p => matchB K p cs) (polysL els n)

/-- **Sound.** -/
theorem fitB_sound (els : List R) (n : Nat) (cs : List (R × R)) (h : fitB K els n cs = true) :
    ∃ p : List R, p.length = n ∧ ∀ c, c ∈ cs → ev K p c.1 = c.2 :=
  match anyPL_sound _ _ h with
  | ⟨p, hp, hm⟩ => ⟨p, len_polysL_mem els n p hp, matchB_sound K p cs hm⟩

/-- **Complete.** -/
theorem fitB_complete (els : List R) (hc : ∀ a, a ∈ els) (p : List R) (cs : List (R × R))
    (h : ∀ c, c ∈ cs → ev K p c.1 = c.2) : fitB K els p.length cs = true :=
  anyPL_of _ p (matchB_complete K p cs h) _ (mem_polysL els hc p)

theorem agr_all (p q : List R) : ∀ xs : List R, (∀ x, x ∈ xs → ev K p x = ev K q x) → agr K p q xs = xs
  | [], _ => rfl
  | x :: xs, h => by
    show (match decEq (ev K p x) (ev K q x) with
      | isTrue _ => x :: agr K p q xs
      | isFalse _ => agr K p q xs) = x :: xs
    cases decEq (ev K p x) (ev K q x) with
    | isTrue _ => rw [agr_all p q xs (fun y hy => h y (List.Mem.tail _ hy))]
    | isFalse hn => exact absurd (h x (List.Mem.head _)) hn

omit [DecidableEq R] in
/-- **Unique: two fitting polynomials with k coefficients agree on k or more distinct points, so they are equal.** -/
theorem fit_unique (hK : NoZD K) (k : Nat) (p q xs : List R) (hd : Dist xs) (hk : k ≤ xs.length)
    (hp : p.length = k) (hq : q.length = k) (h : ∀ x, x ∈ xs → ev K p x = ev K q x) : AllZ K (diffP K p q) := by
  refine allZ_of_roots K hK xs (diffP K p q) hd (by rw [len_diff K k p q hp hq]; exact hk) (fun x hx => ?_)
  rw [ev_diff, h x hx]
  lib_ring

end LibAccLineFit

#print axioms LibAccLineFit.mem_consA
#print axioms LibAccLineFit.mem_app_l
#print axioms LibAccLineFit.mem_app_r
#print axioms LibAccLineFit.mem_bindA
#print axioms LibAccLineFit.mem_polysL
#print axioms LibAccLineFit.matchB_sound
#print axioms LibAccLineFit.matchB_complete
#print axioms LibAccLineFit.anyPL_sound
#print axioms LibAccLineFit.anyPL_of
#print axioms LibAccLineFit.len_polysL_mem
#print axioms LibAccLineFit.fitB_sound
#print axioms LibAccLineFit.fitB_complete
#print axioms LibAccLineFit.agr_all
#print axioms LibAccLineFit.fit_unique

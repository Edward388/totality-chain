/-
  ym/LinePath — T45, G17d-2b (part 1): straight touching paths. shN x a k = x + k e_a;
    lineA x a b k = [(x+e_a, a, b), …, (x+k e_a, a, b)],  lineB likewise in direction b.
  If the plaquettes lie in Pn and the shared links lie in LL, these are touching paths (PlaqPath.pathP) ending at
  (x + k e_a, a, b). Lean 4 core only, no axioms.
-/
import ym.PlaqPath
import ym.NeighborTouch

namespace LinePath

open YMChain Closure Factor ZdLinks ZdDegree PlaqPath NeighborTouch

theorem touch_symm : ∀ x y : List Nat, touch x y = touch y x
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: x, b :: y => by
    show ((nzb a && nzb b) || touch x y) = ((nzb b && nzb a) || touch y x)
    rw [touch_symm x y]; cases nzb a <;> cases nzb b <;> rfl

def shN (x : List Nat) (a : Nat) : Nat → List Nat
  | 0 => x
  | k + 1 => shf (shN x a k) a

def lineA (x : List Nat) (a b : Nat) : Nat → List Pq
  | 0 => []
  | k + 1 => (shf x a, a, b) :: lineA (shf x a) a b k

theorem shN_succ' (x : List Nat) (a : Nat) : ∀ k, shN (shf x a) a k = shN x a (k + 1)
  | 0 => rfl
  | k + 1 => by show shf (shN (shf x a) a k) a = shf (shN x a (k + 1)) a; rw [shN_succ' x a k]

theorem lineA_path (LL : List Lk) (Pn : List Pq) (a b : Nat) :
    ∀ (k : Nat) (x : List Nat), (∀ i, i < k → memL (shN x a (i + 1), a, b) Pn ∧ memL (shN x a (i + 1), b) LL) →
      pathP LL Pn (x, a, b) (lineA x a b k) ∧ lastP (x, a, b) (lineA x a b k) = (shN x a k, a, b)
  | 0, _, _ => ⟨trivial, rfl⟩
  | k + 1, x, h => by
    have h0 := h 0 (Nat.succ_pos k)
    have ih := lineA_path LL Pn a b k (shf x a) (fun i hi => by
      have := h (i + 1) (Nat.succ_lt_succ hi)
      rw [shN_succ' x a (i + 1)]; exact this)
    refine ⟨⟨h0.1, ?_, ih.1⟩, ?_⟩
    · -- touch (vec (x+e_a, a, b)) (vec (x, a, b)): shared link (x+e_a, b)
      have t := shift_a LL x a b h0.2
      -- symmetric touch
      rw [touch_symm]; exact t
    · show lastP (shf x a, a, b) (lineA (shf x a) a b k) = (shN x a (k + 1), a, b)
      rw [ih.2, shN_succ' x a k]

def lineB (x : List Nat) (a b : Nat) : Nat → List Pq
  | 0 => []
  | k + 1 => (shf x b, a, b) :: lineB (shf x b) a b k

theorem lineB_path (LL : List Lk) (Pn : List Pq) (a b : Nat) :
    ∀ (k : Nat) (x : List Nat), (∀ i, i < k → memL (shN x b (i + 1), a, b) Pn ∧ memL (shN x b (i + 1), a) LL) →
      pathP LL Pn (x, a, b) (lineB x a b k) ∧ lastP (x, a, b) (lineB x a b k) = (shN x b k, a, b)
  | 0, _, _ => ⟨trivial, rfl⟩
  | k + 1, x, h => by
    have h0 := h 0 (Nat.succ_pos k)
    have ih := lineB_path LL Pn a b k (shf x b) (fun i hi => by
      have := h (i + 1) (Nat.succ_lt_succ hi)
      rw [shN_succ' x b (i + 1)]; exact this)
    refine ⟨⟨h0.1, ?_, ih.1⟩, ?_⟩
    · have t := shift_b LL x a b h0.2
      rw [touch_symm]; exact t
    · show lastP (shf x b, a, b) (lineB (shf x b) a b k) = (shN x b (k + 1), a, b)
      rw [ih.2, shN_succ' x b k]

theorem len_lineA (x : List Nat) (a b : Nat) : ∀ k, (lineA x a b k).length = k
  | 0 => rfl
  | k + 1 => by show (lineA (shf x a) a b k).length + 1 = k + 1; rw [len_lineA (shf x a) a b k]

theorem len_lineB (x : List Nat) (a b : Nat) : ∀ k, (lineB x a b k).length = k
  | 0 => rfl
  | k + 1 => by show (lineB (shf x b) a b k).length + 1 = k + 1; rw [len_lineB (shf x b) a b k]

theorem pathP_append (LL : List Lk) (Pn : List Pq) : ∀ (p : Pq) (qs rs : List Pq),
    pathP LL Pn p qs → pathP LL Pn (lastP p qs) rs → pathP LL Pn p (qs ++ rs)
  | _, [], _, _, h => h
  | _, q :: qs, rs, h, h' => ⟨h.1, h.2.1, pathP_append LL Pn q qs rs h.2.2 h'⟩

theorem lastP_append : ∀ (p : Pq) (qs rs : List Pq), lastP p (qs ++ rs) = lastP (lastP p qs) rs
  | _, [], _ => rfl
  | _, q :: qs, rs => lastP_append q qs rs

theorem len_append {α : Type} : ∀ (l m : List α), (l ++ m).length = l.length + m.length
  | [], m => (Nat.zero_add _).symm
  | _ :: l, m => by
    show (l ++ m).length + 1 = (l.length + 1) + m.length
    rw [len_append l m, Nat.succ_add]

/-- one plane change: (x, a, b) → (x, a, c) through the shared link (x, a) -/
theorem plane_path (LL : List Lk) (Pn : List Pq) (x : List Nat) (a b c : Nat) (hP : memL (x, a, c) Pn)
    (hL : memL (x, a) LL) : pathP LL Pn (x, a, b) [(x, a, c)] ∧ lastP (x, a, b) [(x, a, c)] = (x, a, c) :=
  ⟨⟨hP, by rw [touch_symm]; exact plane LL x a b c hL, trivial⟩, rfl⟩

def moveC (x : List Nat) (a b c k : Nat) : List Pq := [(x, a, c)] ++ lineB x a c k ++ [(shN x c k, a, b)]

/-- **Move by k in a third direction c:** (x, a, b) → (x, a, c) → … → (x + k e_c, a, c) → (x + k e_c, a, b),
  a touching path of length k + 2. -/
theorem moveC_path (LL : List Lk) (Pn : List Pq) (x : List Nat) (a b c k : Nat)
    (h0P : memL (x, a, c) Pn) (h0L : memL (x, a) LL)
    (hline : ∀ i, i < k → memL (shN x c (i + 1), a, c) Pn ∧ memL (shN x c (i + 1), a) LL)
    (h1P : memL (shN x c k, a, b) Pn) (h1L : memL (shN x c k, a) LL) :
    pathP LL Pn (x, a, b) (moveC x a b c k) ∧ lastP (x, a, b) (moveC x a b c k) = (shN x c k, a, b) ∧
      (moveC x a b c k).length = k + 2 := by
  have p1 := plane_path LL Pn x a b c h0P h0L
  have p2 := lineB_path LL Pn a c k x hline
  have p3 := plane_path LL Pn (shN x c k) a c b h1P h1L
  have l12 : lastP (x, a, b) ([(x, a, c)] ++ lineB x a c k) = (shN x c k, a, c) := by
    rw [lastP_append, p1.2, p2.2]
  refine ⟨?_, ?_, ?_⟩
  · show pathP LL Pn (x, a, b) (([(x, a, c)] ++ lineB x a c k) ++ [(shN x c k, a, b)])
    apply pathP_append
    · apply pathP_append _ _ _ _ _ p1.1
      rw [p1.2]; exact p2.1
    · rw [l12]; exact p3.1
  · show lastP (x, a, b) (([(x, a, c)] ++ lineB x a c k) ++ [(shN x c k, a, b)]) = _
    rw [lastP_append, l12]; rfl
  · show (([(x, a, c)] ++ lineB x a c k) ++ [(shN x c k, a, b)]).length = k + 2
    rw [len_append, len_append, len_lineB]
    show 1 + k + 1 = k + 2
    rw [Nat.add_comm 1 k]

/-- the reversed path: from the end of p → qs back to p -/
def revP : Pq → List Pq → List Pq
  | _, [] => []
  | p, q :: qs => revP q qs ++ [p]

theorem revP_last : ∀ (p : Pq) (qs : List Pq), lastP (lastP p qs) (revP p qs) = p
  | _, [] => rfl
  | p, q :: qs => by
    show lastP (lastP q qs) (revP q qs ++ [p]) = p
    rw [lastP_append, revP_last q qs]; rfl

theorem revP_len : ∀ (p : Pq) (qs : List Pq), (revP p qs).length = qs.length
  | _, [] => rfl
  | p, q :: qs => by
    show (revP q qs ++ [p]).length = qs.length + 1
    rw [len_append, revP_len q qs]; rfl

/-- **Reversal:** a touching path p → qs with p ∈ Pn reverses to a touching path from its end back to p. -/
theorem revP_path (LL : List Lk) (Pn : List Pq) : ∀ (p : Pq) (qs : List Pq), memL p Pn → pathP LL Pn p qs →
    pathP LL Pn (lastP p qs) (revP p qs)
  | _, [], _, _ => trivial
  | p, q :: qs, hp, h => by
    show pathP LL Pn (lastP q qs) (revP q qs ++ [p])
    apply pathP_append
    · exact revP_path LL Pn q qs h.1 h.2.2
    · rw [revP_last q qs]
      exact ⟨hp, by rw [touch_symm]; exact h.2.1, trivial⟩

end LinePath

#print axioms LinePath.lineA_path
#print axioms LinePath.lineB_path
#print axioms LinePath.pathP_append
#print axioms LinePath.plane_path
#print axioms LinePath.moveC_path
#print axioms LinePath.revP_path

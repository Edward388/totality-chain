/-
  ym/BoxPath — T45, G17d-4: touching paths inside the box. shN keeps the length and adds k to coordinate c; a line
  of plaquettes in direction c starting in the box and ending inside it lies in boxP, its shared links in boxL, so
  lineB_path applies with all membership hypotheses discharged. Lean 4 core only, no axioms.
-/
import ym.LinePath
import ym.Cube

namespace BoxPath

open YMChain Closure Factor Degree ZdLinks ZdDegree PlaqPath LinePath Cube

theorem len_shN (x : List Nat) (c : Nat) : ∀ k, (shN x c k).length = x.length
  | 0 => rfl
  | k + 1 => by show (shf (shN x c k) c).length = _; rw [Cube.len_shf, len_shN x c k]

theorem nthN_shN (x : List Nat) (c : Nat) (hc : c < x.length) : ∀ k, nthN (shN x c k) c = nthN x c + k
  | 0 => rfl
  | k + 1 => by
    show nthN (shf (shN x c k) c) c = nthN x c + (k + 1)
    rw [nthN_shf_self _ c (by rw [len_shN]; exact hc), nthN_shN x c hc k]; rfl

theorem allLt_shN (n : Nat) (x : List Nat) (c : Nat) (hc : c < x.length) (hx : allLt n x) :
    ∀ k, nthN x c + k < n → allLt n (shN x c k)
  | 0, _ => hx
  | k + 1, h => by
    have ih := allLt_shN n x c hc hx k (Nat.lt_of_succ_lt h)
    show allLt n (shf (shN x c k) c)
    apply allLt_shf n _ c ih
    rw [nthN_shN x c hc k]; exact h

/-- **A line in direction c inside the box is a touching path.** -/
theorem lineB_box (n d : Nat) (x : List Nat) (a c k : Nat) (hx : x.length = d) (hlt : allLt n x) (hac : a < c)
    (hc : c < d) (hk : nthN x c + k < n) :
    pathP (boxL n d) (boxP n d) (x, a, c) (lineB x a c k) ∧ lastP (x, a, c) (lineB x a c k) = (shN x c k, a, c) := by
  apply lineB_path
  intro i hi
  have hcx : c < x.length := by rw [hx]; exact hc
  have hl : allLt n (shN x c (i + 1)) := allLt_shN n x c hcx hlt (i + 1) (Nat.lt_of_le_of_lt (Nat.add_le_add_left hi _) hk)
  have hlen : (shN x c (i + 1)).length = d := by rw [len_shN, hx]
  exact ⟨mem_boxP n d _ a c hlen hl hac hc,
    mem_boxL n d _ a hlen (allLt_mono n (n + 1) (Nat.le_succ n) _ hl) (Nat.lt_trans hac hc)⟩

/-- **Move by k in a third direction c > a inside the box** (start (x, a, b) in the box). -/
theorem moveC_box (n d : Nat) (x : List Nat) (a b c k : Nat) (hx : x.length = d) (hlt : allLt n x)
    (hac : a < c) (hc : c < d) (hab : a < b) (hb : b < d) (hk : nthN x c + k < n) :
    pathP (boxL n d) (boxP n d) (x, a, b) (moveC x a b c k) ∧ lastP (x, a, b) (moveC x a b c k) = (shN x c k, a, b) ∧
      (moveC x a b c k).length = k + 2 := by
  have hcx : c < x.length := by rw [hx]; exact hc
  have hlk : allLt n (shN x c k) := allLt_shN n x c hcx hlt k hk
  have hlenk : (shN x c k).length = d := by rw [len_shN, hx]
  have had : a < d := Nat.lt_trans hac hc
  apply moveC_path
  · exact mem_boxP n d x a c hx hlt hac hc
  · exact mem_boxL n d x a hx (allLt_mono n (n + 1) (Nat.le_succ n) _ hlt) had
  · intro i hi
    have hl : allLt n (shN x c (i + 1)) := allLt_shN n x c hcx hlt (i + 1) (Nat.lt_of_le_of_lt (Nat.add_le_add_left hi _) hk)
    have hlen : (shN x c (i + 1)).length = d := by rw [len_shN, hx]
    exact ⟨mem_boxP n d _ a c hlen hl hac hc, mem_boxL n d _ a hlen (allLt_mono n (n + 1) (Nat.le_succ n) _ hl) had⟩
  · exact mem_boxP n d _ a b hlenk hlk hab hb
  · exact mem_boxL n d _ a hlenk (allLt_mono n (n + 1) (Nat.le_succ n) _ hlk) had

def moveC' (x : List Nat) (a b c k : Nat) : List Pq := [(x, c, a)] ++ lineA x c a k ++ [(shN x c k, a, b)]

/-- (x, a, b) and (x, c, a) share the link (x, a) -/
theorem touch_ca (LL : List Lk) (x : List Nat) (a b c : Nat) (hm : memL (x, a) LL) :
    touch (vec LL (x, c, a)) (vec LL (x, a, b)) = true :=
  TouchLink.touch_vec LL _ _ _ hm (NeighborTouch.linkIn_4 x c a) (NeighborTouch.linkIn_1 x a b)

theorem touch_ac (LL : List Lk) (x : List Nat) (a b c : Nat) (hm : memL (x, a) LL) :
    touch (vec LL (x, a, b)) (vec LL (x, c, a)) = true := by
  rw [touch_symm]; exact touch_ca LL x a b c hm

/-- **Move by k in a direction c < a inside the box.** -/
theorem moveC'_box (n d : Nat) (x : List Nat) (a b c k : Nat) (hx : x.length = d) (hlt : allLt n x)
    (hca : c < a) (had : a < d) (hab : a < b) (hb : b < d) (hk : nthN x c + k < n) :
    pathP (boxL n d) (boxP n d) (x, a, b) (moveC' x a b c k) ∧ lastP (x, a, b) (moveC' x a b c k) = (shN x c k, a, b) ∧
      (moveC' x a b c k).length = k + 2 := by
  have hcd : c < d := Nat.lt_trans hca had
  have hcx : c < x.length := by rw [hx]; exact hcd
  have hlk : allLt n (shN x c k) := allLt_shN n x c hcx hlt k hk
  have hlenk : (shN x c k).length = d := by rw [len_shN, hx]
  have m1 : memL (x, a) (boxL n d) := mem_boxL n d x a hx (allLt_mono n (n + 1) (Nat.le_succ n) _ hlt) had
  have p1 : pathP (boxL n d) (boxP n d) (x, a, b) [(x, c, a)] := ⟨mem_boxP n d x c a hx hlt hca had, touch_ca _ x a b c m1, trivial⟩
  have p2 := lineA_path (boxL n d) (boxP n d) c a k x (fun i hi => by
    have hl : allLt n (shN x c (i + 1)) := allLt_shN n x c hcx hlt (i + 1) (Nat.lt_of_le_of_lt (Nat.add_le_add_left hi _) hk)
    have hlen : (shN x c (i + 1)).length = d := by rw [len_shN, hx]
    exact ⟨mem_boxP n d _ c a hlen hl hca had, mem_boxL n d _ a hlen (allLt_mono n (n + 1) (Nat.le_succ n) _ hl) had⟩)
  have m3 : memL (shN x c k, a) (boxL n d) := mem_boxL n d _ a hlenk (allLt_mono n (n + 1) (Nat.le_succ n) _ hlk) had
  have p3 : pathP (boxL n d) (boxP n d) (shN x c k, c, a) [(shN x c k, a, b)] :=
    ⟨mem_boxP n d _ a b hlenk hlk hab hb, touch_ac _ _ a b c m3, trivial⟩
  have l12 : lastP (x, a, b) ([(x, c, a)] ++ lineA x c a k) = (shN x c k, c, a) := by
    rw [lastP_append]; exact p2.2
  refine ⟨?_, ?_, ?_⟩
  · show pathP _ _ (x, a, b) (([(x, c, a)] ++ lineA x c a k) ++ [(shN x c k, a, b)])
    apply pathP_append
    · exact pathP_append _ _ _ _ _ p1 p2.1
    · rw [l12]; exact p3
  · show lastP (x, a, b) (([(x, c, a)] ++ lineA x c a k) ++ [(shN x c k, a, b)]) = _
    rw [lastP_append, l12]; rfl
  · show (([(x, c, a)] ++ lineA x c a k) ++ [(shN x c k, a, b)]).length = k + 2
    rw [len_append, len_append, len_lineA]
    show 1 + k + 1 = k + 2
    rw [Nat.add_comm 1 k]

/-- **A line in the plaquette's own first direction a inside the box.** -/
theorem lineA_box (n d : Nat) (x : List Nat) (a b k : Nat) (hx : x.length = d) (hlt : allLt n x) (hab : a < b)
    (hb : b < d) (hk : nthN x a + k < n) :
    pathP (boxL n d) (boxP n d) (x, a, b) (lineA x a b k) ∧ lastP (x, a, b) (lineA x a b k) = (shN x a k, a, b) := by
  apply lineA_path
  intro i hi
  have hax : a < x.length := by rw [hx]; exact Nat.lt_trans hab hb
  have hl : allLt n (shN x a (i + 1)) := allLt_shN n x a hax hlt (i + 1) (Nat.lt_of_le_of_lt (Nat.add_le_add_left hi _) hk)
  have hlen : (shN x a (i + 1)).length = d := by rw [len_shN, hx]
  exact ⟨mem_boxP n d _ a b hlen hl hab hb, mem_boxL n d _ b hlen (allLt_mono n (n + 1) (Nat.le_succ n) _ hl) hb⟩

end BoxPath

#print axioms BoxPath.nthN_shN
#print axioms BoxPath.allLt_shN
#print axioms BoxPath.lineB_box
#print axioms BoxPath.moveC_box
#print axioms BoxPath.moveC'_box
#print axioms BoxPath.lineA_box

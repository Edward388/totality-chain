/-
  T193 (topological), part 17. found/Top17 — the wires of a layer list,
  level by level: the object at level k (lev), the wire at position p of
  level k as the output port that starts it (bw, traced backwards), the
  input port where the wire at position p of level k ends (fw, traced
  forwards); bw is one-to-one at each level, the end of bw k p is fw k p,
  and the start of fw k p is bw k p.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Top16

namespace Found

namespace TP

open DetChain LibRing SD

variable {S : Sig}

/-! ## arithmetic without the propext-carrying library lemmas -/

theorem asub : (a r : Nat) → (a + r) - a = r
  | 0, r => Nat.zero_add r
  | a + 1, r => by rw [Nat.succ_add, Nat.succ_sub_succ]; exact asub a r

theorem subD : (x p : Nat) → x ≤ p → x + (p - x) = p
  | 0, p, _ => Nat.zero_add p
  | x + 1, 0, h => absurd h (Nat.not_succ_le_zero x)
  | x + 1, p + 1, h => by
    rw [Nat.succ_sub_succ, Nat.succ_add]
    exact congrArg Nat.succ (subD x p (Nat.le_of_succ_le_succ h))

theorem lenA {α : Type} : (a b : List α) → (a ++ b).length = a.length + b.length
  | [], b => (Nat.zero_add _).symm
  | _ :: a, b => by
    show (a ++ b).length + 1 = a.length + 1 + b.length
    rw [lenA a b, Nat.add_right_comm]

theorem getD_l : (a b : List Nat) → (p : Nat) → p < a.length → getD (a ++ b) p = getD a p
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: a, b, p + 1, h => getD_l a b p (Nat.lt_of_succ_lt_succ h)

theorem getD_r : (a b : List Nat) → (q : Nat) → getD (a ++ b) (a.length + q) = getD b q
  | [], b, q => by show getD b (0 + q) = _; rw [Nat.zero_add]
  | c :: a, b, q => by
    show getD (c :: (a ++ b)) (a.length + 1 + q) = _
    rw [Nat.add_right_comm]; exact getD_r a b q

/-! ## layers -/

def lget : List (Ly S) → Nat → Option (Ly S)
  | [], _ => none
  | l :: _, 0 => some l
  | _ :: D, k + 1 => lget D k

def ldropN : Nat → List (Ly S) → List (Ly S)
  | 0, D => D
  | _ + 1, [] => []
  | k + 1, _ :: D => ldropN k D

def ldrop (D : List (Ly S)) (k : Nat) : List (Ly S) := ldropN k D

theorem lget_nil {k : Nat} {l : Ly S} (h : lget ([] : List (Ly S)) k = some l) : False := by
  cases k <;> cases h

theorem lget_lt : (D : List (Ly S)) → (k : Nat) → k < D.length → ∃ l, lget D k = some l
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | l :: _, 0, _ => ⟨l, rfl⟩
  | _ :: D, k + 1, h => lget_lt D k (Nat.lt_of_succ_lt_succ h)

theorem lget_ge : (D : List (Ly S)) → (k : Nat) → D.length ≤ k → lget D k = none
  | [], _, _ => by unfold lget; rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: D, k + 1, h => lget_ge D k (Nat.le_of_succ_le_succ h)

theorem lget_some_lt : (D : List (Ly S)) → (k : Nat) → {l : Ly S} → lget D k = some l → k < D.length
  | [], _, _, h => (lget_nil h).elim
  | _ :: _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: D, k + 1, _, h => Nat.succ_lt_succ (lget_some_lt D k h)

theorem ldrop_some : (D : List (Ly S)) → (k : Nat) → {l : Ly S} → lget D k = some l → ldrop D k = l :: ldrop D (k + 1)
  | [], _, _, h => (lget_nil h).elim
  | _ :: _, 0, _, h => by cases h; rfl
  | _ :: D, k + 1, _, h => ldrop_some D k h

theorem ldrop_len : (D : List (Ly S)) → ldrop D D.length = []
  | [] => rfl
  | _ :: D => ldrop_len D

/-- the object at level k -/
def lev (A : Ob) (D : List (Ly S)) : Nat → Ob
  | 0 => A
  | k + 1 => match lget D k with
    | some l => l.L ++ S.cod l.g ++ l.R
    | none => lev A D k

theorem lev_cons (A : Ob) (l : Ly S) (D : List (Ly S)) : (k : Nat) →
    lev A (l :: D) (k + 1) = lev (l.L ++ S.cod l.g ++ l.R) D k
  | 0 => rfl
  | k + 1 => by
    show (match lget D k with
      | some l' => l'.L ++ S.cod l'.g ++ l'.R
      | none => lev A (l :: D) (k + 1)) = (match lget D k with
      | some l' => l'.L ++ S.cod l'.g ++ l'.R
      | none => lev (l.L ++ S.cod l.g ++ l.R) D k)
    rw [lev_cons A l D k]

/-- the level before a layer is its input -/
theorem lev_in : {D : List (Ly S)} → {A B : Ob} → DTy D A B → (k : Nat) → {l : Ly S} → lget D k = some l →
    lev A D k = l.L ++ S.dom l.g ++ l.R
  | _, _, _, .nil _, _, _, h => (lget_nil h).elim
  | _, _, _, .cons e _, 0, _, h => by cases h; exact e
  | _, _, _, .cons _ hD, k + 1, _, h => by rw [lev_cons]; exact lev_in hD k h

theorem lev_end : {D : List (Ly S)} → {A B : Ob} → DTy D A B → lev A D D.length = B
  | _, _, _, .nil _ => rfl
  | _, _, _, .cons _ hD => by
    show lev _ _ (_ + 1) = _
    rw [lev_cons]; exact lev_end hD

theorem lev_out (A : Ob) (D : List (Ly S)) (k : Nat) {l : Ly S} (h : lget D k = some l) :
    lev A D (k + 1) = l.L ++ S.cod l.g ++ l.R := by
  show (match lget D k with
    | some l => l.L ++ S.cod l.g ++ l.R
    | none => lev A D k) = _
  rw [h]

/-! ## the wire at a position, traced backwards to the port that starts it -/

def bwStep (A : Ob) (k : Nat) (l : Ly S) (prev : Nat → Nat × Nat) (p : Nat) : Nat × Nat :=
  match Nat.decLt p l.L.length with
  | isTrue _ => prev p
  | isFalse _ => match Nat.decLt p (l.L.length + (S.cod l.g).length) with
    | isTrue _ => (A.length + k, p - l.L.length)
    | isFalse _ => prev (p - (l.L.length + (S.cod l.g).length) + (l.L.length + (S.dom l.g).length))

def bw (A : Ob) (D : List (Ly S)) : Nat → Nat → Nat × Nat
  | 0, p => (p, 0)
  | k + 1, p => match lget D k with
    | none => bw A D k p
    | some l => bwStep A k l (bw A D k) p

section B

variable (A : Ob) (D : List (Ly S)) {k : Nat} {l : Ly S} (hl : lget D k = some l)
include hl

theorem bw_some (p : Nat) : bw A D (k + 1) p = bwStep A k l (bw A D k) p := by
  show (match lget D k with
    | none => bw A D k p
    | some l => bwStep A k l (bw A D k) p) = _
  rw [hl]

theorem bw_L {p : Nat} (hp : p < l.L.length) : bw A D (k + 1) p = bw A D k p := by
  rw [bw_some A D hl]
  unfold bwStep
  match Nat.decLt p l.L.length with
  | isTrue _ => rfl
  | isFalse h => exact absurd hp h

theorem bw_O {q : Nat} (hq : q < (S.cod l.g).length) : bw A D (k + 1) (l.L.length + q) = (A.length + k, q) := by
  rw [bw_some A D hl]
  unfold bwStep
  match Nat.decLt (l.L.length + q) l.L.length with
  | isTrue h => exact absurd h (Nat.not_lt_of_le (Nat.le_add_right _ _))
  | isFalse _ =>
    match Nat.decLt (l.L.length + q) (l.L.length + (S.cod l.g).length) with
    | isTrue _ => show (A.length + k, (l.L.length + q) - l.L.length) = _; rw [asub]
    | isFalse h => exact absurd (Nat.add_lt_add_left hq _) h

theorem bw_R (r : Nat) : bw A D (k + 1) (l.L.length + (S.cod l.g).length + r) =
    bw A D k (l.L.length + (S.dom l.g).length + r) := by
  have h1 : ¬ l.L.length + (S.cod l.g).length + r < l.L.length :=
    Nat.not_lt_of_le (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have h2 : ¬ l.L.length + (S.cod l.g).length + r < l.L.length + (S.cod l.g).length :=
    Nat.not_lt_of_le (Nat.le_add_right _ _)
  rw [bw_some A D hl]
  unfold bwStep
  match Nat.decLt (l.L.length + (S.cod l.g).length + r) l.L.length with
  | isTrue h => exact absurd h h1
  | isFalse _ =>
    match Nat.decLt (l.L.length + (S.cod l.g).length + r) (l.L.length + (S.cod l.g).length) with
    | isTrue h => exact absurd h h2
    | isFalse _ =>
      show bw A D k (l.L.length + (S.cod l.g).length + r - (l.L.length + (S.cod l.g).length) +
        (l.L.length + (S.dom l.g).length)) = _
      rw [asub, Nat.add_comm r]

end B

/-! ## the port where a wire ends, traced forwards -/

def fwS (nA N : Nat) : List (Ly S) → Nat → Nat → Nat × Nat
  | [], _, p => (nA + N + p, 0)
  | l :: Ds, k, p => match Nat.decLt p l.L.length with
    | isTrue _ => fwS nA N Ds (k + 1) p
    | isFalse _ => match Nat.decLt p (l.L.length + (S.dom l.g).length) with
      | isTrue _ => (nA + k, p - l.L.length)
      | isFalse _ => fwS nA N Ds (k + 1) (p - (l.L.length + (S.dom l.g).length) + (l.L.length + (S.cod l.g).length))

def fw (A : Ob) (D : List (Ly S)) (k p : Nat) : Nat × Nat := fwS A.length D.length (ldrop D k) k p

theorem fw_end (A : Ob) (D : List (Ly S)) (p : Nat) : fw A D D.length p = (A.length + D.length + p, 0) := by
  unfold fw ldrop; rw [show ldropN D.length D = [] from ldrop_len D]; rfl

section W

variable (A : Ob) (D : List (Ly S)) {k : Nat} {l : Ly S} (hl : lget D k = some l)
include hl

theorem fw_some (p : Nat) : fw A D k p = (match Nat.decLt p l.L.length with
    | isTrue _ => fw A D (k + 1) p
    | isFalse _ => match Nat.decLt p (l.L.length + (S.dom l.g).length) with
      | isTrue _ => (A.length + k, p - l.L.length)
      | isFalse _ => fw A D (k + 1) (p - (l.L.length + (S.dom l.g).length) + (l.L.length + (S.cod l.g).length))) := by
  unfold fw
  rw [show ldrop D k = l :: ldrop D (k + 1) from ldrop_some D k hl]
  rfl

theorem fw_L {p : Nat} (hp : p < l.L.length) : fw A D k p = fw A D (k + 1) p := by
  rw [fw_some A D hl]
  match Nat.decLt p l.L.length with
  | isTrue _ => rfl
  | isFalse h => exact absurd hp h

theorem fw_D {q : Nat} (hq : q < (S.dom l.g).length) : fw A D k (l.L.length + q) = (A.length + k, q) := by
  rw [fw_some A D hl]
  match Nat.decLt (l.L.length + q) l.L.length with
  | isTrue h => exact absurd h (Nat.not_lt_of_le (Nat.le_add_right _ _))
  | isFalse _ =>
    match Nat.decLt (l.L.length + q) (l.L.length + (S.dom l.g).length) with
    | isTrue _ => show (A.length + k, (l.L.length + q) - l.L.length) = _; rw [asub]
    | isFalse h => exact absurd (Nat.add_lt_add_left hq _) h

theorem fw_R (r : Nat) : fw A D k (l.L.length + (S.dom l.g).length + r) =
    fw A D (k + 1) (l.L.length + (S.cod l.g).length + r) := by
  have h1 : ¬ l.L.length + (S.dom l.g).length + r < l.L.length :=
    Nat.not_lt_of_le (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have h2 : ¬ l.L.length + (S.dom l.g).length + r < l.L.length + (S.dom l.g).length :=
    Nat.not_lt_of_le (Nat.le_add_right _ _)
  rw [fw_some A D hl]
  match Nat.decLt (l.L.length + (S.dom l.g).length + r) l.L.length with
  | isTrue h => exact absurd h h1
  | isFalse _ =>
    match Nat.decLt (l.L.length + (S.dom l.g).length + r) (l.L.length + (S.dom l.g).length) with
    | isTrue h => exact absurd h h2
    | isFalse _ =>
      show fw A D (k + 1) (l.L.length + (S.dom l.g).length + r - (l.L.length + (S.dom l.g).length) +
        (l.L.length + (S.cod l.g).length)) = _
      rw [asub, Nat.add_comm r]

end W

/-! ## node kinds -/

def ckind (A : Ob) (D : List (Ly S)) (n : Nat) : NK S :=
  match Nat.decLt n A.length with
  | isTrue _ => .src (getD A n)
  | isFalse _ => match lget D (n - A.length) with
    | some l => .box l.g
    | none => .snk (getD (lev A D D.length) (n - A.length - D.length))

theorem ckind_src (A : Ob) (D : List (Ly S)) {n : Nat} (h : n < A.length) : ckind A D n = .src (getD A n) := by
  unfold ckind
  match Nat.decLt n A.length with
  | isTrue _ => rfl
  | isFalse h' => exact absurd h h'

theorem ckind_box (A : Ob) (D : List (Ly S)) {j : Nat} {l : Ly S} (h : lget D j = some l) :
    ckind A D (A.length + j) = .box l.g := by
  unfold ckind
  match Nat.decLt (A.length + j) A.length with
  | isTrue h' => exact absurd h' (Nat.not_lt_of_le (Nat.le_add_right _ _))
  | isFalse _ => show (match lget D (A.length + j - A.length) with
      | some l => NK.box l.g
      | none => _) = _
                 rw [asub, h]

theorem ckind_snk (A : Ob) (D : List (Ly S)) (s : Nat) :
    ckind A D (A.length + D.length + s) = .snk (getD (lev A D D.length) s) := by
  unfold ckind
  match Nat.decLt (A.length + D.length + s) A.length with
  | isTrue h' => exact absurd h' (Nat.not_lt_of_le (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
  | isFalse _ =>
    show (match lget D (A.length + D.length + s - A.length) with
      | some l => NK.box l.g
      | none => .snk (getD (lev A D D.length) (A.length + D.length + s - A.length - D.length))) = _
    rw [Nat.add_assoc, asub, lget_ge D _ (Nat.le_add_right _ _), asub]

end TP

end Found

#print axioms Found.TP.subD
#print axioms Found.TP.lev_in
#print axioms Found.TP.bw_L
#print axioms Found.TP.bw_O
#print axioms Found.TP.bw_R
#print axioms Found.TP.fw_L
#print axioms Found.TP.fw_D
#print axioms Found.TP.fw_R
#print axioms Found.TP.ckind_snk
#print axioms Found.TP.asub
#print axioms Found.TP.lenA
#print axioms Found.TP.getD_l
#print axioms Found.TP.getD_r
#print axioms Found.TP.lget_nil
#print axioms Found.TP.lget_lt
#print axioms Found.TP.lget_ge
#print axioms Found.TP.lget_some_lt
#print axioms Found.TP.ldrop_some
#print axioms Found.TP.ldrop_len
#print axioms Found.TP.lev_cons
#print axioms Found.TP.lev_end
#print axioms Found.TP.lev_out
#print axioms Found.TP.bw_some
#print axioms Found.TP.fw_end
#print axioms Found.TP.fw_some
#print axioms Found.TP.ckind_src
#print axioms Found.TP.ckind_box

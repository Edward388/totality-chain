/-
  hodge/P1Oct.lean — HODGE goal HC-T1c (first piece): the octahedral complex for the triangulation of P^1.
  Vertices 0..3 are the equator points q = 1, i, -1, -i of the octahedron |p1| + |p2| + |p3| = 1, vertex 4 is the
  north pole and vertex 5 the south pole; the complex has 8 triangles, 12 edges and 6 vertices. This file checks
  the combinatorial clauses of IsTriang (stmt/hodgef/Triang): the complex is closed under faces, its simplices are
  strictly increasing, and every vertex index is below 6. The check is a Boolean function evaluated by rfl,
  with hand-proved soundness lemmas.
    allB_of, memL_sound, incrB_sound, chk_true, oct_complex, oct_vert
  Lean 4 core plus stmt/hodgef/Triang.
-/
import stmt.hodgef.Triang

namespace P1Oct
open Open.HodgeF LibRat Open.RQ

/-! ## Boolean helpers and their soundness -/

theorem and_l {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => exact Bool.noConfusion h

theorem and_r {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => exact Bool.noConfusion h

/-- f holds at 0, …, n − 1. -/
def allB (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => allB f n && f n

theorem allB_of (f : Nat → Bool) : ∀ n, allB f n = true → ∀ i, i < n → f i = true
  | 0, _, i, hi => (Nat.not_lt_zero i hi).elim
  | n + 1, h, i, hi => by
    cases Nat.lt_or_ge i n with
    | inl hl => exact allB_of f n (and_l h) i hl
    | inr hg =>
      have e : i = n := Nat.le_antisymm (Nat.le_of_lt_succ hi) hg
      rw [e]; exact and_r h

def lsEq : List Nat → List Nat → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: l, b :: m => Nat.beq a b && lsEq l m

theorem lsEq_sound : ∀ (l m : List Nat), lsEq l m = true → l = m
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | a :: l, b :: m, h => by
    have e1 : a = b := Nat.eq_of_beq_eq_true (and_l h)
    have e2 : l = m := lsEq_sound l m (and_r h)
    rw [e1, e2]

def memL (s : List Nat) : List (List Nat) → Bool
  | [] => false
  | t :: K => lsEq t s || memL s K

theorem memL_sound (s : List Nat) : ∀ K, memL s K = true → s ∈ K
  | [], h => Bool.noConfusion h
  | t :: K, h => by
    cases e : lsEq t s with
    | true => rw [lsEq_sound t s e]; exact List.Mem.head _
    | false =>
      have h' : (false || memL s K) = true := by rw [← e]; exact h
      exact List.Mem.tail _ (memL_sound s K h')

def incrB : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: l => Nat.blt a b && incrB (b :: l)

theorem incrB_sound : ∀ s, incrB s = true → Incr s
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: b :: l, h => ⟨Nat.le_of_ble_eq_true (and_l h), incrB_sound (b :: l) (and_r h)⟩

def neNil : List Nat → Bool
  | [] => false
  | _ :: _ => true

theorem neNil_sound : ∀ s : List Nat, neNil s = true → s ≠ []
  | [], h => Bool.noConfusion h
  | _ :: _, _ => fun e => nomatch e

theorem mem_of_all {α : Type} (f : α → Bool) {x : α} : ∀ {l : List α}, l.all f = true → x ∈ l → f x = true
  | _ :: _, h, List.Mem.head _ => and_l h
  | _ :: _, h, List.Mem.tail _ m => mem_of_all f (and_r h) m

/-! ## The octahedral complex -/

def octK : List Simp :=
  [[0, 1, 4], [1, 2, 4], [2, 3, 4], [0, 3, 4], [0, 1, 5], [1, 2, 5], [2, 3, 5], [0, 3, 5],
   [0, 1], [1, 2], [2, 3], [0, 3], [0, 4], [1, 4], [2, 4], [3, 4], [0, 5], [1, 5], [2, 5], [3, 5],
   [0], [1], [2], [3], [4], [5]]

def faceOK (K : List Simp) (s : Simp) : Bool :=
  allB (fun i => Nat.blt s.length 2 || memL (eraseAt s i) K) s.length

def simpOK (K : List Simp) (V : Nat) (s : Simp) : Bool :=
  neNil s && incrB s && faceOK K s && s.all (fun v => Nat.blt v V)

theorem chk_true : octK.all (simpOK octK 6) = true := rfl

theorem two_le_false (n : Nat) (h : 2 ≤ n) : Nat.blt n 2 = false := by
  cases e : Nat.blt n 2 with
  | false => rfl
  | true => exact (Nat.lt_irrefl 2 (Nat.lt_of_le_of_lt h (Nat.le_of_ble_eq_true e))).elim

/-- **The octahedral complex is a simplicial complex.** -/
theorem oct_complex : IsComplex octK := by
  refine ⟨fun s hs => ?_, fun s hs i hi h2 => ?_⟩
  · have h : (neNil s && incrB s && faceOK octK s && s.all (fun v => Nat.blt v 6)) = true :=
      mem_of_all (simpOK octK 6) chk_true hs
    exact ⟨neNil_sound s (and_l (and_l (and_l h))), incrB_sound s (and_r (and_l (and_l h)))⟩
  · have h : (neNil s && incrB s && faceOK octK s && s.all (fun v => Nat.blt v 6)) = true :=
      mem_of_all (simpOK octK 6) chk_true hs
    have hf : (Nat.blt s.length 2 || memL (eraseAt s i) octK) = true :=
      allB_of (fun i => Nat.blt s.length 2 || memL (eraseAt s i) octK) s.length (and_r (and_l h)) i hi
    rw [two_le_false s.length h2] at hf
    exact memL_sound _ octK hf

/-- **Every vertex index is below 6.** -/
theorem oct_vert : ∀ s, s ∈ octK → ∀ v, v ∈ s → v < 6 := fun s hs v hv => by
  have h : (neNil s && incrB s && faceOK octK s && s.all (fun v => Nat.blt v 6)) = true :=
    mem_of_all (simpOK octK 6) chk_true hs
  have hv' : Nat.blt v 6 = true := mem_of_all (fun v => Nat.blt v 6) (and_r h) hv
  exact Nat.le_of_ble_eq_true hv'

end P1Oct

#print axioms P1Oct.allB_of
#print axioms P1Oct.lsEq_sound
#print axioms P1Oct.memL_sound
#print axioms P1Oct.incrB_sound
#print axioms P1Oct.neNil_sound
#print axioms P1Oct.mem_of_all
#print axioms P1Oct.chk_true
#print axioms P1Oct.two_le_false
#print axioms P1Oct.oct_complex
#print axioms P1Oct.oct_vert

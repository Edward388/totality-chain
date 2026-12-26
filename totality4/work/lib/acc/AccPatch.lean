/-
  lib/acc/AccPatch.lean — T46 shared library, P vs NP cell 5' (round 1291, unit route for W66, circuit pieces).
  A patch is a list of settings (position, value); ap x P applies them in order with setB. A gate whose weights are 0
  on every position of a patch ignores it (cntW_ap, gW_ap); patches on disjoint positions commute (ap_comm).
  sq_gen: if on a square of four inputs every gate is unchanged along one of the two directions, the number of gates
  on is additive (c11 + c00 = c10 + c01). sq_patch: the square made by two units (two patch pairs on disjoint
  positions) when every gate ignores the positions of one of the two units -- the multi-position form of
  AccSqAdd.sq_add. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSqAdd
namespace LibAccPatch
open LibAccXm6W (cntW gW cntGW)
open LibAccSqAdd (wAt setB cntW_set setB_comm add_step)

def ap : List Bool → List (Nat × Bool) → List Bool
  | x, [] => x
  | x, s :: P => ap (setB x s.1 s.2) P

/-- All positions of P have weight 0 in ws. -/
def ZeroOn (ws : List Nat) : List (Nat × Bool) → Prop
  | [] => True
  | s :: P => wAt ws s.1 = 0 ∧ ZeroOn ws P

/-- Position i is not set by P. -/
def NotIn (i : Nat) : List (Nat × Bool) → Prop
  | [] => True
  | s :: P => i ≠ s.1 ∧ NotIn i P

/-- No position of P is set by Q. -/
def Disj (Q : List (Nat × Bool)) : List (Nat × Bool) → Prop
  | [] => True
  | s :: P => NotIn s.1 Q ∧ Disj Q P

theorem cntW_ap (ws : List Nat) : ∀ (P : List (Nat × Bool)) (x : List Bool), ZeroOn ws P → cntW ws (ap x P) = cntW ws x
  | [], _, _ => rfl
  | s :: P, x, h => by
    show cntW ws (ap (setB x s.1 s.2) P) = cntW ws x
    rw [cntW_ap ws P _ h.2, cntW_set ws x s.1 s.2 h.1]

theorem gW_ap (ws : List Nat) (c : Nat) (P : List (Nat × Bool)) (x : List Bool) (h : ZeroOn ws P) :
    gW ws c (ap x P) = gW ws c x := by
  unfold gW; rw [cntW_ap ws P x h]

theorem set_ap (i : Nat) (a : Bool) : ∀ (P : List (Nat × Bool)) (x : List Bool), NotIn i P →
    setB (ap x P) i a = ap (setB x i a) P
  | [], _, _ => rfl
  | s :: P, x, h => by
    show setB (ap (setB x s.1 s.2) P) i a = ap (setB (setB x i a) s.1 s.2) P
    rw [set_ap i a P _ h.2, setB_comm x s.1 i s.2 a (fun e => h.1 e.symm)]

theorem ap_comm (Q : List (Nat × Bool)) : ∀ (P : List (Nat × Bool)) (x : List Bool), Disj Q P →
    ap (ap x P) Q = ap (ap x Q) P
  | [], _, _ => rfl
  | s :: P, x, h => by
    show ap (ap (setB x s.1 s.2) P) Q = ap (setB (ap x Q) s.1 s.2) P
    rw [ap_comm Q P _ h.2, set_ap s.1 s.2 Q x h.1]

/-- **sq_gen.** -/
theorem sq_gen (x11 x00 x10 x01 : List Bool) : ∀ G : List (List Nat × Nat),
    (∀ ws c, (ws, c) ∈ G → (gW ws c x11 = gW ws c x01 ∧ gW ws c x10 = gW ws c x00) ∨
      (gW ws c x11 = gW ws c x10 ∧ gW ws c x01 = gW ws c x00)) →
    cntGW G x11 + cntGW G x00 = cntGW G x10 + cntGW G x01
  | [], _ => rfl
  | (ws, c) :: G, h =>
    add_step _ _ _ _ _ _ _ _ (sq_gen x11 x00 x10 x01 G (fun ws' c' hm => h ws' c' (List.Mem.tail _ hm)))
      (h ws c (List.Mem.head _))

/-- Every gate ignores unit 1 (patches A1, B1) or unit 2 (patches A2, B2). -/
def Sep (A1 B1 A2 B2 : List (Nat × Bool)) : List (List Nat × Nat) → Prop
  | [] => True
  | (ws, _) :: G => ((ZeroOn ws A1 ∧ ZeroOn ws B1) ∨ (ZeroOn ws A2 ∧ ZeroOn ws B2)) ∧ Sep A1 B1 A2 B2 G

theorem sep_mem (A1 B1 A2 B2 : List (Nat × Bool)) : ∀ (G : List (List Nat × Nat)), Sep A1 B1 A2 B2 G →
    ∀ ws c, (ws, c) ∈ G → (ZeroOn ws A1 ∧ ZeroOn ws B1) ∨ (ZeroOn ws A2 ∧ ZeroOn ws B2)
  | [], _, _, _, hm => nomatch hm
  | (ws', c') :: G, h, ws, c, hm => by
    cases hm with
    | head => exact h.1
    | tail _ hm' => exact sep_mem A1 B1 A2 B2 G h.2 ws c hm'

/-- **sq_patch.** Two units on disjoint positions, every gate ignoring one of them: additivity on the square. -/
theorem sq_patch (A1 B1 A2 B2 : List (Nat × Bool)) (x : List Bool) (dA : Disj A2 A1) (dB : Disj B2 B1)
    (dAB : Disj B2 A1) (dBA : Disj A2 B1) (G : List (List Nat × Nat)) (hs : Sep A1 B1 A2 B2 G) :
    cntGW G (ap (ap x B1) B2) + cntGW G (ap (ap x A1) A2) = cntGW G (ap (ap x B1) A2) + cntGW G (ap (ap x A1) B2) := by
  refine sq_gen _ _ _ _ G (fun ws c hm => ?_)
  cases sep_mem A1 B1 A2 B2 G hs ws c hm with
  | inl h1 =>
    refine Or.inl ⟨?_, ?_⟩
    · rw [ap_comm B2 B1 x dB, ap_comm B2 A1 x dAB, gW_ap ws c B1 _ h1.2, gW_ap ws c A1 _ h1.1]
    · rw [ap_comm A2 B1 x dBA, ap_comm A2 A1 x dA, gW_ap ws c B1 _ h1.2, gW_ap ws c A1 _ h1.1]
  | inr h2 =>
    refine Or.inr ⟨?_, ?_⟩
    · rw [gW_ap ws c B2 _ h2.2, gW_ap ws c A2 _ h2.1]
    · rw [gW_ap ws c B2 _ h2.2, gW_ap ws c A2 _ h2.1]

end LibAccPatch

#print axioms LibAccPatch.cntW_ap
#print axioms LibAccPatch.gW_ap
#print axioms LibAccPatch.set_ap
#print axioms LibAccPatch.ap_comm
#print axioms LibAccPatch.sq_gen
#print axioms LibAccPatch.sep_mem
#print axioms LibAccPatch.sq_patch

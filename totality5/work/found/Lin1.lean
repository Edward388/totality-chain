/-
  T190 (Lindström), part 1. found/Lin1 — Cantor's back-and-forth argument
  for relational structures: if two countable structures (surjections from
  ℕ) carry a back-and-forth system of finite partial isomorphisms (lists of
  pairs), then they are isomorphic. The stages alternate "forth" for the
  k-th element of A and "back" for the k-th element of B (choices by the
  classical point K); the isomorphism sends a to the partner of a in any
  stage.

  Lean 4 core only, hand-written proofs, no axioms (classical logic only as
  the parameter K).
-/
import found.ClassicalPoint

namespace Found

namespace Lind

section BF

variable {A B : Type} (RA : Nat → List A → Prop) (RB : Nat → List B → Prop)

def fstL : List (A × B) → List A
  | [] => []
  | x :: l => x.1 :: fstL l

def sndL : List (A × B) → List B
  | [] => []
  | x :: l => x.2 :: sndL l

def lmap {X Y : Type} (f : X → Y) : List X → List Y
  | [] => []
  | x :: l => f x :: lmap f l

/-- a finite partial isomorphism -/
def PIso (p : List (A × B)) : Prop :=
  (∀ r (l : List (A × B)), (∀ x, x ∈ l → x ∈ p) → (RA r (fstL l) ↔ RB r (sndL l))) ∧
  ∀ x y, x ∈ p → y ∈ p → (x.1 = y.1 ↔ x.2 = y.2)

structure BFS (I : List (A × B) → Prop) : Prop where
  nil : I []
  piso : ∀ p, I p → PIso RA RB p
  forth : ∀ p, I p → ∀ a, ∃ b, I ((a, b) :: p)
  back : ∀ p, I p → ∀ b, ∃ a, I ((a, b) :: p)

structure Iso where
  f : A → B
  g : B → A
  gf : ∀ a, g (f a) = a
  fg : ∀ b, f (g b) = b
  pres : ∀ r l, RA r l ↔ RB r (lmap f l)

end BF

section Cantor

variable {A B : Type} {RA : Nat → List A → Prop} {RB : Nat → List B → Prop}
variable (K : CP.Classical') {I : List (A × B) → Prop} (hI : BFS RA RB I) (eA : Nat → A) (eB : Nat → B)

/-- the stages -/
def stage : Nat → {p : List (A × B) // I p}
  | 0 => ⟨[], hI.nil⟩
  | k + 1 =>
    let p := stage k
    let b := K.ch (fun b => I ((eA k, b) :: p.1)) (hI.forth p.1 p.2 (eA k))
    have h1 : I ((eA k, b) :: p.1) := K.ch_spec (fun b => I ((eA k, b) :: p.1)) (hI.forth p.1 p.2 (eA k))
    let a := K.ch (fun a => I ((a, eB k) :: (eA k, b) :: p.1)) (hI.back _ h1 (eB k))
    ⟨(a, eB k) :: (eA k, b) :: p.1, K.ch_spec (fun a => I ((a, eB k) :: (eA k, b) :: p.1)) (hI.back _ h1 (eB k))⟩

theorem stage_succ_sub (k : Nat) (x : A × B) (h : x ∈ (stage K hI eA eB k).1) : x ∈ (stage K hI eA eB (k + 1)).1 :=
  .tail _ (.tail _ h)

theorem stage_mono (k : Nat) : (j : Nat) → ∀ x, x ∈ (stage K hI eA eB k).1 → x ∈ (stage K hI eA eB (k + j)).1
  | 0, _, h => h
  | j + 1, x, h => stage_succ_sub K hI eA eB (k + j) x (stage_mono k j x h)

theorem forth_in (k : Nat) : ∃ b, (eA k, b) ∈ (stage K hI eA eB (k + 1)).1 :=
  ⟨_, .tail _ (.head _)⟩

theorem back_in (k : Nat) : ∃ a, (a, eB k) ∈ (stage K hI eA eB (k + 1)).1 :=
  ⟨_, .head _⟩

/-- two stages lie in a common stage -/
theorem common (k1 k2 : Nat) : ∀ x y, x ∈ (stage K hI eA eB k1).1 → y ∈ (stage K hI eA eB k2).1 →
    x ∈ (stage K hI eA eB (k1 + k2)).1 ∧ y ∈ (stage K hI eA eB (k1 + k2)).1 := fun x y hx hy =>
  ⟨stage_mono K hI eA eB k1 k2 x hx, by
    have h := stage_mono K hI eA eB k2 k1 y hy
    rw [Nat.add_comm] at h
    exact h⟩


theorem exA (sA : ∀ a, ∃ k, eA k = a) (a : A) : ∃ b, ∃ k, (a, b) ∈ (stage K hI eA eB k).1 :=
  match sA a with
  | ⟨k, e⟩ => match forth_in K hI eA eB k with
    | ⟨b, h⟩ => ⟨b, k + 1, by rw [← e]; exact h⟩

theorem exB (sB : ∀ b, ∃ k, eB k = b) (b : B) : ∃ a, ∃ k, (a, b) ∈ (stage K hI eA eB k).1 :=
  match sB b with
  | ⟨k, e⟩ => match back_in K hI eA eB k with
    | ⟨a, h⟩ => ⟨a, k + 1, by rw [← e]; exact h⟩

def fM (sA : ∀ a, ∃ k, eA k = a) (a : A) : B := K.ch (fun b => ∃ k, (a, b) ∈ (stage K hI eA eB k).1) (exA K hI eA eB sA a)
def gM (sB : ∀ b, ∃ k, eB k = b) (b : B) : A := K.ch (fun a => ∃ k, (a, b) ∈ (stage K hI eA eB k).1) (exB K hI eA eB sB b)

theorem fM_spec (sA : ∀ a, ∃ k, eA k = a) (a : A) : ∃ k, (a, fM K hI eA eB sA a) ∈ (stage K hI eA eB k).1 :=
  K.ch_spec (fun b => ∃ k, (a, b) ∈ (stage K hI eA eB k).1) (exA K hI eA eB sA a)
theorem gM_spec (sB : ∀ b, ∃ k, eB k = b) (b : B) : ∃ k, (gM K hI eA eB sB b, b) ∈ (stage K hI eA eB k).1 :=
  K.ch_spec (fun a => ∃ k, (a, b) ∈ (stage K hI eA eB k).1) (exB K hI eA eB sB b)

/-- in a common stage, partners agree -/
theorem agree {x y : A × B} {k1 k2 : Nat} (hx : x ∈ (stage K hI eA eB k1).1) (hy : y ∈ (stage K hI eA eB k2).1) :
    x.1 = y.1 ↔ x.2 = y.2 :=
  match common K hI eA eB k1 k2 x y hx hy with
  | ⟨h1, h2⟩ => (hI.piso _ (stage K hI eA eB (k1 + k2)).2).2 x y h1 h2

/-- all pairs (a, f a) for a in a list lie in one stage -/
theorem list_stage (sA : ∀ a, ∃ k, eA k = a) : (l : List A) → ∃ N, ∀ a, a ∈ l → (a, fM K hI eA eB sA a) ∈ (stage K hI eA eB N).1
  | [] => ⟨0, fun _ m => nomatch m⟩
  | a :: l => match fM_spec K hI eA eB sA a, list_stage sA l with
    | ⟨k, hk⟩, ⟨N, hN⟩ => ⟨k + N, fun x m => by
        cases m with
        | head => exact stage_mono K hI eA eB k N _ hk
        | tail _ m' => exact (common K hI eA eB k N _ _ hk (hN x m')).2⟩

def pairs (f : A → B) : List A → List (A × B)
  | [] => []
  | a :: l => (a, f a) :: pairs f l

theorem fst_pairs (f : A → B) : (l : List A) → fstL (pairs f l) = l
  | [] => rfl
  | a :: l => congrArg (List.cons a) (fst_pairs f l)

theorem snd_pairs (f : A → B) : (l : List A) → sndL (pairs f l) = lmap f l
  | [] => rfl
  | a :: l => congrArg (List.cons (f a)) (snd_pairs f l)

theorem mem_pairs (f : A → B) : (l : List A) → ∀ x, x ∈ pairs f l → ∃ a, a ∈ l ∧ x = (a, f a)
  | [], _, m => nomatch m
  | a :: l, x, m => by
    cases m with
    | head => exact ⟨a, .head _, rfl⟩
    | tail _ m' => match mem_pairs f l x m' with
      | ⟨b, hb, e⟩ => exact ⟨b, .tail _ hb, e⟩

include K hI in
/-- Cantor: a back-and-forth system between countable structures gives an isomorphism -/
def cantor (sA : ∀ a, ∃ k, eA k = a) (sB : ∀ b, ∃ k, eB k = b) : Iso RA RB :=
  { f := fM K hI eA eB sA
    g := gM K hI eA eB sB
    gf := fun a => match fM_spec K hI eA eB sA a, gM_spec K hI eA eB sB (fM K hI eA eB sA a) with
      | ⟨_, h1⟩, ⟨_, h2⟩ => ((agree K hI eA eB h2 h1).2 rfl)
    fg := fun b => match gM_spec K hI eA eB sB b, fM_spec K hI eA eB sA (gM K hI eA eB sB b) with
      | ⟨_, h1⟩, ⟨_, h2⟩ => ((agree K hI eA eB h2 h1).1 rfl)
    pres := fun r l => match list_stage K hI eA eB sA l with
      | ⟨N, hN⟩ => by
        have h := (hI.piso _ (stage K hI eA eB N).2).1 r (pairs (fM K hI eA eB sA) l) (fun x m =>
          match mem_pairs _ l x m with
          | ⟨a, ha, e⟩ => by rw [e]; exact hN a ha)
        rw [fst_pairs, snd_pairs] at h
        exact h }

end Cantor

end Lind

end Found

#print axioms Found.Lind.stage_mono
#print axioms Found.Lind.common
#print axioms Found.Lind.list_stage
#print axioms Found.Lind.cantor
#print axioms Found.Lind.stage_succ_sub
#print axioms Found.Lind.forth_in
#print axioms Found.Lind.back_in
#print axioms Found.Lind.exA
#print axioms Found.Lind.exB
#print axioms Found.Lind.fM_spec
#print axioms Found.Lind.gM_spec
#print axioms Found.Lind.agree
#print axioms Found.Lind.fst_pairs
#print axioms Found.Lind.snd_pairs
#print axioms Found.Lind.mem_pairs

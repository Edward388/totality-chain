/-
  T153 ((infinity,1)-categories), part 1. found/IC1 — horns in every
  dimension: the face maps of the simplex category, the simplicial identity
  d_i d_(j+1) = d_j d_i (i <= j), horns Lambda^(n+2)_k as compatible families
  of faces, fillers; quasi-categories (inner horns fill) and Kan complexes
  (all horns fill); every Kan complex is a quasi-category, and a
  quasi-category satisfies the dimension-2 condition Inner2 of found/InfCat.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.InfCat

namespace Found

namespace IC

open Simp

/-- gtb b a = (a < b), by recursion on b -/
def gtb : Nat → Nat → Bool
  | 0, _ => false
  | _ + 1, 0 => true
  | b + 1, a + 1 => gtb b a

theorem gtb_t : (b a : Nat) → gtb b a = true → a < b
  | 0, _, h => Bool.noConfusion h
  | b + 1, 0, _ => Nat.succ_pos b
  | b + 1, a + 1, h => Nat.succ_lt_succ (gtb_t b a h)

theorem gtb_f : (b a : Nat) → gtb b a = false → b ≤ a
  | 0, a, _ => Nat.zero_le a
  | _ + 1, 0, h => Bool.noConfusion h
  | b + 1, a + 1, h => Nat.succ_le_succ (gtb_f b a h)

theorem lt_gtb : (b a : Nat) → a < b → gtb b a = true
  | 0, a, h => absurd h (Nat.not_lt_zero a)
  | _ + 1, 0, _ => rfl
  | b + 1, a + 1, h => lt_gtb b a (Nat.lt_of_succ_lt_succ h)

theorem le_gtb : (b a : Nat) → b ≤ a → gtb b a = false
  | 0, _, _ => rfl
  | b + 1, 0, h => absurd h (Nat.not_succ_le_zero b)
  | b + 1, a + 1, h => le_gtb b a (Nat.le_of_succ_le_succ h)

/-- the i-th coface [n] -> [n+1] skips i -/
def sk (i j : Nat) : Nat := cond (gtb i j) j (j + 1)

theorem sk_lt {i j : Nat} (h : j < i) : sk i j = j :=
  congrArg (fun b => cond b j (j + 1)) (lt_gtb i j h)

theorem sk_ge {i j : Nat} (h : i ≤ j) : sk i j = j + 1 :=
  congrArg (fun b => cond b j (j + 1)) (le_gtb i j h)

theorem self_le_sk (i j : Nat) : j ≤ sk i j :=
  match Nat.lt_or_ge j i with
  | .inl h => by rw [sk_lt h]; exact Nat.le_refl j
  | .inr h => by rw [sk_ge h]; exact Nat.le_succ j

theorem sk_le_succ (i j : Nat) : sk i j ≤ j + 1 :=
  match Nat.lt_or_ge j i with
  | .inl h => by rw [sk_lt h]; exact Nat.le_succ j
  | .inr h => by rw [sk_ge h]; exact Nat.le_refl _

theorem sk_mono (i j : Nat) : sk i j ≤ sk i (j + 1) :=
  match Nat.lt_or_ge j i with
  | .inl h => by rw [sk_lt h]; exact Nat.le_trans (Nat.le_succ j) (self_le_sk i (j + 1))
  | .inr h => by rw [sk_ge h, sk_ge (Nat.le_trans h (Nat.le_succ j))]; exact Nat.le_succ _

def face (n i : Nat) : DHom n (n + 1) :=
  ⟨sk i, fun j _ => sk_mono i j, fun j hj => Nat.le_trans (sk_le_succ i j) (Nat.succ_le_succ hj)⟩

/-- the cosimplicial identity -/
theorem sk_sk {i j : Nat} (hij : i ≤ j) (p : Nat) : sk (j + 1) (sk i p) = sk i (sk j p) :=
  match Nat.lt_or_ge p i with
  | .inl h1 => by
    have h2 : p < j := Nat.lt_of_lt_of_le h1 hij
    rw [sk_lt h1, sk_lt (Nat.lt_trans h2 (Nat.lt_succ_self j)), sk_lt h2, sk_lt h1]
  | .inr h1 => match Nat.lt_or_ge p j with
    | .inl h2 => by
      rw [sk_ge h1, sk_lt (Nat.succ_lt_succ h2), sk_lt h2, sk_ge h1]
    | .inr h2 => by
      rw [sk_ge h1, sk_ge (Nat.succ_le_succ h2), sk_ge h2, sk_ge (Nat.le_trans h1 (Nat.le_succ p))]

theorem face_face (n : Nat) {i j : Nat} (hij : i ≤ j) :
    Delta.heq (Delta.comp (a := (n : Nat)) (b := (n + 1 : Nat)) (c := (n + 2 : Nat)) (face n i) (face (n + 1) (j + 1)))
      (Delta.comp (a := (n : Nat)) (b := (n + 1 : Nat)) (c := (n + 2 : Nat)) (face n j) (face (n + 1) i)) :=
  fun p _ => sk_sk hij p

universe w

/-- simplicial sets (simplices in universe w) -/
abbrev SSet := Psh.{0, 0, w} Delta

/-- the face operator d_i : X_(n+1) -> X_n -/
def dd (X : SSet) {n : Nat} (i : Nat) (x : (X.obj (n + 1 : Nat)).car) : (X.obj (n : Nat)).car :=
  X.map (a := (n : Nat)) (b := (n + 1 : Nat)) (face n i) x

/-- the simplicial identity -/
theorem dd_dd (X : SSet) {n i j : Nat} (hij : i ≤ j) (σ : (X.obj (n + 2 : Nat)).car) :
    (X.obj (n : Nat)).eqv (dd X i (dd X (j + 1) σ)) (dd X j (dd X i σ)) :=
  (X.obj (n : Nat)).trans ((X.obj (n : Nat)).symm (X.map_comp (face n i) (face (n + 1) (j + 1)) σ))
    ((X.obj (n : Nat)).trans (X.map_resp σ (face_face n hij)) (X.map_comp (face n j) (face (n + 1) i) σ))

/-- a horn Lambda^(n+2)_k: faces x_i (i <= n+2, i /= k) agreeing on common faces -/
structure Horn (X : SSet) (n k : Nat) where
  x : Nat → (X.obj (n + 1 : Nat)).car
  compat : ∀ i j, i ≤ j → j ≤ n + 1 → i ≠ k → j + 1 ≠ k →
    (X.obj (n : Nat)).eqv (dd X i (x (j + 1))) (dd X j (x i))

/-- σ fills the horn -/
def Fills {X : SSet} {n k : Nat} (h : Horn X n k) (σ : (X.obj (n + 2 : Nat)).car) : Prop :=
  ∀ i, i ≤ n + 2 → i ≠ k → (X.obj (n + 1 : Nat)).eqv (dd X i σ) (h.x i)

/-- the horn of a simplex -/
def hornOf {X : SSet} {n : Nat} (k : Nat) (σ : (X.obj (n + 2 : Nat)).car) : Horn X n k :=
  ⟨fun i => dd X i σ, fun _ _ hij _ _ _ => dd_dd X hij σ⟩

theorem hornOf_fills {X : SSet} {n : Nat} (k : Nat) (σ : (X.obj (n + 2 : Nat)).car) : Fills (hornOf k σ) σ :=
  fun _ _ _ => (X.obj (n + 1 : Nat)).refl _

/-- quasi-categories: inner horns fill -/
def Quasi (X : SSet) : Prop := ∀ n k, 0 < k → k < n + 2 → ∀ h : Horn X n k, ∃ σ, Fills h σ

/-- Kan complexes: all horns fill -/
def Kan (X : SSet) : Prop := ∀ n k, k ≤ n + 2 → ∀ h : Horn X n k, ∃ σ, Fills h σ

theorem kan_quasi {X : SSet} (hK : Kan X) : Quasi X := fun n k _ hk h => hK n k (Nat.le_of_lt hk) h

/-- the dimension-2 inner horn from two composable edges -/
def horn2 {X : SSet} (a b : (X.obj (1 : Nat)).car)
    (e : (X.obj InfCat.n0).eqv (X.map (a := InfCat.n0) (b := InfCat.n1) InfCat.v1 a)
      (X.map (a := InfCat.n0) (b := InfCat.n1) InfCat.v0 b)) : Horn X 0 1 where
  x i := match i with
    | 0 => b
    | 1 => b
    | _ + 2 => a
  compat i j hij hj hi hj1 := match i, j, hij, hj, hi, hj1 with
    | _, 0, _, _, _, hj1 => absurd rfl hj1
    | 0, 1, _, _, _, _ =>
      (X.obj (0 : Nat)).trans (X.map_resp (f := face 0 0) (g := InfCat.v1) a (fun p hp => match p, hp with
          | 0, _ => rfl
          | q + 1, h => absurd h (Nat.not_succ_le_zero q)))
        ((X.obj (0 : Nat)).trans e (X.map_resp (f := InfCat.v0) (g := face 0 1) b (fun p hp => match p, hp with
          | 0, _ => rfl
          | q + 1, h => absurd h (Nat.not_succ_le_zero q))))
    | 1, 1, _, _, hi, _ => absurd rfl hi
    | _ + 2, 1, h, _, _, _ => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero _)
    | _, _ + 2, _, h, _, _ => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero _)

/-- quasi-categories satisfy Inner2 -/
theorem quasi_inner2 {X : SSet} (hQ : Quasi X) : InfCat.Inner2 X := fun a b e =>
  match hQ 0 1 (Nat.succ_pos 0) (Nat.lt_succ_self 1) (horn2 a b e) with
  | ⟨σ, hσ⟩ => ⟨σ,
      (X.obj (1 : Nat)).trans (X.map_resp (f := InfCat.d2) (g := face 1 2) σ (fun p hp => match p, hp with
          | 0, _ => rfl
          | 1, _ => rfl
          | q + 2, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero q)))
        (hσ 2 (Nat.le_refl 2) (fun h => Nat.noConfusion h (fun h' => Nat.noConfusion h'))),
      (X.obj (1 : Nat)).trans (X.map_resp (f := InfCat.d0) (g := face 1 0) σ (fun _ _ => rfl))
        (hσ 0 (Nat.zero_le 2) (fun h => Nat.noConfusion h))⟩

end IC

end Found

#print axioms Found.IC.sk_sk
#print axioms Found.IC.dd_dd
#print axioms Found.IC.hornOf_fills
#print axioms Found.IC.kan_quasi
#print axioms Found.IC.quasi_inner2
#print axioms Found.IC.gtb_t
#print axioms Found.IC.gtb_f
#print axioms Found.IC.lt_gtb
#print axioms Found.IC.le_gtb
#print axioms Found.IC.sk_lt
#print axioms Found.IC.sk_ge
#print axioms Found.IC.self_le_sk
#print axioms Found.IC.sk_le_succ
#print axioms Found.IC.sk_mono
#print axioms Found.IC.face_face

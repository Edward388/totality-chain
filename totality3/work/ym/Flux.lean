/-
  ym/Flux — T45, cycle 90 (Lad1-inst step 1): a flux functional detecting plaquettes over a square.

  Points of Z^d are coordinate lists; coordinates 0 and 1 span the plane of the Wilson loop. For a square (i, j) of
  that plane, φ_{ij}(x, μ) = [μ = 1 ∧ x₁ = j ∧ x₀ ≤ i] (vertical links of row j left of column i+1).
    phi_plaq        for a valid plaquette p = (y, a, b) (a < b):  φ(p's 4 links) is odd  ⟺  a = 0, b = 1, y₀ = i, y₁ = j
  Every plaquette set A with ∂A = W (mod 2) therefore contains, for every square (i, j) with φ(W) odd, a (0,1)-plaquette
  over (i, j) — the projection argument behind "area(W) ≤ |A|" (next cycles).

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.Block2D

namespace Flux

open Degree ZdLinks

def phi (i j : Nat) (l : Lk) : Bool := decide (l.2 = 1 ∧ nthN l.1 1 = j ∧ nthN l.1 0 ≤ i)

theorem shf_c0 : ∀ (y : List Nat) (ν : Nat), ν ≠ 0 → nthN (shf y ν) 0 = nthN y 0
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd rfl h
  | _ :: _, _ + 1, _ => rfl

theorem shf_c1 : ∀ (y : List Nat) (ν : Nat), ν ≠ 1 → nthN (shf y ν) 1 = nthN y 1
  | [], _, _ => rfl
  | _ :: [], 0, _ => rfl
  | _ :: _ :: _, 0, _ => rfl
  | _ :: [], 1, h => absurd rfl h
  | _ :: _ :: _, 1, h => absurd rfl h
  | _ :: [], _ + 2, _ => rfl
  | _ :: _ :: _, _ + 2, _ => rfl

theorem shf0_c0 (y : List Nat) (hy : 0 < y.length) : nthN (shf y 0) 0 = nthN y 0 + 1 := by
  cases y with
  | nil => exact absurd hy (Nat.lt_irrefl 0)
  | cons a y => rfl

def b2n (b : Bool) : Nat := if b = true then 1 else 0

/-- parity of the φ-count of a plaquette -/
def cnt4 (i j : Nat) (p : Pq) : Nat :=
  b2n (phi i j (p.1, p.2.1)) + b2n (phi i j (shf p.1 p.2.1, p.2.2)) + b2n (phi i j (shf p.1 p.2.2, p.2.1))
    + b2n (phi i j (p.1, p.2.2))

theorem phi_dir (i j : Nat) (x : List Nat) (μ : Nat) (h : μ ≠ 1) : phi i j (x, μ) = false :=
  decide_eq_false (fun c => h c.1)

theorem phi_t (i j : Nat) (x : List Nat) (h2 : nthN x 1 = j) (h3 : nthN x 0 ≤ i) : phi i j (x, 1) = true :=
  decide_eq_true ⟨rfl, h2, h3⟩

theorem phi_f2 (i j : Nat) (x : List Nat) (h2 : nthN x 1 ≠ j) : phi i j (x, 1) = false :=
  decide_eq_false (fun c => h2 c.2.1)

theorem phi_f3 (i j : Nat) (x : List Nat) (h3 : ¬ nthN x 0 ≤ i) : phi i j (x, 1) = false :=
  decide_eq_false (fun c => h3 c.2.2)

theorem ne21 (b : Nat) : b + 2 ≠ 1 := fun h => Nat.noConfusion (Nat.succ.inj h)

/-- **φ detects the (0,1)-plaquette over the square (i, j).** -/
theorem phi_plaq (i j : Nat) (y : List Nat) (a b : Nat) (hab : a < b) (hb : b < y.length) :
    StrongZ2.parity (cnt4 i j (y, a, b)) = !(decide (a = 0 ∧ b = 1 ∧ nthN y 0 = i ∧ nthN y 1 = j)) := by
  show StrongZ2.parity (b2n (phi i j (y, a)) + b2n (phi i j (shf y a, b)) + b2n (phi i j (shf y b, a)) + b2n (phi i j (y, b))) = _
  cases a with
  | zero =>
    rw [phi_dir i j y 0 (by decide), phi_dir i j (shf y b) 0 (by decide)]
    cases b with
    | zero => exact absurd hab (Nat.lt_irrefl 0)
    | succ b =>
      cases b with
      | zero =>
        have h0 : 0 < y.length := Nat.lt_trans (Nat.zero_lt_succ 0) hb
        have c1 : nthN (shf y 0) 1 = nthN y 1 := shf_c1 y 0 (by decide)
        have c0 : nthN (shf y 0) 0 = nthN y 0 + 1 := shf0_c0 y h0
        by_cases hj : nthN y 1 = j
        · by_cases hi : nthN y 0 = i
          · rw [phi_f3 i j (shf y 0) (by rw [c0, hi]; exact Nat.not_succ_le_self i), phi_t i j y hj (by rw [hi]; exact Nat.le_refl _),
              decide_eq_true ⟨rfl, rfl, hi, hj⟩]
            rfl
          · cases Nat.lt_or_ge (nthN y 0) i with
            | inl hlt =>
              rw [phi_t i j (shf y 0) (by rw [c1]; exact hj) (by rw [c0]; exact hlt), phi_t i j y hj (Nat.le_of_lt hlt),
                decide_eq_false (fun c => hi c.2.2.1)]
              rfl
            | inr hge =>
              have hgt : i < nthN y 0 := Nat.lt_of_le_of_ne hge (fun e => hi e.symm)
              rw [phi_f3 i j (shf y 0) (by rw [c0]; exact fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hgt (Nat.le_of_succ_le h))),
                phi_f3 i j y (fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hgt h)), decide_eq_false (fun c => hi c.2.2.1)]
              rfl
        · rw [phi_f2 i j (shf y 0) (by rw [c1]; exact hj), phi_f2 i j y hj, decide_eq_false (fun c => hj c.2.2.2)]
          rfl
      | succ b =>
        rw [phi_dir i j (shf y 0) (b + 2) (ne21 _), phi_dir i j y (b + 2) (ne21 _),
          decide_eq_false (fun c => ne21 _ c.2.1)]
        rfl
  | succ a =>
    cases a with
    | zero =>
      -- a = 1, b ≥ 2
      have hb2 : b ≠ 0 ∧ b ≠ 1 := ⟨fun h => by rw [h] at hab; exact Nat.not_succ_le_zero 1 hab,
        fun h => by rw [h] at hab; exact Nat.lt_irrefl 1 hab⟩
      have e : phi i j (shf y b, 1) = phi i j (y, 1) := by
        cases ev : phi i j (y, 1) with
        | true =>
          have c := of_decide_eq_true ev
          exact decide_eq_true ⟨rfl, by rw [shf_c1 y b hb2.2]; exact c.2.1, by rw [shf_c0 y b hb2.1]; exact c.2.2⟩
        | false =>
          exact decide_eq_false (fun c => by
            have : phi i j (y, 1) = true := decide_eq_true ⟨rfl, by rw [← shf_c1 y b hb2.2]; exact c.2.1,
              by rw [← shf_c0 y b hb2.1]; exact c.2.2⟩
            rw [ev] at this; exact Bool.noConfusion this)
      rw [e, phi_dir i j (shf y 1) b hb2.2, phi_dir i j y b hb2.2, decide_eq_false (fun c => Nat.noConfusion c.1)]
      cases phi i j (y, 1) <;> rfl
    | succ a =>
      have hbne : b ≠ 1 := fun h => by rw [h] at hab; exact Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hab)
      rw [phi_dir i j y (a + 2) (ne21 _), phi_dir i j (shf y (a + 2)) b hbne,
        phi_dir i j (shf y b) (a + 2) (ne21 _), phi_dir i j y b hbne, decide_eq_false (fun c => Nat.noConfusion c.1)]
      rfl

end Flux

#print axioms Flux.shf_c1
#print axioms Flux.phi_plaq

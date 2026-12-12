/-
  lib/NormCochain.lean — T46 shared library: normalized simplicial cochains (agent1 SC S4e, Künneth).
  A simplex is degenerate when two neighbouring vertices agree; a cochain is normalized when it vanishes on
  degenerate simplices. Normalized cochains are closed under the coboundary, pull-back, cup and cross product.
    Deg, Normal                       degenerate simplices, normalized cochains
    deg_map                           f maps degenerate simplices to degenerate simplices
    deg_take_drop                     a degenerate simplex has a degenerate front face (p+1 vertices) or back face
    cob_deg, cob_normal               δφ vanishes on degenerate simplices with at most n + 1 vertices
    pull_normal, cup_normal, cross_normal
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CrossProd

namespace LibNormCochain
open DetChain LibRing LibSum SimpCup SimpCob LibSimpCochainMap LibCrossProd

/-- two neighbouring vertices agree. -/
inductive Deg : List Nat → Prop
  | here (x : Nat) (l : List Nat) : Deg (x :: x :: l)
  | cons (x : Nat) {l : List Nat} : Deg l → Deg (x :: l)

theorem deg_map (f : Nat → Nat) : ∀ {σ : List Nat}, Deg σ → Deg (σ.map f)
  | _, Deg.here x l => Deg.here (f x) (l.map f)
  | _, Deg.cons x h => Deg.cons (f x) (deg_map f h)

theorem deg_len : ∀ {σ : List Nat}, Deg σ → 2 ≤ σ.length
  | _, Deg.here _ l => Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le l.length))
  | _, Deg.cons _ h => Nat.le.step (deg_len h)

/-- a degenerate simplex has a degenerate front face with p + 1 vertices or a degenerate back face from vertex p. -/
theorem deg_take_drop : ∀ (p : Nat) {σ : List Nat}, Deg σ → Deg (σ.take (p + 1)) ∨ Deg (σ.drop p)
  | 0, _, h => Or.inr h
  | _ + 1, _, Deg.here x l => Or.inl (Deg.here x _)
  | p + 1, _, Deg.cons x h =>
    match deg_take_drop p h with
    | Or.inl h1 => Or.inl (Deg.cons x h1)
    | Or.inr h2 => Or.inr h2

variable {R : Type} (K : CRing R)

def Normal (φ : List Nat → R) : Prop := ∀ σ, Deg σ → φ σ = K.zero

theorem normal_cons (φ : List Nat → R) (hφ : Normal K φ) (x : Nat) : Normal K (fun τ => φ (x :: τ)) :=
  fun τ h => hφ (x :: τ) (Deg.cons x h)

/-- the coboundary of a normalized cochain vanishes on degenerate simplices with at most n + 1 vertices. -/
theorem cob_deg : ∀ (n : Nat) (φ : List Nat → R), Normal K φ → ∀ {σ : List Nat}, Deg σ → σ.length ≤ n + 1 →
    cob K n φ σ = K.zero
  | 0, _, _, _, h, hl => absurd (Nat.le_trans (deg_len h) hl) (Nat.not_succ_le_self 1)
  | m + 1, φ, hφ, _, Deg.here x l, _ => by
    show sum (toSemi K) (fun i => K.mul (sg K i) (φ (del (x :: x :: l) i))) (rng (m + 1 + 1)) = K.zero
    rw [sum_shift K _ (m + 1), sum_shift K _ m]
    have h3 : sum (toSemi K) (fun j => K.mul (sg K (j + 1 + 1)) (φ (del (x :: x :: l) (j + 1 + 1)))) (rng m)
        = sum (toSemi K) (fun _ => K.zero) (rng m) :=
      sum_ext (toSemi K) _ _ (fun j => by
        show K.mul (sg K (j + 1 + 1)) (φ (x :: x :: del l j)) = K.zero
        rw [hφ _ (Deg.here x _)]; lib_ring) _
    rw [h3, show sum (toSemi K) (fun _ => K.zero) (rng m) = K.zero from sum_zero (toSemi K) _]
    show K.add (K.mul K.one (φ (x :: l))) (K.add (K.mul (K.neg K.one) (φ (x :: l))) K.zero) = K.zero
    lib_ring
  | m + 1, φ, hφ, _, Deg.cons x (l := l) h, hl => by
    show sum (toSemi K) (fun i => K.mul (sg K i) (φ (del (x :: l) i))) (rng (m + 1 + 1)) = K.zero
    rw [sum_shift K _ (m + 1)]
    have ih : cob K m (fun τ => φ (x :: τ)) l = K.zero :=
      cob_deg m (fun τ => φ (x :: τ)) (normal_cons K φ hφ x) h (Nat.le_of_succ_le_succ hl)
    have h2 : sum (toSemi K) (fun j => K.mul (sg K (j + 1)) (φ (del (x :: l) (j + 1)))) (rng (m + 1))
        = K.neg (cob K m (fun τ => φ (x :: τ)) l) := by
      show sum (toSemi K) (fun j => K.mul (K.neg (sg K j)) (φ (x :: del l j))) (rng (m + 1))
        = K.neg (sum (toSemi K) (fun j => K.mul (sg K j) (φ (x :: del l j))) (rng (m + 1)))
      rw [sum_neg' K]
    show K.add (K.mul K.one (φ l)) _ = K.zero
    rw [h2, ih, hφ l h]
    lib_ring
where
  sum_neg' (K : CRing R) {f : Nat → R} : ∀ (l : List Nat),
      sum (toSemi K) (fun j => K.mul (K.neg (sg K j)) (f j)) l = K.neg (sum (toSemi K) (fun j => K.mul (sg K j) (f j)) l)
    | [] => by show K.zero = K.neg K.zero; lib_ring
    | j :: l => by
      show K.add (K.mul (K.neg (sg K j)) (f j)) (sum (toSemi K) (fun j => K.mul (K.neg (sg K j)) (f j)) l)
        = K.neg (K.add (K.mul (sg K j) (f j)) (sum (toSemi K) (fun j => K.mul (sg K j) (f j)) l))
      rw [sum_neg' K l]; lib_ring

theorem pull_normal (f : Nat → Nat) (φ : List Nat → R) (hφ : Normal K φ) : Normal K (pull f φ) :=
  fun σ h => hφ (σ.map f) (deg_map f h)

theorem cup_normal (p : Nat) (φ ψ : List Nat → R) (hφ : Normal K φ) (hψ : Normal K ψ) : Normal K (cup K p φ ψ) :=
  fun σ h => by
    show K.mul (φ (σ.take (p + 1))) (ψ (σ.drop p)) = K.zero
    exact match deg_take_drop p h with
    | Or.inl h1 => by rw [hφ _ h1]; lib_ring
    | Or.inr h2 => by rw [hψ _ h2]; lib_ring

theorem cross_normal (p1 p2 : Nat → Nat) (p : Nat) (φ ψ : List Nat → R) (hφ : Normal K φ) (hψ : Normal K ψ) :
    Normal K (cross K p1 p2 p φ ψ) :=
  cup_normal K p _ _ (pull_normal K p1 φ hφ) (pull_normal K p2 ψ hψ)

end LibNormCochain

#print axioms LibNormCochain.deg_map
#print axioms LibNormCochain.deg_take_drop
#print axioms LibNormCochain.cob_deg
#print axioms LibNormCochain.pull_normal
#print axioms LibNormCochain.cup_normal
#print axioms LibNormCochain.cross_normal

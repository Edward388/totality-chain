/-
  lib/TPoly.lean — T46 shared library, cycle 734 (G629, G630): truncated polynomial ring R[x]/(x^{N+1}) (without funext).

    TP N           R (N = 0),  R × TP (N−1)  (a + x·A)
    coeff, build   coefficient sequence ↔ element;  coeff_build (k ≤ N), build_coeff, build_ext (equal for k ≤ N ⇒ equal)
    tpR N          CRing (TP N): addition entrywise, product = convolution of coefficients (up to N)
  Lean 4 core only, no axioms.
-/
import lib.CvAlg

namespace LibTPoly
open DetChain LibRing LibNewton LibCvAlg

variable {R : Type} (K : CRing R)

def TP (R : Type) : Nat → Type
  | 0 => R
  | N + 1 => R × TP R N

def coeff : (N : Nat) → TP R N → Nat → R
  | 0, a => dl K a
  | N + 1, A => fun k => match k with
    | 0 => A.1
    | k + 1 => coeff N A.2 k

def build : (N : Nat) → (Nat → R) → TP R N
  | 0, f => f 0
  | N + 1, f => (f 0, build N (fun k => f (k + 1)))

theorem coeff_build : ∀ (N : Nat) (f : Nat → R) (k : Nat), k ≤ N → coeff K N (build N f) k = f k
  | 0, f, k, h => by rw [Nat.le_antisymm h (Nat.zero_le k)]; rfl
  | N + 1, f, 0, _ => rfl
  | N + 1, f, k + 1, h => coeff_build N (fun k => f (k + 1)) k (Nat.le_of_succ_le_succ h)

theorem build_coeff : ∀ (N : Nat) (A : TP R N), build N (coeff K N A) = A
  | 0, _ => rfl
  | N + 1, A => by
    show (A.1, build N (fun k => coeff K N A.2 k)) = A
    rw [show (fun k => coeff K N A.2 k) = coeff K N A.2 from rfl, build_coeff N A.2]
    rfl

theorem build_ext : ∀ (N : Nat) (f g : Nat → R), (∀ k, k ≤ N → f k = g k) → build N f = build N g
  | 0, f, g, h => by show f 0 = g 0; exact h 0 (Nat.le_refl 0)
  | N + 1, f, g, h => by
    show (f 0, build N (fun k => f (k + 1))) = (g 0, build N (fun k => g (k + 1)))
    rw [h 0 (Nat.zero_le _), build_ext N _ _ (fun k hk => h (k + 1) (Nat.succ_le_succ hk))]

/-- An element is determined by its coefficients. -/
theorem tp_ext (N : Nat) (A B : TP R N) (h : ∀ k, k ≤ N → coeff K N A k = coeff K N B k) : A = B := by
  rw [← build_coeff K N A, ← build_coeff K N B]; exact build_ext N _ _ h

/-- Convolution with k ≤ N is unchanged by passing through build. -/
theorem cv_build_l (N : Nat) (f g : Nat → R) (k : Nat) (hk : k ≤ N) :
    cv K (coeff K N (build N f)) g k = cv K f g k :=
  LibTraceDet.cv_congr_le K k _ _ _ _ (fun i hi => coeff_build K N f i (Nat.le_trans hi hk)) (fun _ _ => rfl)

theorem cv_build_r (N : Nat) (f g : Nat → R) (k : Nat) (hk : k ≤ N) :
    cv K f (coeff K N (build N g)) k = cv K f g k :=
  LibTraceDet.cv_congr_le K k _ _ _ _ (fun _ _ => rfl) (fun i hi => coeff_build K N g i (Nat.le_trans hi hk))

/-- **Truncated polynomial ring.** -/
def tpR (N : Nat) : CRing (TP R N) where
  add A B := build N (fun k => K.add (coeff K N A k) (coeff K N B k))
  mul A B := build N (fun k => cv K (coeff K N A) (coeff K N B) k)
  neg A := build N (fun k => K.neg (coeff K N A k))
  zero := build N (fun _ => K.zero)
  one := build N (dl K K.one)
  add_assoc A B C := build_ext N _ _ (fun k hk => by
    rw [coeff_build K N _ k hk, coeff_build K N _ k hk]; exact K.add_assoc _ _ _)
  add_comm A B := build_ext N _ _ (fun k _ => K.add_comm _ _)
  zero_add A := by
    refine Eq.trans (build_ext N _ (coeff K N A) (fun k hk => by rw [coeff_build K N _ k hk]; exact K.zero_add _)) (build_coeff K N A)
  add_neg A := build_ext N _ _ (fun k hk => by rw [coeff_build K N _ k hk]; exact K.add_neg _)
  mul_assoc A B C := build_ext N _ _ (fun k hk => by
    show cv K (coeff K N (build N (fun k => cv K (coeff K N A) (coeff K N B) k))) (coeff K N C) k
      = cv K (coeff K N A) (coeff K N (build N (fun k => cv K (coeff K N B) (coeff K N C) k))) k
    rw [cv_build_l K N _ _ k hk, cv_build_r K N _ _ k hk]
    exact cv_assoc K k _ _ _)
  mul_comm A B := build_ext N _ _ (fun k _ => cv_comm K k _ _)
  one_mul A := by
    refine Eq.trans (build_ext N _ (coeff K N A) (fun k hk => ?_)) (build_coeff K N A)
    show cv K (coeff K N (build N (dl K K.one))) (coeff K N A) k = coeff K N A k
    rw [cv_build_l K N _ _ k hk, cv_comm, cv_dl_r]; generalize coeff K N A k = a; lib_ring
  distrib A B C := build_ext N _ _ (fun k hk => by
    show cv K (coeff K N A) (coeff K N (build N (fun k => K.add (coeff K N B k) (coeff K N C k)))) k
      = K.add (coeff K N (build N (fun k => cv K (coeff K N A) (coeff K N B) k)) k) (coeff K N (build N (fun k => cv K (coeff K N A) (coeff K N C) k)) k)
    rw [cv_build_r K N _ _ k hk, coeff_build K N _ k hk, coeff_build K N _ k hk]
    exact cv_add_r K k _ _ _)

theorem coeff_add (N : Nat) (A B : TP R N) (k : Nat) (hk : k ≤ N) :
    coeff K N ((tpR K N).add A B) k = K.add (coeff K N A k) (coeff K N B k) := coeff_build K N _ k hk
theorem coeff_mul (N : Nat) (A B : TP R N) (k : Nat) (hk : k ≤ N) :
    coeff K N ((tpR K N).mul A B) k = cv K (coeff K N A) (coeff K N B) k := coeff_build K N _ k hk

end LibTPoly

#print axioms LibTPoly.coeff_build
#print axioms LibTPoly.tp_ext
#print axioms LibTPoly.tpR

#print axioms LibTPoly.build_coeff
#print axioms LibTPoly.build_ext
#print axioms LibTPoly.cv_build_l
#print axioms LibTPoly.cv_build_r
#print axioms LibTPoly.coeff_add
#print axioms LibTPoly.coeff_mul

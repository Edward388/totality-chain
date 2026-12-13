/-
  ns/LsumPerm.lean — T37 goal NS-CN1c-8c1 (ii) (reindexing sums over modes): the right fold lsumK of ns/FlatV is
  unchanged under a permutation of the list of modes, and double sums over two lists can be swapped. These are the
  bookkeeping steps for the energy orthogonality Σ_k Re⟨nonlin R s k, s_k⟩ = 0 (pairing the triads (p, q, k)).
    lsum_perm    a.Perm b ⇒ lsumK f a = lsumK f b
    lsum_add     Σ (f + g) = Σ f + Σ g
    lsum_swap    Σ_{p ∈ P} Σ_{q ∈ Q} f p q = Σ_{q ∈ Q} Σ_{p ∈ P} f p q
  Lean 4 core plus ns/FlatV. Proofs by hand.
-/
import ns.FlatV

namespace LsumPerm
open LibRat LibRing GalerkinQ FlatV

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **Permutation invariance.** -/
theorem lsum_perm (f : K3 → Q) {a b : List K3} (h : a.Perm b) : lsumK f a = lsumK f b := by
  induction h with
  | nil => rfl
  | cons x _ ih =>
    show A (f x) (lsumK f _) = A (f x) (lsumK f _)
    rw [ih]
  | swap x y l =>
    show A (f y) (A (f x) (lsumK f l)) = A (f x) (A (f y) (lsumK f l))
    lib_ring
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem lsum_add (f g : K3 → Q) : ∀ l : List K3, lsumK (fun k => A (f k) (g k)) l = A (lsumK f l) (lsumK g l)
  | [] => by
    show ratR.zero = A ratR.zero ratR.zero
    lib_ring
  | k :: l => by
    show A (A (f k) (g k)) (lsumK (fun k => A (f k) (g k)) l) = A (A (f k) (lsumK f l)) (A (g k) (lsumK g l))
    rw [lsum_add f g l]
    lib_ring

theorem lsum_zero : ∀ l : List K3, lsumK (fun _ => ratR.zero) l = ratR.zero
  | [] => rfl
  | _ :: l => by
    show A ratR.zero (lsumK (fun _ => ratR.zero) l) = ratR.zero
    rw [lsum_zero l]
    lib_ring

/-- **Swapping a double sum.** -/
theorem lsum_swap (f : K3 → K3 → Q) : ∀ P Q : List K3,
    lsumK (fun p => lsumK (fun q => f p q) Q) P = lsumK (fun q => lsumK (fun p => f p q) P) Q
  | [], Q => by
    show ratR.zero = lsumK (fun q => ratR.zero) Q
    rw [lsum_zero Q]
  | p :: P, Q => by
    show A (lsumK (fun q => f p q) Q) (lsumK (fun p => lsumK (fun q => f p q) Q) P)
      = lsumK (fun q => A (f p q) (lsumK (fun p => f p q) P)) Q
    rw [lsum_swap f P Q, lsum_add]

end LsumPerm

#print axioms LsumPerm.lsum_perm
#print axioms LsumPerm.lsum_add
#print axioms LsumPerm.lsum_zero
#print axioms LsumPerm.lsum_swap

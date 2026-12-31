/-
  lib/PsumRange.lean — T46 shared library: power sums between the extreme entries.

    psum_rep     p_k(c, …, c (n times)) = n·c^k
    psum_range   0 ≤ m ≤ x_i ≤ M:  n·m^k ≤ p_k ≤ n·M^k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SymMinBound
import lib.PsumBasic

namespace LibPsumRange
open DetChain LibRing LibNewton YMChain LibSymMono LibSymMaxBound LibSymMinBound LibPsumBasic

variable {R : Type} (K : CRing R) (O : ORing K)

theorem psum_rep (c : R) (k : Nat) : ∀ n, psum K (List.replicate n c) k = K.mul (castN K n) (pw K c k)
  | 0 => by show K.zero = K.mul K.zero _; lib_ring
  | n + 1 => by
    show K.add (pw K c k) (psum K (List.replicate n c) k) = K.mul (K.add K.one (castN K n)) (pw K c k)
    rw [psum_rep c k n]; lib_ring

theorem psum_range (m M : R) (hm : O.le K.zero m) (l : List R) (h : ∀ x, List.Mem x l → O.le m x ∧ O.le x M) (k : Nat) :
    O.le (K.mul (castN K l.length) (pw K m k)) (psum K l k) ∧ O.le (psum K l k) (K.mul (castN K l.length) (pw K M k)) := by
  refine ⟨?_, ?_⟩
  · rw [← psum_rep]; exact psum_mono K O k _ l (rep_LeL K O m hm l (fun x hx => (h x hx).1))
  · rw [← psum_rep]
    exact psum_mono K O k l _ (LeL_rep K O M l (fun x hx => ⟨O.le_trans _ _ _ hm (h x hx).1, (h x hx).2⟩))

end LibPsumRange

#print axioms LibPsumRange.psum_range

#print axioms LibPsumRange.psum_rep

/-
  lib/PtArtinSchreier.lean — T46 shared library: Artin–Schreier polynomials x^p − x − c in characteristic p.
  Over a ring of characteristic p without zero divisors (1 ≠ 0):
    asP c           x^p − x − c
    evP_asP         (x^p − x − c)(a) = a^p − a − c
    as_shift        a root ⇒ a + i a root for every i
    asl a n         [a + castN (n − 1), …, a + castN 0]
    as_split        a root ⇒ x^p − x − c = Π_{i<p} (x − (a + i))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FixCountQ

namespace LibPtArtinSchreier
open DetChain LibRing LibPoly LibPolyCRing LibPolyEv LibPtRoots LibPtMonicProd LibCastNChar LibPtXpX

variable {R : Type} [DecidableEq R] (K : CRing R)

/-- x^p − x − c. -/
def asP (p : Nat) (c : R) : Pt K := (polyR K).add (Cp K (K.neg c)) (xpx K p)

theorem evP_asP (p : Nat) (c a : R) : evP K a (asP K p c) = K.add (K.add (pw K a p) (K.neg a)) (K.neg c) := by
  show evP K a ((polyR K).add _ _) = _
  rw [evP_add, evP_C, evP_xpx]; generalize pw K a p = u; lib_ring

/-- [a + castN (n − 1), …, a + castN 0]. -/
def asl (a : R) : Nat → List R
  | 0 => []
  | n + 1 => K.add a (castN K n) :: asl a n

omit [DecidableEq R] in
theorem len_asl (a : R) : ∀ n, (asl K a n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (len_asl a n)

omit [DecidableEq R] in
theorem mem_asl (a : R) : ∀ (n : Nat) (b : R), b ∈ asl K a n → ∃ i, i < n ∧ b = K.add a (castN K i)
  | 0, _, h => nomatch h
  | n + 1, b, h => by
    cases h with
    | head => exact ⟨n, Nat.lt_succ_self n, rfl⟩
    | tail _ h' =>
      obtain ⟨i, hi, e⟩ := mem_asl a n b h'
      exact ⟨i, Nat.lt_succ_of_lt hi, e⟩

variable (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

include hp hc in
/-- **Shift of roots:** a root ⇒ a + i is a root. -/
theorem as_shift (c a : R) (h : evP K a (asP K (k + 1) c) = K.zero) (i : Nat) :
    evP K (K.add a (castN K i)) (asP K (k + 1) c) = K.zero := by
  rw [evP_asP] at h; rw [evP_asP, LibFrob.frob_add K k hp hc, LibFrobCastZ.castN_frob K k hp hc i, ← h]
  generalize pw K a (k + 1) = u; generalize castN K i = v; lib_ring

omit [DecidableEq R] in
include hp hc in
theorem dist_asl (h10 : K.one ≠ K.zero) (a : R) : ∀ n, n ≤ k + 1 → Dist (asl K a n)
  | 0, _ => trivial
  | n + 1, hn => by
    refine ⟨fun b hb => ?_, dist_asl h10 a n (Nat.le_of_succ_le hn)⟩
    obtain ⟨i, hi, e⟩ := mem_asl K a n b hb
    obtain ⟨d, hd⟩ := Nat.le.dest hi
    rw [e]
    have hn' : n = i + (d + 1) := by rw [← hd]; lib_nat
    intro heq
    apply castN_inj K k hc hp h10 i d (by rw [← hn']; exact hn)
    have : castN K i = K.add (K.neg a) (K.add a (castN K i)) := by generalize castN K i = u; lib_ring
    rw [this, heq, hn']; generalize castN K (i + (d + 1)) = u; lib_ring

include hp hc in
/-- **Artin–Schreier splitting:** one root a gives x^p − x − c = Π_{i<p} (x − (a + i)). -/
theorem as_split (hK : NoZD K) (h10 : K.one ≠ K.zero) (c a : R) (h : evP K a (asP K (k + 1) c) = K.zero) :
    asP K (k + 1) c = prodLin K (asl K a (k + 1)) := by
  obtain ⟨k', hk⟩ := p_ge_two K k hc h10
  have hmon : Monic K (k + 1) (asP K (k + 1) c) := by
    rw [hk]; exact LibPtCompMonic.monic_add_const K (k' + 1) (K.neg c) _ (monic_xpx K h10 k')
  exact LibPtSplit.split_monic K hK h10 (k + 1) _ hmon (asl K a (k + 1))
    (dist_asl K k hp hc h10 a (k + 1) (Nat.le_refl _)) (len_asl K a (k + 1))
    (fun b hb => by
      obtain ⟨i, _, e⟩ := mem_asl K a (k + 1) b hb
      rw [e]; exact as_shift K k hp hc c a h i)

end LibPtArtinSchreier

#print axioms LibPtArtinSchreier.evP_asP
#print axioms LibPtArtinSchreier.len_asl
#print axioms LibPtArtinSchreier.mem_asl
#print axioms LibPtArtinSchreier.as_shift
#print axioms LibPtArtinSchreier.dist_asl
#print axioms LibPtArtinSchreier.as_split

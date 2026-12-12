/-
  lib/WilsonRing.lean — T46 shared library: Wilson's theorem inside a ring R of characteristic p without zero
  divisors (1 ≠ 0), from the splitting of x^(p−1) − 1.
    fpl1 n         [castN n, …, castN 1]
    dist_fpl1      n < p ⇒ distinct entries
    xm1_split      x^(p−1) − 1 = Π_{0<i<p} (x − i)
    evP0_prodLin   (Π (x − a))(0) = (−1)^|l| Π a
    wilson         1 · 2 ⋯ (p − 1) = −1 in R
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FermatRing

namespace LibWilsonRing
open DetChain LibRing LibPoly LibSylvRes LibPolyCRing LibPolyEv LibPtRoots LibPtFactor LibPtMonicProd LibPtDivMonic
  LibCastNChar LibPtXpX LibPtFrobRoot

variable {R : Type} [DecidableEq R] (K : CRing R)

/-- [castN n, …, castN 1]. -/
def fpl1 : Nat → List R
  | 0 => []
  | n + 1 => castN K (n + 1) :: fpl1 n

omit [DecidableEq R] in
theorem len_fpl1 : ∀ n, (fpl1 K n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (len_fpl1 n)

omit [DecidableEq R] in
theorem mem_fpl1 : ∀ (n : Nat) (b : R), b ∈ fpl1 K n → ∃ i, 0 < i ∧ i ≤ n ∧ b = castN K i
  | 0, _, h => nomatch h
  | n + 1, b, h => by
    cases h with
    | head => exact ⟨n + 1, Nat.zero_lt_succ n, Nat.le_refl _, rfl⟩
    | tail _ h' =>
      obtain ⟨i, h0, hi, e⟩ := mem_fpl1 n b h'
      exact ⟨i, h0, Nat.le_succ_of_le hi, e⟩

/-- the product of a list -/
def prodL : List R → R
  | [] => K.one
  | a :: l => K.mul a (prodL l)

/-- x^n − 1. -/
def xm1 (n : Nat) : Pt K := (polyR K).add (pw (polyR K) (Xp K) n) ((polyR K).neg (polyR K).one)

theorem monic_xm1 (h10 : K.one ≠ K.zero) (n : Nat) : Monic K (n + 1) (xm1 K (n + 1)) := by
  have hm := monic_pwX K h10 (n + 1)
  have h1 : ∀ j, cf K (polyR K).one.1 (j + 1) = K.zero := fun j => by
    rw [show (polyR K).one = emb K [K.one] from rfl, val_emb]; rfl
  refine ⟨?_, fun j hj => ?_⟩
  · show cf K ((polyR K).add _ _).1 (n + 1) = K.one
    rw [cf_addT, cf_negT, hm.1, h1]; lib_ring
  · show cf K ((polyR K).add _ _).1 j = K.zero
    obtain ⟨j', hj'⟩ : ∃ j', j = j' + 1 := match j, hj with
      | j' + 1, _ => ⟨j', rfl⟩
    rw [cf_addT, cf_negT, hm.2 j hj, hj', h1]; lib_ring

theorem evP_xm1 (n : Nat) (a : R) : evP K a (xm1 K n) = K.add (pw K a n) (K.neg K.one) := by
  show evP K a ((polyR K).add _ _) = _
  rw [evP_add, evP_neg, evP_pwX, evP_one]

theorem evP0_prodLin : ∀ l : List R, evP K K.zero (prodLin K l) = K.mul (pw K (K.neg K.one) l.length) (prodL K l)
  | [] => by rw [show prodLin K ([] : List R) = (polyR K).one from rfl, evP_one]; show K.one = K.mul K.one K.one; lib_ring
  | a :: l => by
    show evP K K.zero ((polyR K).mul (linT K a) (prodLin K l)) =
      K.mul (K.mul (pw K (K.neg K.one) l.length) (K.neg K.one)) (K.mul a (prodL K l))
    rw [evP_mul, evP0_prodLin l]
    show K.mul (evP K K.zero ((polyR K).add (Xp K) ((polyR K).neg (Cp K a)))) _ = _
    rw [evP_add, evP_neg, evP_X, evP_C]
    generalize pw K (K.neg K.one) l.length = u; generalize prodL K l = v; lib_ring

variable (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

omit [DecidableEq R] in
include hp hc in
theorem dist_fpl1 (h10 : K.one ≠ K.zero) : ∀ n, n < k + 1 → Dist (fpl1 K n)
  | 0, _ => trivial
  | n + 1, hn => by
    refine ⟨fun b hb => ?_, dist_fpl1 h10 n (Nat.lt_of_succ_lt hn)⟩
    obtain ⟨i, _, hi, e⟩ := mem_fpl1 K n b hb
    obtain ⟨d, hd⟩ := Nat.le.dest hi
    rw [e]
    have hn' : n + 1 = i + (d + 1) := by rw [← hd]; lib_nat
    rw [hn']
    exact castN_inj K k hc hp h10 i d (by rw [← hn']; exact hn)

include hp hc in
/-- **x^(p−1) − 1 = Π_{0<i<p} (x − i).** -/
theorem xm1_split (hK : NoZD K) (h10 : K.one ≠ K.zero) : xm1 K k = prodLin K (fpl1 K k) := by
  obtain ⟨k', hk⟩ := p_ge_two K k hc h10
  have hmon : Monic K k (xm1 K k) := by rw [hk]; exact monic_xm1 K h10 k'
  exact LibPtSplit.split_monic K hK h10 k (xm1 K k) hmon (fpl1 K k)
    (dist_fpl1 K k hp hc h10 k (Nat.lt_succ_self k)) (len_fpl1 K k)
    (fun a ha => by
      obtain ⟨i, h0, hi, e⟩ := mem_fpl1 K k a ha
      rw [e, evP_xm1, LibFermatRing.fermat_castN K k hp hc hK h10 i h0 (Nat.lt_succ_of_le hi)]; lib_ring)

include hp hc in
/-- **Wilson's theorem:** (p − 1)! = −1 in a ring of characteristic p without zero divisors. -/
theorem wilson (hK : NoZD K) (h10 : K.one ≠ K.zero) : prodL K (fpl1 K k) = K.neg K.one := by
  obtain ⟨k', hk⟩ := p_ge_two K k hc h10
  have e := congrArg (evP K K.zero) (xm1_split K k hp hc hK h10)
  rw [evP_xm1, evP0_prodLin, len_fpl1, LibFermatRing.neg_one_pw K k hp hc hK h10] at e
  have h0 : pw K K.zero k = K.zero := by
    rw [hk]; show K.mul (pw K K.zero k') K.zero = K.zero; generalize pw K K.zero k' = u; lib_ring
  rw [h0] at e
  have : prodL K (fpl1 K k) = K.mul K.one (prodL K (fpl1 K k)) := by lib_ring
  rw [this, ← e]; lib_ring

end LibWilsonRing

#print axioms LibWilsonRing.len_fpl1
#print axioms LibWilsonRing.mem_fpl1
#print axioms LibWilsonRing.monic_xm1
#print axioms LibWilsonRing.evP_xm1
#print axioms LibWilsonRing.evP0_prodLin
#print axioms LibWilsonRing.dist_fpl1
#print axioms LibWilsonRing.xm1_split
#print axioms LibWilsonRing.wilson

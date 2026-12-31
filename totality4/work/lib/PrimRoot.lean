/-
  lib/PrimRoot.lean — T46 shared library, cycle 85: primitive roots — the multiplicative group of a finite field is cyclic.

  Integral domain K (decidable equality, 1 ≠ 0), a duplicate-free list U of all nonzero elements (|U| = N), and Fermat x^N = 1 (x ∈ U) give
    max_ord          an element a of maximal order (order M) lies in U
    all_dvd          the order of every x ∈ U divides M (OrdLift.ord_lift and maximality)
    prim_root        ∃ g ∈ U, IsOrd g N          — primitive root
  (x^M − 1 has N roots so N ≤ M (Poly.roots_lt), and M ∣ N, so M = N.)
  𝔽_p is LibMod.znR; a general finite field is the els data of FFSum with 0 removed (agent3 LANGLANDS "needs cyclicity of 𝔽_p^×",
  agent1 FinCyclo "primitive root g and g^((q−1)/N)").

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.OrdLift
import lib.EulerCrit

namespace LibPrimRoot
open DetChain LibRing LibSum LibOrd LibOrdLift LibPoly

variable {R : Type} [DecidableEq R] (K : CRing R)

theorem pw_eq (a : R) : ∀ n, LibSemi.pw (toSemi K) a n = LibRing.pw K a n
  | 0 => rfl
  | n + 1 => by
    show (toSemi K).mul (LibSemi.pw (toSemi K) a n) a = K.mul (LibRing.pw K a n) a
    rw [pw_eq a n]; rfl

/-- Coefficient list of x^M − 1 (M = M' + 1). -/
def xm1 (M' : Nat) : List R := K.neg K.one :: LibEulerCrit.monoP K M'

theorem ev_xm1 (M' : Nat) (x : R) : ev K (xm1 K M') x = K.add (LibRing.pw K x (M' + 1)) (K.neg K.one) := by
  show K.add (K.neg K.one) (K.mul x (ev K (LibEulerCrit.monoP K M') x)) = _
  rw [LibEulerCrit.ev_monoP]
  show _ = K.add (K.mul (LibRing.pw K x M') x) (K.neg K.one)
  lib_ring

theorem allZ_last : ∀ (l : List R) (a : R), AllZ K (l ++ [a]) → a = K.zero
  | [], a, h => h.1
  | _ :: l, a, h => allZ_last l a h.2

theorem not_allZ_xm1 (h10 : K.one ≠ K.zero) (M' : Nat) : ¬ AllZ K (xm1 K M') := fun h =>
  h10 (allZ_last K (LibEulerCrit.zeros K M') K.one h.2)

theorem len_xm1 (M' : Nat) : (xm1 K M').length = M' + 2 := by
  show (LibEulerCrit.monoP K M').length + 1 = M' + 2
  rw [LibEulerCrit.len_monoP]

variable (hK : NoZD K) (h10 : K.one ≠ K.zero) (U : List R) (hU : Dist U)
  (hall : ∀ x, x ≠ K.zero → x ∈ U)
  (hfer : ∀ x, x ∈ U → LibRing.pw K x U.length = K.one)

include hall h10 in
theorem one_mem : K.one ∈ U := hall _ h10

include hall h10 in
theorem len_pos : 0 < U.length := by
  cases h : U with
  | nil => have := one_mem K h10 U hall; rw [h] at this; exact absurd this (List.not_mem_nil)
  | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)

include hfer hall h10 in
theorem ord_of_mem {x : R} (hx : x ∈ U) : ∃ n, IsOrd (toSemi K) x n :=
  ord_exists (toSemi K) (len_pos K h10 U hall) (by rw [pw_eq]; exact hfer x hx)

include hfer hall h10 in
/-- **Element of maximal order.** -/
theorem max_ord : ∀ l : List R, (∀ x, x ∈ l → x ∈ U) →
    ∃ a M, a ∈ U ∧ IsOrd (toSemi K) a M ∧ ∀ x, x ∈ l → ∀ n, IsOrd (toSemi K) x n → n ≤ M
  | [], _ => ⟨K.one, 1, one_mem K h10 U hall,
      ⟨Nat.lt_succ_self 0, by show K.mul K.one K.one = K.one; lib_ring,
        fun j hj hj1 => absurd (Nat.lt_of_lt_of_le hj (Nat.le_of_lt_succ hj1)) (Nat.lt_irrefl 0)⟩,
      fun _ hx => absurd hx List.not_mem_nil⟩
  | y :: l, hl => by
    obtain ⟨a, M, haU, ha, hmax⟩ := max_ord l (fun x hx => hl x (List.Mem.tail _ hx))
    have hyU := hl y (List.Mem.head _)
    obtain ⟨n, hn⟩ := ord_of_mem K h10 U hall hfer hyU
    cases Nat.lt_or_ge M n with
    | inl hlt =>
      refine ⟨y, n, hyU, hn, fun x hx n' hn' => ?_⟩
      cases hx with
      | head => exact Nat.le_of_eq (ord_unique (toSemi K) hn' hn)
      | tail _ hx => exact Nat.le_of_lt (Nat.lt_of_le_of_lt (hmax x hx n' hn') hlt)
    | inr hge =>
      refine ⟨a, M, haU, ha, fun x hx n' hn' => ?_⟩
      cases hx with
      | head => rw [ord_unique (toSemi K) hn' hn]; exact hge
      | tail _ hx => exact hmax x hx n' hn'

theorem ne_zero_of_ord {c : R} {L : Nat} (h : IsOrd (toSemi K) c L) (h10 : K.one ≠ K.zero) : c ≠ K.zero := by
  intro hc
  have e := h.2.1
  rw [pw_eq, hc] at e
  cases L with
  | zero => exact absurd h.1 (Nat.lt_irrefl 0)
  | succ L =>
    have e' : K.mul (LibRing.pw K K.zero L) K.zero = K.one := e
    exact h10 (by rw [← e']; lib_ring)

include hfer hall h10 hU hK in
/-- **Primitive root.** -/
theorem prim_root : ∃ g, g ∈ U ∧ IsOrd (toSemi K) g U.length := by
  obtain ⟨a, M, haU, ha, hmax⟩ := max_ord K h10 U hall hfer U (fun _ h => h)
  -- the order of every element divides M
  have hdiv : ∀ x, x ∈ U → LibRing.pw K x M = K.one := by
    intro x hx
    obtain ⟨n, hn⟩ := ord_of_mem K h10 U hall hfer hx
    cases LibPrimePow.dvd_dec n M hn.1 with
    | inl hd => rw [← pw_eq]; exact (ord_dvd (toSemi K) hn M).2 hd
    | inr hd =>
      obtain ⟨c, L, hc, hL⟩ := ord_lift (toSemi K) ha hn hd
      have hcU := hall c (ne_zero_of_ord K hc h10)
      exact absurd (hmax c hcU L hc) (fun hle => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hL hle))
  -- N ≤ M: U consists of roots of x^M − 1
  cases hM : M with
  | zero => rw [hM] at ha; exact absurd ha.1 (Nat.lt_irrefl 0)
  | succ M' =>
    rw [hM] at hdiv ha
    have hroots : ∀ x, x ∈ U → ev K (xm1 K M') x = K.zero := by
      intro x hx; rw [ev_xm1, hdiv x hx]; lib_ring
    have hlt := roots_lt K hK (xm1 K M') U (not_allZ_xm1 K h10 M') hU hroots
    rw [len_xm1] at hlt
    have hle : U.length ≤ M' + 1 := Nat.le_of_lt_succ hlt
    have hdvd : M' + 1 ∣ U.length := (ord_dvd (toSemi K) ha _).1 (by rw [pw_eq]; exact hfer a haU)
    have hge := le_of_dvd' (len_pos K h10 U hall) hdvd
    have heq : M' + 1 = U.length := Nat.le_antisymm hge hle
    exact ⟨a, haU, heq ▸ ha⟩

end LibPrimRoot

#print axioms LibPrimRoot.max_ord
#print axioms LibPrimRoot.prim_root

#print axioms LibPrimRoot.pw_eq
#print axioms LibPrimRoot.ev_xm1
#print axioms LibPrimRoot.allZ_last
#print axioms LibPrimRoot.not_allZ_xm1
#print axioms LibPrimRoot.len_xm1
#print axioms LibPrimRoot.one_mem
#print axioms LibPrimRoot.len_pos
#print axioms LibPrimRoot.ord_of_mem
#print axioms LibPrimRoot.ne_zero_of_ord

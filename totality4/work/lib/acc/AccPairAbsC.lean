/-
  lib/acc/AccPairAbsC.lean — T46 shared library, P vs NP cell 5' (round 510, counting two-sided gates). A top
  T(sum_g h_g(G_g x mod m) mod m) over an embedding E of two blocks, where every gate either ignores the second block
  (isA) or reads the first block only through one bit (md m (G_g (E y z)) = V g (al g y) z), computes the inner
  product ipB y z L only if m * 2^j >= 2^L, j the number of such two-sided gates (pair_absC). The 2^L rows y are
  indexed by binary digits (AccBitInj); the class of a row is its one-sided sum mod m and the j bits (cls).
    jR, cls, blt_f, ip_unit_r, ind_lt2, two_inj, cls_lt, cls_inj, pair_absC
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPairAbsG
import lib.acc.AccBitInj
namespace LibAccPairAbsC
set_option autoImplicit false
open LibMod
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashSum (gsum_add)
open LibAccHashCnt (ind)
open LibAccRowSig (cond_split)
open LibAccPairTouch (ipB)
open LibAccBitInj (bitN bit_inj)

def jR (isA : Nat → Bool) : Nat → Nat
  | 0 => 0
  | g + 1 => jR isA g + cond (isA g) 0 1

def cls (m : Nat) (isA : Nat → Bool) (al : Nat → (Nat → Bool) → Bool) (a0 : Nat) (y : Nat → Bool) : Nat → Nat
  | 0 => a0
  | g + 1 => cond (isA g) (cls m isA al a0 y g) (2 * cls m isA al a0 y g + ind (al g y))

theorem blt_f {L t : Nat} (h : L ≤ t) : Nat.blt t L = false := by
  obtain ⟨d, hd⟩ := Nat.le.dest h
  rw [← hd]; exact LibAccSignQ.blt_ge L d

theorem ip_unit_r (y : Nat → Bool) (s : Nat) : ∀ N, ipB y (fun t => Nat.beq t s) N = (Nat.blt s N && y s)
  | 0 => by
    show false = (Nat.blt s 0 && y s)
    rw [blt_f (Nat.zero_le s)]; rfl
  | N + 1 => by
    show xor (ipB y (fun t => Nat.beq t s) N) (y N && Nat.beq N s) = (Nat.blt s (N + 1) && y s)
    rw [ip_unit_r y s N]
    match Nat.lt_or_ge s N with
    | .inl l =>
      rw [LibAccSignQ.blt_lt l, LibAccSignQ.blt_lt (Nat.lt_succ_of_lt l), LibAccMod2Affine.beq_ne (Nat.ne_of_gt l)]
      cases y s <;> cases y N <;> rfl
    | .inr g =>
      match Nat.lt_or_ge s (N + 1) with
      | .inl l2 =>
        have e : s = N := Nat.le_antisymm (Nat.le_of_lt_succ l2) g
        rw [blt_f g, LibAccSignQ.blt_lt l2, ← e, LibMod.beq_self]
        cases y s <;> rfl
      | .inr g2 =>
        have n1 : N ≠ s := fun e => Nat.lt_irrefl s (Nat.lt_of_lt_of_le (e ▸ Nat.lt_succ_self N) g2)
        rw [blt_f g, blt_f g2, LibAccMod2Affine.beq_ne n1]
        cases y N <;> rfl

theorem ind_lt2 (b : Bool) : ind b < 2 := by cases b <;> decide

theorem two_inj (a a' : Nat) (x x' : Bool) (h : 2 * a + ind x = 2 * a' + ind x') : a = a' ∧ x = x' := by
  have u := div_unique a a' (ind x) (ind x') (ind_lt2 x) (ind_lt2 x') h
  refine ⟨u.1, ?_⟩
  cases x <;> cases x'
  · rfl
  · exact absurd u.2 (by decide)
  · exact absurd u.2 (by decide)
  · rfl

theorem cls_lt (m : Nat) (isA : Nat → Bool) (al : Nat → (Nat → Bool) → Bool) (a0 : Nat) (y : Nat → Bool)
    (h0 : a0 < m) : ∀ g, cls m isA al a0 y g < m * Nat.pow 2 (jR isA g)
  | 0 => by show a0 < m * 1; rw [Nat.mul_one]; exact h0
  | g + 1 => by
    have ih := cls_lt m isA al a0 y h0 g
    have ej : ∀ b : Bool, isA g = b → jR isA (g + 1) = jR isA g + cond b 0 1 := fun b hb => by
      show jR isA g + cond (isA g) 0 1 = _; rw [hb]
    have ec : ∀ b : Bool, isA g = b → cls m isA al a0 y (g + 1)
        = cond b (cls m isA al a0 y g) (2 * cls m isA al a0 y g + ind (al g y)) := fun b hb => by
      show cond (isA g) _ _ = _; rw [hb]
    cases e : isA g
    · rw [ej false e, ec false e]
      show 2 * cls m isA al a0 y g + ind (al g y) < m * Nat.pow 2 (jR isA g + 1)
      have p : m * Nat.pow 2 (jR isA g + 1) = 2 * (m * Nat.pow 2 (jR isA g)) := by
        show m * (Nat.pow 2 (jR isA g) * 2) = 2 * (m * Nat.pow 2 (jR isA g))
        generalize Nat.pow 2 (jR isA g) = P
        lib_nat
      rw [p]
      have q : 2 * cls m isA al a0 y g + 2 ≤ 2 * (m * Nat.pow 2 (jR isA g)) := by
        exact Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt ih)
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (ind_lt2 _) _) q
    · rw [ej true e, ec true e]
      exact ih

theorem cls_inj (m : Nat) (isA : Nat → Bool) (al : Nat → (Nat → Bool) → Bool) (a0 a0' : Nat) (y y' : Nat → Bool) :
    ∀ g, cls m isA al a0 y g = cls m isA al a0' y' g → a0 = a0' ∧ ∀ t, t < g → isA t = false → al t y = al t y'
  | 0, h => ⟨h, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  | g + 1, h => by
    cases e : isA g
    · have h' : 2 * cls m isA al a0 y g + ind (al g y) = 2 * cls m isA al a0' y' g + ind (al g y') := by
        have w : cond (isA g) (cls m isA al a0 y g) (2 * cls m isA al a0 y g + ind (al g y))
            = cond (isA g) (cls m isA al a0' y' g) (2 * cls m isA al a0' y' g + ind (al g y')) := h
        rw [e] at w; exact w
      have u := two_inj _ _ _ _ h'
      have ih := cls_inj m isA al a0 a0' y y' g u.1
      refine ⟨ih.1, fun t ht hA => ?_⟩
      match Nat.lt_or_ge t g with
      | .inl l => exact ih.2 t l hA
      | .inr gg =>
        have et : t = g := Nat.le_antisymm (Nat.le_of_lt_succ ht) gg
        rw [et]; exact u.2
    · have h' : cls m isA al a0 y g = cls m isA al a0' y' g := by
        have w : cond (isA g) (cls m isA al a0 y g) (2 * cls m isA al a0 y g + ind (al g y))
            = cond (isA g) (cls m isA al a0' y' g) (2 * cls m isA al a0' y' g + ind (al g y')) := h
        rw [e] at w; exact w
      have ih := cls_inj m isA al a0 a0' y y' g h'
      refine ⟨ih.1, fun t ht hA => ?_⟩
      match Nat.lt_or_ge t g with
      | .inl l => exact ih.2 t l hA
      | .inr gg =>
        have et : t = g := Nat.le_antisymm (Nat.le_of_lt_succ ht) gg
        rw [et, e] at hA; exact Bool.noConfusion hA

/-- **Two-sided gates are needed: m * 2^j >= 2^L.** -/
theorem pair_absC (m L : Nat) (hpos : 0 < m) (E : (Nat → Bool) → (Nat → Bool) → Nat → Bool) (r : Nat)
    (G : Nat → (Nat → Bool) → Nat) (h : Nat → Nat → Nat) (T : Nat → Bool) (isA : Nat → Bool)
    (al : Nat → (Nat → Bool) → Bool) (V : Nat → Bool → (Nat → Bool) → Nat)
    (hA : ∀ g, g < r → isA g = true → ∀ w z z' : Nat → Bool, md m (G g (E w z)) = md m (G g (E w z')))
    (hC : ∀ g, g < r → isA g = false → ∀ w z : Nat → Bool, md m (G g (E w z)) = V g (al g w) z)
    (hc : ∀ y z : Nat → Bool, T (md m (gsum (fun g => h g (md m (G g (E y z)))) r)) = ipB y z L)
    (hL : m * Nat.pow 2 (jR isA r) < Nat.pow 2 L) : False := by
  let Z0 : Nat → Bool := fun _ => false
  let As : (Nat → Bool) → Nat := fun w => gsum (fun g => cond (isA g) (h g (md m (G g (E w Z0)))) 0) r
  let Rs : (Nat → Bool) → (Nat → Bool) → Nat := fun w z =>
    gsum (fun g => cond (isA g) 0 (h g (md m (G g (E w z))))) r
  have key : ∀ w z : Nat → Bool, gsum (fun g => h g (md m (G g (E w z)))) r = As w + Rs w z := by
    intro w z
    show _ = gsum _ r + gsum _ r
    rw [← gsum_add]
    apply gsum_congr
    intro g hg
    rw [← cond_split]
    cases ha : isA g
    · rfl
    · show h g (md m (G g (E w z))) = h g (md m (G g (E w Z0)))
      rw [hA g hg ha w z Z0]
  let Y : Nat → Nat → Bool := fun i s => bitN s i
  let M := m * Nat.pow 2 (jR isA r)
  let c : Nat → Nat := fun i => cls m isA al (md m (As (Y i))) (Y i) r
  obtain ⟨i, i', hii, hiM, heq⟩ := LibAccPhpEq.php_eq M c (fun i _ => cls_lt m isA al _ (Y i) (md_lt hpos _) r)
  have ci := cls_inj m isA al _ _ (Y i) (Y i') r heq
  have rows : ∀ z : Nat → Bool, ipB (Y i) z L = ipB (Y i') z L := by
    intro z
    have rr : Rs (Y i) z = Rs (Y i') z := by
      apply gsum_congr
      intro g hg
      cases ha : isA g
      · show h g (md m (G g (E (Y i) z))) = h g (md m (G g (E (Y i') z)))
        rw [hC g hg ha (Y i) z, hC g hg ha (Y i') z, ci.2 g hg ha]
      · rfl
    rw [← hc (Y i) z, ← hc (Y i') z, key (Y i) z, key (Y i') z, rr, md_add hpos, ci.1, ← md_add hpos]
  have hi'L : i' < Nat.pow 2 L := Nat.lt_of_le_of_lt hiM hL
  have hiL : i < Nat.pow 2 L := Nat.lt_trans hii hi'L
  have same : i = i' := bit_inj L i i' hiL hi'L (fun s hs => by
    have w := rows (fun t => Nat.beq t s)
    rw [ip_unit_r, ip_unit_r, LibAccSignQ.blt_lt hs] at w
    exact w)
  exact Nat.lt_irrefl i (same ▸ hii)

end LibAccPairAbsC

#print axioms LibAccPairAbsC.blt_f
#print axioms LibAccPairAbsC.ip_unit_r
#print axioms LibAccPairAbsC.ind_lt2
#print axioms LibAccPairAbsC.two_inj
#print axioms LibAccPairAbsC.cls_lt
#print axioms LibAccPairAbsC.cls_inj
#print axioms LibAccPairAbsC.pair_absC

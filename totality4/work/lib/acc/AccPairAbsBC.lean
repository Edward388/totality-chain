/-
  lib/acc/AccPairAbsBC.lean — T46 shared library, P vs NP cell 5' (round 511). AccPairAbsC.pair_absC with a third
  kind of gate: gates that ignore the first block (isB) cost nothing, so j counts only the gates that ignore neither
  block; such gates must read the first block through one bit. Then m * 2^j >= 2^L (pair_absBC).
    pair_absBC
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPairAbsC
namespace LibAccPairAbsBC
set_option autoImplicit false
open LibMod
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashSum (gsum_add)
open LibAccRowSig (cond_split)
open LibAccPairTouch (ipB)
open LibAccBitInj (bitN bit_inj)
open LibAccPairAbsC (jR cls cls_lt cls_inj ip_unit_r)

/-- **Gates seeing both blocks are needed: m * 2^j >= 2^L, j counting gates that ignore neither block.** -/
theorem pair_absBC (m L : Nat) (hpos : 0 < m) (E : (Nat → Bool) → (Nat → Bool) → Nat → Bool) (r : Nat)
    (G : Nat → (Nat → Bool) → Nat) (h : Nat → Nat → Nat) (T : Nat → Bool) (isA isB : Nat → Bool)
    (al : Nat → (Nat → Bool) → Bool) (V : Nat → Bool → (Nat → Bool) → Nat)
    (hA : ∀ g, g < r → isA g = true → ∀ w z z' : Nat → Bool, md m (G g (E w z)) = md m (G g (E w z')))
    (hB : ∀ g, g < r → isB g = true → ∀ w w' z : Nat → Bool, md m (G g (E w z)) = md m (G g (E w' z)))
    (hC : ∀ g, g < r → isA g = false → isB g = false → ∀ w z : Nat → Bool, md m (G g (E w z)) = V g (al g w) z)
    (hc : ∀ y z : Nat → Bool, T (md m (gsum (fun g => h g (md m (G g (E y z)))) r)) = ipB y z L)
    (hL : m * Nat.pow 2 (jR (fun g => isA g || isB g) r) < Nat.pow 2 L) : False := by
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
  let M := m * Nat.pow 2 (jR (fun g => isA g || isB g) r)
  let c : Nat → Nat := fun i => cls m (fun g => isA g || isB g) al (md m (As (Y i))) (Y i) r
  obtain ⟨i, i', hii, hiM, heq⟩ := LibAccPhpEq.php_eq M c (fun i _ => cls_lt m (fun g => isA g || isB g) al _ (Y i) (md_lt hpos _) r)
  have ci := cls_inj m (fun g => isA g || isB g) al _ _ (Y i) (Y i') r heq
  have rows : ∀ z : Nat → Bool, ipB (Y i) z L = ipB (Y i') z L := by
    intro z
    have rr : Rs (Y i) z = Rs (Y i') z := by
      apply gsum_congr
      intro g hg
      cases ha : isA g
      · show h g (md m (G g (E (Y i) z))) = h g (md m (G g (E (Y i') z)))
        cases hb : isB g
        · have hs : (isA g || isB g) = false := by rw [ha, hb]; rfl
          rw [hC g hg ha hb (Y i) z, hC g hg ha hb (Y i') z, ci.2 g hg hs]
        · rw [hB g hg hb (Y i) (Y i') z]
      · rfl
    rw [← hc (Y i) z, ← hc (Y i') z, key (Y i) z, key (Y i') z, rr, md_add hpos, ci.1, ← md_add hpos]
  have hi'L : i' < Nat.pow 2 L := Nat.lt_of_le_of_lt hiM hL
  have hiL : i < Nat.pow 2 L := Nat.lt_trans hii hi'L
  have same : i = i' := bit_inj L i i' hiL hi'L (fun s hs => by
    have w := rows (fun t => Nat.beq t s)
    rw [ip_unit_r, ip_unit_r, LibAccSignQ.blt_lt hs] at w
    exact w)
  exact Nat.lt_irrefl i (same ▸ hii)

end LibAccPairAbsBC

#print axioms LibAccPairAbsBC.pair_absBC

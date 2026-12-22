/-
  lib/acc/AccPairAbsQ.lean — T46 shared library, P vs NP cell 5' (round 514). AccPairAbsBC with q-ary reads: if every
  gate under a top T(sum_g h_g(G_g x mod m) mod m) ignores one block or reads the first block through a value below q
  (md m (G_g (E y z)) = V g (al g y) z, al g y < q), the length-L inner product needs m * q^j >= 2^L, j the gates
  seeing both blocks (pair_absQ). With q = m this covers MOD_m gates (their y-part mod m).
    clsQ, clsQ_lt, clsQ_inj, pair_absQ
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPairAbsBC
namespace LibAccPairAbsQ
set_option autoImplicit false
open LibMod
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashSum (gsum_add)
open LibAccRowSig (cond_split)
open LibAccPairTouch (ipB)
open LibAccBitInj (bitN bit_inj)
open LibAccPairAbsC (jR ip_unit_r)

def clsQ (q : Nat) (isS : Nat → Bool) (al : Nat → (Nat → Bool) → Nat) (a0 : Nat) (y : Nat → Bool) : Nat → Nat
  | 0 => a0
  | g + 1 => cond (isS g) (clsQ q isS al a0 y g) (q * clsQ q isS al a0 y g + al g y)

theorem clsQ_lt (m q : Nat) (isS : Nat → Bool) (al : Nat → (Nat → Bool) → Nat) (a0 : Nat) (y : Nat → Bool)
    (h0 : a0 < m) (hal : ∀ g, al g y < q) : ∀ g, clsQ q isS al a0 y g < m * Nat.pow q (jR isS g)
  | 0 => by show a0 < m * 1; rw [Nat.mul_one]; exact h0
  | g + 1 => by
    have ih := clsQ_lt m q isS al a0 y h0 hal g
    have ej : ∀ b : Bool, isS g = b → jR isS (g + 1) = jR isS g + cond b 0 1 := fun b hb => by
      show jR isS g + cond (isS g) 0 1 = _; rw [hb]
    have ec : ∀ b : Bool, isS g = b → clsQ q isS al a0 y (g + 1)
        = cond b (clsQ q isS al a0 y g) (q * clsQ q isS al a0 y g + al g y) := fun b hb => by
      show cond (isS g) _ _ = _; rw [hb]
    cases e : isS g
    · rw [ej false e, ec false e]
      show q * clsQ q isS al a0 y g + al g y < m * Nat.pow q (jR isS g + 1)
      have p : m * Nat.pow q (jR isS g + 1) = q * (m * Nat.pow q (jR isS g)) := by
        show m * (Nat.pow q (jR isS g) * q) = q * (m * Nat.pow q (jR isS g))
        generalize Nat.pow q (jR isS g) = P
        lib_nat
      rw [p]
      have qq : q * clsQ q isS al a0 y g + q ≤ q * (m * Nat.pow q (jR isS g)) :=
        Nat.mul_le_mul_left q (Nat.succ_le_of_lt ih)
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (hal g) _) qq
    · rw [ej true e, ec true e]
      exact ih

theorem clsQ_inj (q : Nat) (isS : Nat → Bool) (al : Nat → (Nat → Bool) → Nat) (a0 a0' : Nat) (y y' : Nat → Bool)
    (hal : ∀ g, al g y < q) (hal' : ∀ g, al g y' < q) :
    ∀ g, clsQ q isS al a0 y g = clsQ q isS al a0' y' g → a0 = a0' ∧ ∀ t, t < g → isS t = false → al t y = al t y'
  | 0, h => ⟨h, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  | g + 1, h => by
    have w : cond (isS g) (clsQ q isS al a0 y g) (q * clsQ q isS al a0 y g + al g y)
        = cond (isS g) (clsQ q isS al a0' y' g) (q * clsQ q isS al a0' y' g + al g y') := h
    cases e : isS g
    · rw [e] at w
      have u := div_unique _ _ _ _ (hal g) (hal' g) w
      have ih := clsQ_inj q isS al a0 a0' y y' hal hal' g u.1
      refine ⟨ih.1, fun t ht hA => ?_⟩
      match Nat.lt_or_ge t g with
      | .inl l => exact ih.2 t l hA
      | .inr gg =>
        have et : t = g := Nat.le_antisymm (Nat.le_of_lt_succ ht) gg
        rw [et]; exact u.2
    · rw [e] at w
      have ih := clsQ_inj q isS al a0 a0' y y' hal hal' g w
      refine ⟨ih.1, fun t ht hA => ?_⟩
      match Nat.lt_or_ge t g with
      | .inl l => exact ih.2 t l hA
      | .inr gg =>
        have et : t = g := Nat.le_antisymm (Nat.le_of_lt_succ ht) gg
        rw [et, e] at hA; exact Bool.noConfusion hA

/-- **Gates seeing both blocks through a value below q: m * q^j >= 2^L.** -/
theorem pair_absQ (m q L : Nat) (hpos : 0 < m) (E : (Nat → Bool) → (Nat → Bool) → Nat → Bool) (r : Nat)
    (G : Nat → (Nat → Bool) → Nat) (h : Nat → Nat → Nat) (T : Nat → Bool) (isA isB : Nat → Bool)
    (al : Nat → (Nat → Bool) → Nat) (V : Nat → Nat → (Nat → Bool) → Nat) (hal : ∀ g y, al g y < q)
    (hA : ∀ g, g < r → isA g = true → ∀ w z z' : Nat → Bool, md m (G g (E w z)) = md m (G g (E w z')))
    (hB : ∀ g, g < r → isB g = true → ∀ w w' z : Nat → Bool, md m (G g (E w z)) = md m (G g (E w' z)))
    (hC : ∀ g, g < r → isA g = false → isB g = false → ∀ w z : Nat → Bool, md m (G g (E w z)) = V g (al g w) z)
    (hc : ∀ y z : Nat → Bool, T (md m (gsum (fun g => h g (md m (G g (E y z)))) r)) = ipB y z L)
    (hL : m * Nat.pow q (jR (fun g => isA g || isB g) r) < Nat.pow 2 L) : False := by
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
  let M := m * Nat.pow q (jR (fun g => isA g || isB g) r)
  let c : Nat → Nat := fun i => clsQ q (fun g => isA g || isB g) al (md m (As (Y i))) (Y i) r
  obtain ⟨i, i', hii, hiM, heq⟩ := LibAccPhpEq.php_eq M c (fun i _ => clsQ_lt m q (fun g => isA g || isB g) al _ (Y i) (md_lt hpos _) (fun g => hal g (Y i)) r)
  have ci := clsQ_inj q (fun g => isA g || isB g) al _ _ (Y i) (Y i') (fun g => hal g (Y i)) (fun g => hal g (Y i')) r heq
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

end LibAccPairAbsQ

#print axioms LibAccPairAbsQ.clsQ_lt
#print axioms LibAccPairAbsQ.clsQ_inj
#print axioms LibAccPairAbsQ.pair_absQ

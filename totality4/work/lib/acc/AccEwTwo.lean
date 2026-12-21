/-
  lib/acc/AccEwTwo.lean — T46 shared library, P vs NP cell 4 (A3-EW), attack A5d3: the two-layer hitting set. Each
  circuit C of a family comes with a degree-D approximation P C and its error test Err C. A list R of shifts such that
  every C has a good shift in R (one avoiding Err C on lw ell D) gives the hitting set ⋃_{r ∈ R} (r ⊕ lw ell D).
    catL, cat_len, any_cat       the union of the shifted lists and its size |R|·|lw|
    two_hit                      R good for every C, P C of degree D, nonzero after the shift, equal to C outside Err C
                                 ⇒ C is true somewhere on catL R
    good_dense                   |lw|·#Err ≤ 2^ell / 4 ... written as 4·|lw|·#Err ≤ 3·2^ell ⇒ the good shifts of C
                                 are dense (at least a quarter), so AccEwGreedy builds R for any finite family
  The size is |R|·(ell+1)^D; the remaining block is building R fast (the greedy step evaluates every circuit of the
  family, AccEwGreedyCost).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEwUnion

namespace LibAccEwTwo
open LibAccEwSplit LibAccEwHit LibAccEwAvg LibAccEwSZ LibAccEwShift LibAccEwUnion LibAccEwLowWt

/-- the union of the shifted lists. -/
def catL (W : List (List Bool)) : List (List Bool) → List (List Bool)
  | [] => []
  | r :: R => shiftL r W ++ catL W R

theorem len_shiftL (r : List Bool) : ∀ W : List (List Bool), (shiftL r W).length = W.length
  | [] => rfl
  | _ :: W => congrArg (· + 1) (len_shiftL r W)

theorem cat_len (W : List (List Bool)) : ∀ R : List (List Bool), (catL W R).length = R.length * W.length
  | [] => (Nat.zero_mul _).symm
  | r :: R => by
    show (shiftL r W ++ catL W R).length = (R.length + 1) * W.length
    rw [LibAccCodeCost.len_app, len_shiftL, cat_len W R, Nat.succ_mul, Nat.add_comm]

theorem any_cat (C : List Bool → Bool) (W : List (List Bool)) : ∀ (R : List (List Bool)) (r : List Bool),
    anyB C (shiftL r W) = true → (∃ R1 R2, R = R1 ++ r :: R2) →
    anyB C (catL W R) = true
  | [], _, _, ⟨R1, R2, h⟩ => by
    cases R1 with
    | nil => exact nomatch h
    | cons _ _ => exact nomatch h
  | r' :: R, r, hs, ⟨R1, R2, h⟩ => by
    show anyB C (shiftL r' W ++ catL W R) = true
    rw [any_app]
    cases R1 with
    | nil =>
      have e : r' = r := (List.cons.inj h).1
      rw [e, hs]; rfl
    | cons x R1 =>
      have e : R = R1 ++ r :: R2 := (List.cons.inj h).2
      rw [any_cat C W R r hs ⟨R1, R2, e⟩]
      cases anyB C (shiftL r' W) <;> rfl

/-- R has, for the test G, some word r with G r = true; returned as a split of R. -/
theorem split_of_any (G : List Bool → Bool) : ∀ R : List (List Bool), anyB G R = true →
    ∃ r, G r = true ∧ ∃ R1 R2, R = R1 ++ r :: R2
  | [], h => Bool.noConfusion h
  | r :: R, h => by
    cases hr : G r with
    | true => exact ⟨r, hr, [], R, rfl⟩
    | false =>
      have h' : (G r || anyB G R) = true := h
      rw [hr] at h'
      have ⟨r', hg, R1, R2, e⟩ := split_of_any G R h'
      exact ⟨r', hg, r :: R1, R2, by rw [e]; rfl⟩

/-- **The two-layer hitting set.** -/
theorem two_hit (ell D : Nat) (C P Err : List Bool → Bool) (R : List (List Bool)) (hR : AllLen ell R)
    (hgood : anyB (fun r => !badR Err (lw ell D) r) R = true) (hP : DegB ell D P)
    (hnz : ∀ r : List Bool, r.length = ell → anyB (shiftF r P) (cube ell) = true)
    (hA : ∀ x, Err x = false → C x = P x) : anyB C (catL (lw ell D) R) = true := by
  have ⟨r, hg, R1, R2, e⟩ := split_of_any _ R hgood
  have hb : badR Err (lw ell D) r = false := by revert hg; cases badR Err (lw ell D) r <;> intro hg
    <;> first | rfl | exact Bool.noConfusion hg
  have hrl : r.length = ell := by
    have mem : ∀ (R : List (List Bool)) R1 R2, AllLen ell R → R = R1 ++ r :: R2 → r.length = ell := by
      intro R R1 R2 hR e
      induction R1 generalizing R with
      | nil => rw [e] at hR; exact hR.1
      | cons x R1 ih => rw [e] at hR; exact ih (R1 ++ r :: R2) hR.2 rfl
    exact mem R R1 R2 hR e
  exact any_cat C _ R r
    (approx_hit ell D C P Err r hrl hP (hnz r hrl) hA (avoids_of Err r _ hb)) ⟨R1, R2, e⟩

/-- **Good shifts are dense when the error set is small.** -/
theorem good_dense (ell D : Nat) (Err : List Bool → Bool) (h : 4 * ((lw ell D).length * cntT Err (cube ell)) ≤ 3 * 2 ^ ell) :
    Dense (fun r => !badR Err (lw ell D) r) ell := by
  show 2 ^ ell ≤ 4 * cntT (fun r => !badR Err (lw ell D) r) (cube ell)
  have hb := bad_cnt Err ell (lw ell D) (lw_all ell D)
  have split : ∀ ws : List (List Bool), cntT (fun r => !badR Err (lw ell D) r) ws + cntT (badR Err (lw ell D)) ws = ws.length := by
    intro ws
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      show cntT (fun r => !badR Err (lw ell D) r) ws + (match !badR Err (lw ell D) w with | true => 1 | false => 0) +
        (cntT (badR Err (lw ell D)) ws + (match badR Err (lw ell D) w with | true => 1 | false => 0)) = ws.length + 1
      rw [← ih]
      cases badR Err (lw ell D) w
      · show _ + 1 + (_ + 0) = _; lib_nat
      · show _ + 0 + (_ + 1) = _; lib_nat
  have s := split (cube ell)
  rw [len_cube] at s
  generalize cntT (fun r => !badR Err (lw ell D) r) (cube ell) = G at s ⊢
  generalize cntT (badR Err (lw ell D)) (cube ell) = B at s hb
  generalize (lw ell D).length * cntT Err (cube ell) = E at hb h
  generalize 2 ^ ell = P at s h ⊢
  refine LibAccEwGreedy.le_of_add_r (4 * B) ?_
  have : 4 * G + 4 * B = 4 * P := by rw [← s]; lib_nat
  rw [this]
  have hB4 : 4 * B ≤ 3 * P := Nat.le_trans (Nat.mul_le_mul_left 4 hb) h
  refine Nat.le_trans (Nat.add_le_add_left hB4 P) (Nat.le_of_eq ?_)
  lib_nat

end LibAccEwTwo

#print axioms LibAccEwTwo.len_shiftL
#print axioms LibAccEwTwo.cat_len
#print axioms LibAccEwTwo.any_cat
#print axioms LibAccEwTwo.split_of_any
#print axioms LibAccEwTwo.two_hit
#print axioms LibAccEwTwo.good_dense

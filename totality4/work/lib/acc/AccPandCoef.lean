/-
  lib/acc/AccPandCoef.lean — T46 shared library, P vs NP cell 5' (round 856). **F2 coefficients of the cross term of two
  halves.** For a predicate P on positions, the coefficient of x_L in y -> b2(count of y on P below n) vanishes when
  |L| >= 3 (sb_big; positions outside P give a free variable, AccFacetList.subXL_zero). The cross target
  pandF n h y = b2(all) xor b2(first h) xor b2(rest) (the AND of the two half parities, by b2(a + b) = b2 a xor b2 b
  xor (a and b odd)) therefore has F2-degree at most 2 (pand_big) and coefficient 1 on every pair i < h <= j < n
  (pand_pair), so AccQuadPairCap and AccQuadTrace apply to it. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccQuadTrace
namespace LibAccPandCoef
set_option autoImplicit false
open LibAccFacetList (memB nd subXL subXL_congr subXL_cnt subXL_zero subXL_xor cnt_split Pm cntL cntS_off beqT)
open LibAccFacetCount (cntS cntS_all)
open LibAccSubXor (cntB bne)
open LibAccSubXorTop (b2f sub_b2)
open LibAccB2Coef (b2_big b2_pair)

theorem cntS_free (P : Nat → Bool) (j : Nat) (hj : P j = false) (y y' : Nat → Bool) (h : ∀ k, k ≠ j → y k = y' k) :
    ∀ n, cntS P y n = cntS P y' n
  | 0 => rfl
  | n + 1 => by
    show cntS P y n + cond (P n && y n) 1 0 = cntS P y' n + cond (P n && y' n) 1 0
    rw [cntS_free P j hj y y' h n]
    match Nat.decEq n j with
    | isTrue e => rw [e, hj]; rfl
    | isFalse ne => rw [h n ne]

theorem all_or_out (P : Nat → Bool) : ∀ L : List Nat, (∀ j, memB L j = true → P j = true) ∨ (∃ j, memB L j = true ∧ P j = false)
  | [] => Or.inl (fun _ h => Bool.noConfusion h)
  | i :: L => by
    cases hp : P i
    · exact Or.inr ⟨i, show (Nat.beq i i || memB L i) = true by rw [LibMod.beq_self]; rfl, hp⟩
    · cases all_or_out P L with
      | inl hall => exact Or.inl (fun j hj => by
          have hj' : (Nat.beq j i || memB L j) = true := hj
          cases e : Nat.beq j i
          · rw [e, Bool.false_or] at hj'; exact hall j hj'
          · rw [beqT j i e]; exact hp)
      | inr hx =>
        obtain ⟨j, hj, hpj⟩ := hx
        exact Or.inr ⟨j, show (Nat.beq j i || memB L j) = true by rw [hj, Bool.or_true], hpj⟩

/-- **Coefficients of b2 of a restricted count on three or more positions vanish.** -/
theorem sb_big (P : Nat → Bool) (n : Nat) (L : List Nat) (hnd : nd L = true) (hlen : 3 ≤ L.length)
    (hlt : ∀ j, memB L j = true → j < n) (x : Nat → Bool) : subXL L (fun y => b2f (cntS P y n)) x = false := by
  cases all_or_out P L with
  | inl hall =>
    obtain ⟨k, hk⟩ := Nat.le.dest hlen
    have hlen' : L.length = k + 3 := by rw [← hk, Nat.add_comm]
    have split : ∀ y : Nat → Bool, cntS P y n = cntS (Pm L P) y n + cntL L y := fun y =>
      cnt_split y n L P hnd (fun j hj => ⟨hall j hj, hlt j hj⟩)
    refine Eq.trans (subXL_congr L _ (fun y => b2f (cntS (Pm L P) y n + cntL L y)) x
      (fun y _ => by rw [split y])) ?_
    rw [subXL_cnt b2f L _ x hnd (fun y y' h => cntS_off _ L y y' h n), hlen']
    exact sub_b2 _ k
  | inr hx =>
    obtain ⟨j, hj, hpj⟩ := hx
    exact subXL_zero _ j (fun y y' h => by rw [cntS_free P j hpj y y' h n]) L hj x

/-- The cross target: b2(all) xor b2(first h) xor b2(rest), i.e. the AND of the two half parities. -/
def pandF (n h : Nat) (y : Nat → Bool) : Bool :=
  xor (xor (b2f (cntB y n)) (b2f (cntS (fun j => Nat.blt j h) y n))) (b2f (cntS (fun j => !Nat.blt j h) y n))

theorem pand_big (n h : Nat) (L : List Nat) (hnd : nd L = true) (hlen : 3 ≤ L.length)
    (hlt : ∀ j, memB L j = true → j < n) (x : Nat → Bool) : subXL L (pandF n h) x = false := by
  show subXL L (fun y => xor (xor (b2f (cntB y n)) (b2f (cntS (fun j => Nat.blt j h) y n)))
    (b2f (cntS (fun j => !Nat.blt j h) y n))) x = false
  rw [subXL_xor L (fun y => xor (b2f (cntB y n)) (b2f (cntS (fun j => Nat.blt j h) y n))),
    subXL_xor L (fun y => b2f (cntB y n)), b2_big n L hnd hlen hlt x, sb_big _ n L hnd hlen hlt x,
    sb_big _ n L hnd hlen hlt x]
  rfl

theorem pand_pair (n h i j : Nat) (hih : i < h) (hhj : h ≤ j) (hj : j < n) :
    subXL [i, j] (pandF n h) (fun _ => false) = true := by
  have hij : i ≠ j := fun e => absurd (Nat.lt_of_lt_of_le hih hhj) (by rw [e]; exact Nat.lt_irrefl j)
  have hi : i < n := Nat.lt_trans (Nat.lt_of_lt_of_le hih hhj) hj
  show subXL [i, j] (fun y => xor (xor (b2f (cntB y n)) (b2f (cntS (fun j => Nat.blt j h) y n)))
    (b2f (cntS (fun j => !Nat.blt j h) y n))) (fun _ => false) = true
  have hjm : memB [i, j] j = true := show (Nat.beq j i || (Nat.beq j j || false)) = true by
    rw [LibMod.beq_self, Bool.true_or, Bool.or_true]
  have him : memB [i, j] i = true := show (Nat.beq i i || (Nat.beq i j || false)) = true by
    rw [LibMod.beq_self, Bool.true_or]
  have pj : Nat.blt j h = false := by
    cases e : Nat.blt j h
    · rfl
    · exact absurd (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true e) hhj) (Nat.lt_irrefl j)
  have pi : (!Nat.blt i h) = false := by
    have e : Nat.blt i h = true := Nat.ble_eq_true_of_le hih
    rw [e]; rfl
  rw [subXL_xor [i, j] (fun y => xor (b2f (cntB y n)) (b2f (cntS (fun j => Nat.blt j h) y n))),
    subXL_xor [i, j] (fun y => b2f (cntB y n)), b2_pair n i j hij hi hj,
    subXL_zero _ j (fun y y' hy => by rw [cntS_free (fun j => Nat.blt j h) j pj y y' hy n]) [i, j] hjm _,
    subXL_zero _ i (fun y y' hy => by rw [cntS_free (fun j => !Nat.blt j h) i pi y y' hy n]) [i, j] him _]
  rfl

end LibAccPandCoef

#print axioms LibAccPandCoef.cntS_free
#print axioms LibAccPandCoef.all_or_out
#print axioms LibAccPandCoef.sb_big
#print axioms LibAccPandCoef.pandF
#print axioms LibAccPandCoef.pand_big
#print axioms LibAccPandCoef.pand_pair

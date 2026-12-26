/-
  lib/acc/AccDelIn.lean — T46 shared library, P vs NP cell 5' (round 891). **Deleting inputs from a weighted MOD_6
  circuit.** For a set M of kept positions below n (m = sz M n of them), an input z on [0, m) is lifted to
  yl M z j = M j && z (rank of j) (zero outside M). Then the count is kept, cntB (yl M z) n = cntB z m (cnt_lift), and
  every weighted sum becomes a weighted sum over the compressed positions with weights lw a M n (sw_lift); lw keeps
  uniformity (lw_uni). Hence (del_wires): if deleting the positions outside M makes every gate use one weight, the
  m kept inputs satisfy m * m <= m + 22 * (wires of the compressed circuit). Lean 4 core only, proofs by hand,
  no axioms.
-/
import lib.acc.AccUniW
namespace LibAccDelIn
set_option autoImplicit false
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccSubXor (cntB)
open LibAccSubXorTop (xsF b2f)
open LibAccFacetCount (cntS)
open LibAccMod3Gates (sz)
open LibAccDep2Sep (gsum)
open LibAccUniW (supp uni_wires)

/-- Lift of a compressed input. -/
def yl (M : Nat → Bool) (z : Nat → Bool) (j : Nat) : Bool := M j && z (sz M j)

/-- Compressed weights. -/
def lw (a : Nat → Nat) (M : Nat → Bool) : Nat → Nat → Nat
  | 0 => fun _ => 0
  | n + 1 => fun k => cond (M n && Nat.beq k (sz M n)) (a n) (lw a M n k)

theorem sz_succ (M : Nat → Bool) (n : Nat) : sz M (n + 1) = sz M n + cond (M n && true) 1 0 := rfl

theorem sz_t (M : Nat → Bool) (n : Nat) (h : M n = true) : sz M (n + 1) = sz M n + 1 := by
  rw [sz_succ, h]; rfl

theorem sz_f (M : Nat → Bool) (n : Nat) (h : M n = false) : sz M (n + 1) = sz M n := by
  rw [sz_succ, h]; rfl

theorem sw_wcongr (a b : Nat → Nat) (x : Nat → Bool) : ∀ m, (∀ k, k < m → a k = b k) → sw a x m = sw b x m
  | 0, _ => rfl
  | m + 1, h => by
    show sw a x m + cond (x m) (a m) 0 = sw b x m + cond (x m) (b m) 0
    rw [sw_wcongr a b x m (fun k hk => h k (Nat.lt_succ_of_lt hk)), h m (Nat.lt_succ_self m)]

theorem beq_lt (k m : Nat) (h : k < m) : Nat.beq k m = false :=
  match hb : Nat.beq k m with
  | true => absurd (Nat.eq_of_beq_eq_true hb ▸ h) (Nat.lt_irrefl m)
  | false => rfl

theorem lw_low (a : Nat → Nat) (M : Nat → Bool) (n k : Nat) (hk : k < sz M n) : lw a M (n + 1) k = lw a M n k := by
  show cond (M n && Nat.beq k (sz M n)) (a n) (lw a M n k) = lw a M n k
  rw [beq_lt k (sz M n) hk]
  cases M n <;> rfl

theorem lw_top (a : Nat → Nat) (M : Nat → Bool) (n : Nat) (h : M n = true) : lw a M (n + 1) (sz M n) = a n := by
  show cond (M n && Nat.beq (sz M n) (sz M n)) (a n) (lw a M n (sz M n)) = a n
  rw [h, LibMod.beq_self]; rfl

/-- **sw_lift.** -/
theorem sw_lift (a : Nat → Nat) (M : Nat → Bool) (z : Nat → Bool) : ∀ n, sw a (yl M z) n = sw (lw a M n) z (sz M n)
  | 0 => rfl
  | n + 1 => by
    show sw a (yl M z) n + cond (M n && z (sz M n)) (a n) 0 = sw (lw a M (n + 1)) z (sz M (n + 1))
    rw [sw_lift a M z n]
    cases hM : M n with
    | false =>
      rw [sz_f M n hM, sw_wcongr (lw a M (n + 1)) (lw a M n) z (sz M n) (fun k hk => lw_low a M n k hk)]
      rfl
    | true =>
      rw [sz_t M n hM]
      show _ = sw (lw a M (n + 1)) z (sz M n) + cond (z (sz M n)) (lw a M (n + 1) (sz M n)) 0
      rw [sw_wcongr (lw a M (n + 1)) (lw a M n) z (sz M n) (fun k hk => lw_low a M n k hk), lw_top a M n hM]
      rfl

/-- **cnt_lift.** -/
theorem cnt_lift (M : Nat → Bool) (z : Nat → Bool) : ∀ n, cntB (yl M z) n = cntB z (sz M n)
  | 0 => rfl
  | n + 1 => by
    show cntB (yl M z) n + cond (M n && z (sz M n)) 1 0 = cntB z (sz M (n + 1))
    rw [cnt_lift M z n]
    cases hM : M n with
    | false => rw [sz_f M n hM]; rfl
    | true => rw [sz_t M n hM]; rfl

/-- **lw_uni.** -/
theorem lw_uni (a : Nat → Nat) (M : Nat → Bool) (w : Nat) :
    ∀ n, (∀ e, e < n → M e = true → a e = 0 ∨ a e = w) → ∀ k, lw a M n k = 0 ∨ lw a M n k = w
  | 0, _, _ => Or.inl rfl
  | n + 1, hu, k => by
    show cond (M n && Nat.beq k (sz M n)) (a n) (lw a M n k) = 0 ∨ cond (M n && Nat.beq k (sz M n)) (a n) (lw a M n k) = w
    cases hM : M n with
    | false => exact lw_uni a M w n (fun e he hm => hu e (Nat.lt_succ_of_lt he) hm) k
    | true =>
      cases Nat.beq k (sz M n) with
      | false => exact lw_uni a M w n (fun e he hm => hu e (Nat.lt_succ_of_lt he) hm) k
      | true => exact hu n (Nat.lt_succ_self n) hM

/-- **del_wires: delete the inputs outside M; if then every gate uses one weight, the kept inputs give W65.** -/
theorem del_wires (n r : Nat) (h : Nat → Nat → Bool) (a : Nat → Nat → Nat) (wt : Nat → Nat) (M : Nat → Bool)
    (hu : ∀ g e, e < n → M e = true → a g e = 0 ∨ a g e = wt g)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => h g (md 6 (sw (a g) y n))) r y = b2f (cntB y n)) :
    sz M n * sz M n ≤ sz M n + 22 * gsum (fun g => sz (supp (lw (a g) M n)) (sz M n)) r :=
  uni_wires (sz M n) r h (fun g => lw (a g) M n) wt (fun g e _ => lw_uni (a g) M (wt g) n (hu g) e)
    (fun z => by
      have e := hC (yl M z)
      rw [cnt_lift] at e
      rw [← e]
      exact LibAccFE7.xsF_congr_lt _ _ _ _ r (fun g _ => by
        show h g (md 6 (sw (lw (a g) M n) z (sz M n))) = h g (md 6 (sw (a g) (yl M z) n))
        rw [sw_lift]))

end LibAccDelIn

#print axioms LibAccDelIn.yl
#print axioms LibAccDelIn.lw
#print axioms LibAccDelIn.sz_succ
#print axioms LibAccDelIn.sz_t
#print axioms LibAccDelIn.sz_f
#print axioms LibAccDelIn.sw_wcongr
#print axioms LibAccDelIn.beq_lt
#print axioms LibAccDelIn.lw_low
#print axioms LibAccDelIn.lw_top
#print axioms LibAccDelIn.sw_lift
#print axioms LibAccDelIn.cnt_lift
#print axioms LibAccDelIn.lw_uni
#print axioms LibAccDelIn.del_wires

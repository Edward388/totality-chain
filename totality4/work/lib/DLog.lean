/-
  lib/DLog.lean — T46 shared library, cycle 88: discrete logarithm function and the multiplicative characters built from it.

  Integral domain K (with decidable equality), at g ≠ 0 of order N:
    srch, dlog g N x          the first j among 0, 1, … with g^j = x (computable; arbitrary value if none)
    dlog_spec                 ∃ j < N, g^j = x ⇒ g^(dlog x) = x ∧ dlog x < N
    pw_inj                    i, j < N, g^i = g^j ⇒ i = j
    dlog_mul                  dlog (xy) = (dlog x + dlog y) mod N        (when x, y are powers of g)
    chi ζ x := ζ^(dlog x)     ζ any element of a commutative ring with ζ^N = 1
    chi_mul                   χ(xy) = χ(x) χ(y)
  For 𝔽_p use the g of PrimGen.gen_Fp (every x ≠ 0 is a power). (agent3 LANGLANDS "χ(x) = (−1)^k — needs cyclicity",
  agent1 FinCyclo "g^((q−1)/N)": a character of order N = ζ_N^(log x).)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PrimGen
import lib.Euler

namespace LibDLog
open DetChain LibRing LibOrd LibPrimGen

variable {R : Type} [DecidableEq R] (K : CRing R)

def srch (g x : R) : Nat → Nat → Nat
  | j, 0 => j
  | j, f + 1 => cond (decide (LibRing.pw K g j = x)) j (srch g x (j + 1) f)

def dlog (g : R) (N : Nat) (x : R) : Nat := srch K g x 0 N

theorem srch_spec (g x : R) : ∀ f j, (∃ i, j ≤ i ∧ i < j + f ∧ LibRing.pw K g i = x) →
    LibRing.pw K g (srch K g x j f) = x ∧ srch K g x j f < j + f
  | 0, j, ⟨i, h1, h2, _⟩ => absurd (Nat.lt_of_le_of_lt h1 h2) (by rw [show j + 0 = j by lib_nat]; exact Nat.lt_irrefl j)
  | f + 1, j, ⟨i, h1, h2, h3⟩ => by
    show LibRing.pw K g (cond (decide (LibRing.pw K g j = x)) j (srch K g x (j + 1) f)) = x ∧
      cond (decide (LibRing.pw K g j = x)) j (srch K g x (j + 1) f) < j + (f + 1)
    cases hd : decide (LibRing.pw K g j = x) with
    | true => exact ⟨of_decide_eq_true hd, Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (by
        show j + 1 ≤ j + (f + 1); exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le f)) j)⟩
    | false =>
      have hne : LibRing.pw K g j ≠ x := fun e => by rw [decide_eq_true e] at hd; exact Bool.noConfusion hd
      have hij : j + 1 ≤ i := by
        cases Nat.lt_or_eq_of_le h1 with
        | inl hl => exact hl
        | inr he => exact absurd (he ▸ h3) hne
      have ⟨r1, r2⟩ := srch_spec g x f (j + 1) ⟨i, hij, by rw [show j + 1 + f = j + (f + 1) by lib_nat]; exact h2, h3⟩
      exact ⟨r1, by rw [show j + (f + 1) = j + 1 + f by lib_nat]; exact r2⟩

theorem dlog_spec (g : R) (N : Nat) (x : R) (h : ∃ j, j < N ∧ LibRing.pw K g j = x) :
    LibRing.pw K g (dlog K g N x) = x ∧ dlog K g N x < N := by
  obtain ⟨j, hj, e⟩ := h
  have := srch_spec K g x N 0 ⟨j, Nat.zero_le j, by rw [show 0 + N = N by lib_nat]; exact hj, e⟩
  rw [show 0 + N = N by lib_nat] at this
  exact this

variable (hK : NoZD K)

include hK in
/-- Powers are injective below N. -/
theorem pw_inj {g : R} {N : Nat} (hg : g ≠ K.zero) (ho : IsOrd (LibSum.toSemi K) g N) {i j : Nat}
    (hi : i < N) (hj : j < N) (e : LibRing.pw K g i = LibRing.pw K g j) : i = j := by
  have hd := dist_pl K hK hg ho N (Nat.le_refl N)
  -- distinctness of pl at two positions: general lemma
  have key : ∀ n, n ≤ N → ∀ a b, a < n → b < n → a < b → LibRing.pw K g a ≠ LibRing.pw K g b := by
    intro n
    induction n with
    | zero => intro _ a _ ha; exact absurd ha (Nat.not_lt_zero a)
    | succ n ih =>
      intro hn a b ha hb hab
      have hdn := dist_pl K hK hg ho (n + 1) hn
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hb) with
      | inl hbn => exact ih (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hn)) a b (Nat.lt_trans hab hbn) hbn hab
      | inr hbe =>
        rw [hbe]
        intro e'
        have hmem : LibRing.pw K g a ∈ pl K g n := by
          have : ∀ m, a < m → LibRing.pw K g a ∈ pl K g m := by
            intro m
            induction m with
            | zero => intro h; exact absurd h (Nat.not_lt_zero a)
            | succ m ihm =>
              intro h
              cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
              | inl hl => exact List.Mem.tail _ (ihm hl)
              | inr he => rw [he]; exact List.Mem.head _
          exact this n (hbe ▸ hab)
        exact hdn.1 _ hmem e'
  cases Nat.lt_or_ge i j with
  | inl h => exact absurd e (key N (Nat.le_refl N) i j hi hj h)
  | inr h =>
    cases Nat.lt_or_eq_of_le h with
    | inl h' => exact absurd e.symm (key N (Nat.le_refl N) j i hj hi h')
    | inr h' => exact h'.symm

include hK in
/-- **dlog (xy) = (dlog x + dlog y) mod N.** -/
theorem dlog_mul {g : R} {N : Nat} (hg : g ≠ K.zero) (ho : IsOrd (LibSum.toSemi K) g N) (x y : R)
    (hx : ∃ j, j < N ∧ LibRing.pw K g j = x) (hy : ∃ j, j < N ∧ LibRing.pw K g j = y) :
    dlog K g N (K.mul x y) = LibMod.md N (dlog K g N x + dlog K g N y) := by
  have ⟨ex, _⟩ := dlog_spec K g N x hx
  have ⟨ey, _⟩ := dlog_spec K g N y hy
  have hpos := ho.1
  -- g^(md N s) = g^s
  have hmd : ∀ s, LibRing.pw K g (LibMod.md N s) = LibRing.pw K g s := by
    intro s
    conv => rhs; rw [LibMod.spec N s]
    rw [pw_add', show LibRing.pw K g (N * LibMod.dv N s) = K.one by
      rw [← LibPrimRoot.pw_eq]; exact (ord_dvd (LibSum.toSemi K) ho _).2 ⟨_, rfl⟩]
    lib_ring
  have hxy : ∃ j, j < N ∧ LibRing.pw K g j = K.mul x y :=
    ⟨LibMod.md N (dlog K g N x + dlog K g N y), LibMod.md_lt hpos _, by rw [hmd, pw_add', ex, ey]⟩
  have ⟨exy, lxy⟩ := dlog_spec K g N _ hxy
  apply pw_inj K hK hg ho lxy (LibMod.md_lt hpos _)
  rw [exy, hmd, pw_add', ex, ey]

/-! ## Characters -/

variable {L : Type} (K' : CRing L)

def chi (g : R) (N : Nat) (ζ : L) (x : R) : L := LibRing.pw K' ζ (dlog K g N x)

include hK in
/-- **χ(xy) = χ(x) χ(y).** -/
theorem chi_mul {g : R} {N : Nat} (hg : g ≠ K.zero) (ho : IsOrd (LibSum.toSemi K) g N) (ζ : L)
    (hζ : LibRing.pw K' ζ N = K'.one) (x y : R)
    (hx : ∃ j, j < N ∧ LibRing.pw K g j = x) (hy : ∃ j, j < N ∧ LibRing.pw K g j = y) :
    chi K K' g N ζ (K.mul x y) = K'.mul (chi K K' g N ζ x) (chi K K' g N ζ y) := by
  unfold chi
  have hmz : ∀ s, LibRing.pw K' ζ (LibMod.md N s) = LibRing.pw K' ζ s := by
    intro s
    conv => rhs; rw [LibMod.spec N s]
    rw [LibEuler.pw_add_r K' ζ, LibEuler.pw_mul_r K' ζ N, hζ, LibFermat.pw_one K']
    lib_ring
  rw [dlog_mul K hK hg ho x y hx hy, hmz, LibEuler.pw_add_r K' ζ]

end LibDLog

#print axioms LibDLog.dlog_spec
#print axioms LibDLog.pw_inj
#print axioms LibDLog.dlog_mul
#print axioms LibDLog.chi_mul

#print axioms LibDLog.srch_spec

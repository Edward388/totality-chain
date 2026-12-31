/-
  lib/PrimGen.lean — T46 shared library, cycle 87: powers of a primitive root give all units (discrete logarithm).

  Integral domain K, g ≠ 0, IsOrd g N, U a duplicate-free list of all nonzero elements, |U| = N; then
    pl g n                [g^{n−1}, …, g, 1]
    dist_pl               if n ≤ N then g^0, …, g^{n−1} are distinct   (g^j g^d = g^j ⇒ g^d = 1, contradicting 0 < d < N)
    gen_all               ∀ x ≠ 0, ∃ j < N, g^j = x       (otherwise x :: pl g N gives N + 1 elements in U — pigeonhole)
    gen_Fp                𝔽_p (p = 2m + 3): ∃ g, ∀ x ≠ 0, ∃ j < p − 1, g^j = x
  (agent3 LANGLANDS "χ(x) = (−1)^k — needs cyclicity", agent1 FinCyclo "g^((q−1)/N)": characters can be defined via the exponent j.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FpPrimRoot
import lib.Vieta3

namespace LibPrimGen
open DetChain LibRing LibSum LibOrd LibPoly LibDist

variable {R : Type} [DecidableEq R] (K : CRing R)

theorem mem_dec (x : R) : ∀ l : List R, x ∈ l ∨ ¬ x ∈ l
  | [] => Or.inr (fun h => nomatch h)
  | a :: l =>
    match decEq x a with
    | isTrue h => Or.inl (h ▸ List.Mem.head l)
    | isFalse h =>
      match mem_dec x l with
      | Or.inl hm => Or.inl (List.Mem.tail a hm)
      | Or.inr hn => Or.inr (fun hm => by
          cases hm with
          | head => exact h rfl
          | tail _ hm' => exact hn hm')

def pl (g : R) : Nat → List R
  | 0 => []
  | n + 1 => LibRing.pw K g n :: pl g n

theorem len_pl (g : R) : ∀ n, (pl K g n).length = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (len_pl g n)

theorem mem_pl (g : R) {x : R} : ∀ {n}, x ∈ pl K g n → ∃ j, j < n ∧ x = LibRing.pw K g j
  | 0, h => nomatch h
  | n + 1, h => by
    cases h with
    | head => exact ⟨n, Nat.lt_succ_self n, rfl⟩
    | tail _ h' => obtain ⟨j, hj, e⟩ := mem_pl g h'; exact ⟨j, Nat.lt_succ_of_lt hj, e⟩

theorem ex_add : ∀ {j n : Nat}, j < n → ∃ d, n = j + d + 1
  | j, 0, h => absurd h (Nat.not_lt_zero j)
  | j, n + 1, h => by
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
    | inl hl => obtain ⟨d, hd⟩ := ex_add hl; exact ⟨d + 1, by rw [hd]; lib_nat⟩
    | inr he => exact ⟨0, by rw [he]⟩

variable (hK : NoZD K)

include hK in
theorem pw_ne (g : R) (hg : g ≠ K.zero) : ∀ n, LibRing.pw K g n ≠ K.zero
  | 0, h => by
    apply hg
    calc g = K.mul K.one g := by lib_ring
      _ = K.mul K.zero g := by rw [show K.one = LibRing.pw K g 0 from rfl, h]
      _ = K.zero := by lib_ring
  | n + 1, h => by
    cases hK _ _ h with
    | inl h1 => exact pw_ne g hg n h1
    | inr h1 => exact hg h1

theorem pw_add' (g : R) (j : Nat) : ∀ d, LibRing.pw K g (j + d) = K.mul (LibRing.pw K g j) (LibRing.pw K g d)
  | 0 => by show LibRing.pw K g j = K.mul (LibRing.pw K g j) K.one; lib_ring
  | d + 1 => by
    show K.mul (LibRing.pw K g (j + d)) g = K.mul (LibRing.pw K g j) (K.mul (LibRing.pw K g d) g)
    rw [pw_add' g j d]; lib_ring

include hK in
theorem dist_pl {g : R} {N : Nat} (hg : g ≠ K.zero) (ho : IsOrd (LibSum.toSemi K) g N) :
    ∀ n, n ≤ N → Dist (pl K g n)
  | 0, _ => trivial
  | n + 1, hn => by
    refine ⟨fun b hb e => ?_, dist_pl hg ho n (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hn))⟩
    obtain ⟨j, hj, rfl⟩ := mem_pl K g hb
    obtain ⟨d, hd⟩ := ex_add hj
    -- g^j = g^n = g^j · g^(d+1)
    have e2 : K.mul (LibRing.pw K g j) (K.add (LibRing.pw K g (d + 1)) (K.neg K.one)) = K.zero := by
      have : LibRing.pw K g n = K.mul (LibRing.pw K g j) (LibRing.pw K g (d + 1)) := by
        rw [hd, show j + d + 1 = j + (d + 1) by lib_nat, pw_add']
      calc K.mul (LibRing.pw K g j) (K.add (LibRing.pw K g (d + 1)) (K.neg K.one))
          = K.add (K.mul (LibRing.pw K g j) (LibRing.pw K g (d + 1))) (K.neg (LibRing.pw K g j)) := by lib_ring
        _ = K.add (LibRing.pw K g n) (K.neg (LibRing.pw K g j)) := by rw [this]
        _ = K.add (LibRing.pw K g j) (K.neg (LibRing.pw K g j)) := by rw [e]
        _ = K.zero := by lib_ring
    have e3 := LibVieta.cancel_left K hK _ _ (pw_ne K hK g hg j) e2
    have e4 : LibRing.pw K g (d + 1) = K.one := by
      calc LibRing.pw K g (d + 1) = K.add (K.add (LibRing.pw K g (d + 1)) (K.neg K.one)) K.one := by lib_ring
        _ = K.add K.zero K.one := by rw [e3]
        _ = K.one := by lib_ring
    have hlt : d + 1 < N := by
      have : d + 1 ≤ n := by
        rw [hd, show j + d + 1 = (d + 1) + j by lib_nat]; exact Nat.le_add_right (d + 1) j
      exact Nat.lt_of_le_of_lt this (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hn)
    exact ho.2.2 (d + 1) (Nat.succ_le_succ (Nat.zero_le d)) hlt (by rw [LibPrimRoot.pw_eq]; exact e4)

include hK in
/-- **Powers of a primitive root are all the nonzero elements.** -/
theorem gen_all {g : R} {N : Nat} (hg : g ≠ K.zero) (ho : IsOrd (LibSum.toSemi K) g N)
    (U : List R) (hlen : U.length = N) (hall : ∀ x, x ≠ K.zero → x ∈ U)
    (x : R) (hx : x ≠ K.zero) : ∃ j, j < N ∧ LibRing.pw K g j = x := by
  cases mem_dec x (pl K g N) with
  | inl hm => obtain ⟨j, hj, e⟩ := mem_pl K g hm; exact ⟨j, hj, e.symm⟩
  | inr hn =>
    exfalso
    have hd : Dist (x :: pl K g N) := ⟨fun b hb e => hn (e ▸ hb), dist_pl K hK hg ho N (Nat.le_refl N)⟩
    have hsub : ∀ y, y ∈ x :: pl K g N → y ∈ U := by
      intro y hy
      cases hy with
      | head => exact hall x hx
      | tail _ hy' => obtain ⟨j, _, rfl⟩ := mem_pl K g hy'; exact hall _ (pw_ne K hK g hg j)
    have := sub_len _ _ hd hsub
    rw [hlen] at this
    show False
    have h2 : (x :: pl K g N).length = N + 1 := congrArg (· + 1) (len_pl K g N)
    rw [h2] at this
    exact Nat.lt_irrefl N (Nat.lt_of_lt_of_le (Nat.lt_succ_self N) this)

end LibPrimGen

namespace LibPrimGen
open LibMod LibEulerCrit LibZp LibFpPrimRoot

/-- **Generator of 𝔽_p.** -/
theorem gen_Fp (m : Nat) (hp : Prime1 (k m)) :
    ∃ g, ∀ x, x ≠ (znR (k m)).zero → ∃ j, j < k m ∧ LibRing.pw (znR (k m)) g j = x := by
  obtain ⟨g, hg, ho⟩ := prim_root_Fp m hp
  exact ⟨g, fun x hx => gen_all (znR (k m)) (zp_noZD (k m) hp) hg ho (unitsZ m)
    (len_unitsZ m) (fun y hy => mem_unitsZ m hy) x hx⟩

end LibPrimGen

#print axioms LibPrimGen.dist_pl
#print axioms LibPrimGen.gen_all
#print axioms LibPrimGen.gen_Fp

#print axioms LibPrimGen.mem_dec
#print axioms LibPrimGen.len_pl
#print axioms LibPrimGen.mem_pl
#print axioms LibPrimGen.ex_add
#print axioms LibPrimGen.pw_ne
#print axioms LibPrimGen.pw_add'

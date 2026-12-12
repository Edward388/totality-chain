/-
  lib/CastNChar.lean — T46 shared library: the prime field inside a ring of characteristic p. If castN K p = 0
  (p = k + 1 prime) and 1 ≠ 0, then 0, 1, …, p − 1 are distinct in K.
    castN_md      castN n = castN (n mod p)
    castN_ne      0 < m < p ⇒ castN m ≠ 0
    castN_inj     i + d + 1 < p ⇒ castN i ≠ castN (i + (d + 1))
    fpl n         [castN (n − 1), …, castN 0]
    mem_fpl       b ∈ fpl n ⇒ ∃ i < n, b = castN i
    dist_fpl      n ≤ p ⇒ fpl n has distinct entries
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtFrobInj

namespace LibCastNChar
open DetChain LibRing LibPoly LibMod

variable {R : Type} (K : CRing R) (k : Nat) (hc : castN K (k + 1) = K.zero)

include hc in
theorem castN_md (n : Nat) : castN K n = castN K (md (k + 1) n) := by
  have e : castN K n = castN K ((k + 1) * dv (k + 1) n + md (k + 1) n) := congrArg (castN K) (spec (k + 1) n)
  rw [e, LibBinom.castN_add, LibFrob.castN_mul, hc]
  generalize castN K (dv (k + 1) n) = u; generalize castN K (md (k + 1) n) = v; lib_ring

include hc in
/-- **0 < m < p ⇒ m ≠ 0 in K.** -/
theorem castN_ne (hp : LibZp.Prime1 k) (h10 : K.one ≠ K.zero) (m : Nat) (h0 : 0 < m) (hm : m < k + 1) :
    castN K m ≠ K.zero := by
  intro hz
  have hcop : ∀ d, d ∣ m → d ∣ k + 1 → d = 1 := by
    intro d d1 d2
    cases hp d d2 with
    | inl h1 => exact h1
    | inr hpd =>
      rw [hpd] at d1
      have := LibZp.zero_of_dvd_lt k hm d1
      rw [this] at h0; exact absurd h0 (Nat.lt_irrefl 0)
  obtain ⟨s, hs⟩ := LibCRT.inv_mod (pos k) hcop
  apply h10
  have e1 : castN K 1 = castN K (m * s) := by
    rw [castN_md K k hc 1, castN_md K k hc (m * s), hs]
  rw [LibFrob.castN_mul, hz] at e1
  have e2 : castN K 1 = K.one := by show K.add K.one K.zero = K.one; lib_ring
  rw [← e2, e1]; generalize castN K s = u; lib_ring

include hc in
theorem castN_inj (hp : LibZp.Prime1 k) (h10 : K.one ≠ K.zero) (i d : Nat) (h : i + (d + 1) < k + 1) :
    castN K i ≠ castN K (i + (d + 1)) := by
  intro e
  rw [LibBinom.castN_add] at e
  have hd : d + 1 < k + 1 := Nat.lt_of_le_of_lt (Nat.le_add_left (d + 1) i) h
  apply castN_ne K k hc hp h10 (d + 1) (Nat.zero_lt_succ d) hd
  have : castN K (d + 1) = K.add (K.add (castN K i) (castN K (d + 1))) (K.neg (castN K i)) := by
    generalize castN K i = u; generalize castN K (d + 1) = v; lib_ring
  rw [this, ← e]; generalize castN K i = u; lib_ring

/-- [castN (n − 1), …, castN 1, castN 0]. -/
def fpl : Nat → List R
  | 0 => []
  | n + 1 => castN K n :: fpl n

theorem len_fpl : ∀ n, (fpl K n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (len_fpl n)

theorem mem_fpl : ∀ (n : Nat) (b : R), b ∈ fpl K n → ∃ i, i < n ∧ b = castN K i
  | 0, _, h => nomatch h
  | n + 1, b, h => by
    cases h with
    | head => exact ⟨n, Nat.lt_succ_self n, rfl⟩
    | tail _ h' =>
      obtain ⟨i, hi, e⟩ := mem_fpl n b h'
      exact ⟨i, Nat.lt_succ_of_lt hi, e⟩

theorem castN_mem_fpl : ∀ (n i : Nat), i < n → castN K i ∈ fpl K n
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, h => by
    cases Nat.lt_or_ge i n with
    | inl hl => exact List.Mem.tail _ (castN_mem_fpl n i hl)
    | inr hg =>
      have : i = n := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      rw [this]; exact List.Mem.head _

include hc in
/-- **0, 1, …, n − 1 are distinct for n ≤ p.** -/
theorem dist_fpl (hp : LibZp.Prime1 k) (h10 : K.one ≠ K.zero) : ∀ n, n ≤ k + 1 → Dist (fpl K n)
  | 0, _ => trivial
  | n + 1, hn => by
    refine ⟨fun b hb => ?_, dist_fpl hp h10 n (Nat.le_of_succ_le hn)⟩
    obtain ⟨i, hi, e⟩ := mem_fpl K n b hb
    obtain ⟨d, hd⟩ := Nat.le.dest hi
    rw [e]
    have hn' : n = i + (d + 1) := by rw [← hd]; lib_nat
    rw [hn']
    exact castN_inj K k hc hp h10 i d (by rw [← hn']; exact hn)

end LibCastNChar

#print axioms LibCastNChar.castN_md
#print axioms LibCastNChar.castN_ne
#print axioms LibCastNChar.castN_inj
#print axioms LibCastNChar.len_fpl
#print axioms LibCastNChar.mem_fpl
#print axioms LibCastNChar.castN_mem_fpl
#print axioms LibCastNChar.dist_fpl

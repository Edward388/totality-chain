/-
  lib/acc/AccBitInj.lean — T46 shared library (round 509). Binary digits by md/dv: bitN s i is bit s of i
  (bitN 0 i = [i mod 2 = 1], bitN (s+1) i = bitN s (i div 2)); two numbers below 2^B with the same B low bits are
  equal (bit_inj). Used to index all 2^B Boolean vectors of a block in pigeonhole counts.
    bitN, dv2_lt, bit01, bit_inj
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ModN
namespace LibAccBitInj
set_option autoImplicit false
open LibMod

def bitN : Nat → Nat → Bool
  | 0, i => Nat.beq (md 2 i) 1
  | s + 1, i => bitN s (dv 2 i)

theorem dv2_lt (B i : Nat) (h : i < Nat.pow 2 B * 2) : dv 2 i < Nat.pow 2 B := by
  match Nat.lt_or_ge (dv 2 i) (Nat.pow 2 B) with
  | .inl l => exact l
  | .inr g =>
    exfalso
    have e := spec 2 i
    have h1 : 2 * Nat.pow 2 B ≤ 2 * dv 2 i := Nat.mul_le_mul_left 2 g
    have h2 : 2 * dv 2 i ≤ i := by
      have := Nat.le_add_right (2 * dv 2 i) (md 2 i)
      rw [← e] at this; exact this
    have h3 : Nat.pow 2 B * 2 ≤ i := by
      rw [Nat.mul_comm]; exact Nat.le_trans h1 h2
    exact Nat.lt_irrefl i (Nat.lt_of_lt_of_le h h3)

theorem bit01 (a a' : Nat) (ha : a < 2) (ha' : a' < 2) (h : Nat.beq a 1 = Nat.beq a' 1) : a = a' := by
  match a, a', ha, ha' with
  | 0, 0, _, _ => rfl
  | 1, 1, _, _ => rfl
  | 0, 1, _, _ => exact Bool.noConfusion h
  | 1, 0, _, _ => exact Bool.noConfusion h
  | k + 2, _, hk, _ => exact absurd hk (Nat.not_lt_of_le (Nat.le_add_left 2 k))
  | 0, k + 2, _, hk => exact absurd hk (Nat.not_lt_of_le (Nat.le_add_left 2 k))
  | 1, k + 2, _, hk => exact absurd hk (Nat.not_lt_of_le (Nat.le_add_left 2 k))

/-- **Equal low B bits and both below 2^B give equal numbers.** -/
theorem bit_inj : ∀ B i i', i < Nat.pow 2 B → i' < Nat.pow 2 B → (∀ s, s < B → bitN s i = bitN s i') → i = i'
  | 0, i, i', h, h', _ => by
    have a : i = 0 := Nat.le_antisymm (Nat.le_of_lt_succ h) (Nat.zero_le i)
    have b : i' = 0 := Nat.le_antisymm (Nat.le_of_lt_succ h') (Nat.zero_le i')
    rw [a, b]
  | B + 1, i, i', h, h', hs => by
    have m0 : md 2 i = md 2 i' :=
      bit01 _ _ (md_lt (by decide) i) (md_lt (by decide) i') (hs 0 (Nat.zero_lt_succ B))
    have d0 : dv 2 i = dv 2 i' :=
      bit_inj B (dv 2 i) (dv 2 i') (dv2_lt B i h) (dv2_lt B i' h') (fun s hsB => hs (s + 1) (Nat.succ_lt_succ hsB))
    rw [spec 2 i, spec 2 i', m0, d0]

end LibAccBitInj

#print axioms LibAccBitInj.dv2_lt
#print axioms LibAccBitInj.bit01
#print axioms LibAccBitInj.bit_inj

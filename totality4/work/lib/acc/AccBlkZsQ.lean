/-
  lib/acc/AccBlkZsQ.lean — T46 shared library, P vs NP cell 5' (round 458, wall W60: zero-sum blocks of size 1 mod q).
  For a prime q = k + 1 with B = (2r+1)(r+1) <= k, any k B vectors of length r (A i j, element i, coordinate j) have
  a subset whose sum vanishes mod 6 in every coordinate and whose size is 1 mod q (blk_zs_q). Proof: each of the k
  groups of B consecutive elements has a nonempty zero-sum subset (uflat, the flat form of AccUDav6.udav6) of size
  between 1 and B, hence nonzero mod q; AccCDCover.cd_cover picks groups whose sizes add up to 1 mod q. This is the
  block of the depth induction (AccDepBlk) with loss k B instead of 6^s 6u, for s = r large gates and q > B.
    sw_and, sw_one_le, sw_one_pos, uflat, xsel, blk_zs_q
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccOrDav
import lib.acc.AccCDCover
namespace LibAccBlkZsQ
set_option autoImplicit false
open LibMod
open LibAccMod2Affine (sw sw_congr)
open LibAccDepModP (natS)
open LibAccOrDav (sw_false sw_natS sw_blocks xB xB_at natS_eq dc_term)

theorem sw_and (a : Nat → Nat) (b : Bool) (y : Nat → Bool) (L : Nat) :
    sw a (fun t => b && y t) L = cond b (sw a y L) 0 := by
  cases b
  · exact (sw_congr a _ (fun _ => false) L (fun _ _ => rfl)).trans (sw_false a L)
  · exact sw_congr a _ y L (fun _ _ => rfl)

theorem sw_one_le (y : Nat → Bool) : ∀ L, sw (fun _ => 1) y L ≤ L
  | 0 => Nat.le_refl 0
  | L + 1 => Nat.add_le_add (sw_one_le y L) (LibAccCDCover.cond_le (y L))

theorem sw_one_pos (y : Nat → Bool) : ∀ L i, i < L → y i = true → 1 ≤ sw (fun _ => 1) y L
  | 0, i, h, _ => absurd h (Nat.not_lt_zero i)
  | L + 1, i, h, hy => by
    show 1 ≤ sw (fun _ => 1) y L + cond (y L) 1 0
    match Nat.lt_or_ge i L with
    | .inl l => exact Nat.le_trans (sw_one_pos y L i l hy) (Nat.le_add_right _ _)
    | .inr g =>
      have e : i = L := Nat.le_antisymm (Nat.le_of_lt_succ h) g
      rw [← e, hy]; exact Nat.le_add_left 1 _

/-- **Flat quadratic Davenport mod 6: (2r+1)(r+1) vectors have a nonempty zero-sum subset.** -/
theorem uflat (r : Nat) (A : Nat → Nat → Nat) :
    ∃ y : Nat → Bool, (∀ j, j < r → md 6 (sw (fun i => A i j) y ((2 * r + 1) * (r + 1))) = 0) ∧
      ∃ i, i < (2 * r + 1) * (r + 1) ∧ y i = true := by
  obtain ⟨C, d, hC, hd, ⟨b0, hb0, hdb, t0, ht0, hct⟩, hz⟩ := LibAccUDav6.udav6 r A
  let bx : Nat → Nat → Bool := fun b t => !(Nat.beq (d b * C b t) 0)
  have d01 : ∀ b, d b = 0 ∨ d b = 1 := fun b => by
    match d b, hd b with
    | 0, _ => exact Or.inl rfl
    | 1, _ => exact Or.inr rfl
    | k + 2, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left 2 k))
  have c01 : ∀ b, b < 2 * r + 1 → ∀ t, C b t = 0 ∨ C b t = 1 := fun b hb t => by
    match C b t, hC b hb t with
    | 0, _ => exact Or.inl rfl
    | 1, _ => exact Or.inr rfl
    | k + 2, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left 2 k))
  refine ⟨xB r (2 * r + 1) bx, ?_, b0 * (r + 1) + t0, ?_, ?_⟩
  · intro j hj
    rw [sw_blocks]
    have blk : ∀ b, b < 2 * r + 1 →
        sw (fun t => A (b * (r + 1) + t) j) (fun t => xB r (2 * r + 1) bx (b * (r + 1) + t)) (r + 1)
          = d b * natS (fun t => C b t * A (b * (r + 1) + t) j) (LibSum.rng (r + 1)) := by
      intro b hb
      rw [sw_congr _ _ (fun t => bx b t) (r + 1) (fun t ht => xB_at r (2 * r + 1) bx b t hb ht), sw_natS,
        LibAccOrDav.natS_mul]
      apply natS_eq
      intro t _
      exact dc_term (d b) (C b t) _ (d01 b) (c01 b hb t)
    rw [natS_eq _ _ (2 * r + 1) blk]
    exact hz j hj
  · have h1 : b0 * (r + 1) + t0 < (b0 + 1) * (r + 1) := by
      rw [Nat.succ_mul]; exact Nat.add_lt_add_left ht0 _
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ hb0)
  · rw [xB_at r (2 * r + 1) bx b0 t0 hb0 ht0]
    show (!(Nat.beq (d b0 * C b0 t0) 0)) = true
    rcases d01 b0 with e | e
    · exact absurd e hdb
    rcases c01 b0 hb0 t0 with f | f
    · exact absurd f hct
    rw [e, f]; rfl

/-- group of i: e picks groups, Y g the subset inside group g. -/
def xsel (B : Nat) (e : Nat → Bool) (Y : Nat → Nat → Bool) (i : Nat) : Bool := e (dv B i) && Y (dv B i) (md B i)

/-- **Zero-sum subsets of size 1 mod a prime q > (2r+1)(r+1).** -/
theorem blk_zs_q (k : Nat) (hp : LibZp.Prime1 k) (r : Nat) (hB : (2 * r + 1) * (r + 1) ≤ k) (A : Nat → Nat → Nat) :
    ∃ x : Nat → Bool, (∀ j, j < r → md 6 (sw (fun i => A i j) x (k * ((2 * r + 1) * (r + 1)))) = 0) ∧
      md (k + 1) (sw (fun _ => 1) x (k * ((2 * r + 1) * (r + 1)))) = md (k + 1) 1 := by
  obtain ⟨Y, hY⟩ := LibAccSDav6.famT (fun g (y : Nat → Bool) =>
      (∀ j, j < r → md 6 (sw (fun i => A (g * ((2 * r + 1) * (r + 1)) + i) j) y ((2 * r + 1) * (r + 1))) = 0) ∧
      ∃ i, i < (2 * r + 1) * (r + 1) ∧ y i = true)
    (fun g => uflat r (fun i j => A (g * ((2 * r + 1) * (r + 1)) + i) j)) (fun _ => false) k
  have Bpos : 0 < (2 * r + 1) * (r + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hf : ∀ g, g < k → md (k + 1) (sw (fun _ => 1) (Y g) ((2 * r + 1) * (r + 1))) ≠ 0 := by
    intro g hg
    obtain ⟨i, hi, hy⟩ := (hY g hg).2
    have p := sw_one_pos (Y g) _ i hi hy
    have u := sw_one_le (Y g) ((2 * r + 1) * (r + 1))
    rw [md_of_lt (pos k) (Nat.lt_of_le_of_lt (Nat.le_trans u hB) (Nat.lt_succ_self k))]
    exact Nat.ne_of_gt p
  obtain ⟨e, he⟩ := LibAccCDCover.cd_cover k hp (fun g => sw (fun _ => 1) (Y g) ((2 * r + 1) * (r + 1))) hf 1
  have hx : ∀ g t, t < (2 * r + 1) * (r + 1) →
      xsel ((2 * r + 1) * (r + 1)) e Y (g * ((2 * r + 1) * (r + 1)) + t) = (e g && Y g t) := by
    intro g t ht
    have hu := md_unique ht (show g * ((2 * r + 1) * (r + 1)) + t = (2 * r + 1) * (r + 1) * g + t by lib_nat)
    show (e (dv _ _) && Y (dv _ _) (md _ _)) = _
    rw [hu.1, hu.2]
  refine ⟨xsel ((2 * r + 1) * (r + 1)) e Y, ?_, ?_⟩
  · intro j hj
    rw [sw_blocks]
    have c := LibAccSDav6.natS_cong 6 (by decide)
      (fun g => sw (fun t => A (g * ((2 * r + 1) * (r + 1)) + t) j)
        (fun t => xsel ((2 * r + 1) * (r + 1)) e Y (g * ((2 * r + 1) * (r + 1)) + t)) ((2 * r + 1) * (r + 1)))
      (fun _ => 0) k (fun g hg => by
      show md 6 (sw _ (fun t => xsel ((2 * r + 1) * (r + 1)) e Y (g * ((2 * r + 1) * (r + 1)) + t)) _) = md 6 0
      rw [sw_congr _ _ (fun t => e g && Y g t) _ (fun t ht => hx g t ht), sw_and]
      cases hE : e g
      · rfl
      · show md 6 (sw _ (Y g) _) = md 6 0
        rw [(hY g hg).1 j hj]; rfl)
    rw [c, LibAccSDav6.natS_zero]; rfl
  · rw [sw_blocks, ← he, sw_natS]
    rw [natS_eq _ (fun t => cond (e t) (sw (fun _ => 1) (Y t) ((2 * r + 1) * (r + 1))) 0) k (fun g _ => by
      show sw _ (fun t => xsel ((2 * r + 1) * (r + 1)) e Y (g * ((2 * r + 1) * (r + 1)) + t)) _ = _
      rw [sw_congr _ _ (fun t => e g && Y g t) _ (fun t ht => hx g t ht), sw_and])]

end LibAccBlkZsQ

#print axioms LibAccBlkZsQ.sw_and
#print axioms LibAccBlkZsQ.sw_one_le
#print axioms LibAccBlkZsQ.sw_one_pos
#print axioms LibAccBlkZsQ.uflat
#print axioms LibAccBlkZsQ.blk_zs_q

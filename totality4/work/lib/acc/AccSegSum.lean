import lib.acc.AccSumMask
import lib.acc.AccSignMod5
import lib.acc.AccKillT
/-
  lib/acc/AccSegSum.lean — T46 shared library, P vs NP cell 5' (round 354, wall W58: linear D5, piece G4a).
  Segment sums. Front and back recursion of sums agree (sw_front, sw_coef); the mask sums of AccSumMask over the
  vectors vec j = (gA_0 j, …, gA_{s-1} j) of a segment c, …, c + L − 1 are window sums (sumM_sw, cntM_sw); the
  balance identity Σ[b1] f + Σ[b2 ∧ ¬b1] f = Σ[b1 ∧ ¬b2] f + Σ[b2] f (sw4id) turns equal mask sums mod 6 into balanced
  signed blocks (bal6) and counts different mod 5 into signed size ≢ 0 mod 5 (sz5); a block map with β j = j / L and
  E false beyond W windows gives block sums = window sums (hit_id, seg_fib).
    sw_front, sw_coef, mkV, nth_mkV, vl, len_vl, nthB, sumM_sw, cntM_sw, sw4id, bal6, sz5, hit_id, seg_fib
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccSegSum
open LibMod
open LibAccMod2Affine (sw)
open LibAccBlocks (fibN)
open LibAccCompress (winS fib_shift)
open LibAccKillT (hitI fib_winI hit_none sw_allF)
open LibAccSumMask (nthN sumM cntM)
open LibAccSignBlk (md6_cancel)

theorem sw_front (a : Nat → Nat) (x : Nat → Bool) : ∀ L,
    sw a x (L + 1) = cond (x 0) (a 0) 0 + sw (fun t => a (t + 1)) (fun t => x (t + 1)) L
  | 0 => by show 0 + cond (x 0) (a 0) 0 = cond (x 0) (a 0) 0 + 0; rw [Nat.zero_add, Nat.add_zero]
  | L + 1 => by
    show sw a x (L + 1) + cond (x (L + 1)) (a (L + 1)) 0
      = cond (x 0) (a 0) 0 + (sw (fun t => a (t + 1)) (fun t => x (t + 1)) L + cond (x (L + 1)) (a (L + 1)) 0)
    rw [sw_front a x L, Nat.add_assoc]

theorem sw_coef (a a' : Nat → Nat) (x : Nat → Bool) : ∀ L, (∀ t, t < L → a t = a' t) → sw a x L = sw a' x L
  | 0, _ => rfl
  | L + 1, h => by
    show sw a x L + cond (x L) (a L) 0 = sw a' x L + cond (x L) (a' L) 0
    rw [sw_coef a a' x L (fun t ht => h t (Nat.lt_succ_of_lt ht)), h L (Nat.lt_succ_self L)]

/-- [f 0, …, f (s − 1)]. -/
def mkV : Nat → (Nat → Nat) → List Nat
  | 0, _ => []
  | s + 1, f => f 0 :: mkV s (fun i => f (i + 1))

theorem nth_mkV : ∀ (s : Nat) (f : Nat → Nat) (i : Nat), i < s → nthN (mkV s f) i = f i
  | 0, _, i, h => absurd h (Nat.not_lt_zero i)
  | _ + 1, _, 0, _ => rfl
  | s + 1, f, i + 1, h => nth_mkV s (fun i => f (i + 1)) i (Nat.lt_of_succ_lt_succ h)

/-- the vectors of the segment c, …, c + L − 1. -/
def vl (s : Nat) (A : Nat → Nat → Nat) (c : Nat) : Nat → List (List Nat)
  | 0 => []
  | L + 1 => mkV s (fun i => A i c) :: vl s A (c + 1) L

theorem len_vl (s : Nat) (A : Nat → Nat → Nat) : ∀ L c, (vl s A c L).length = L
  | 0, _ => rfl
  | L + 1, c => by show (vl s A (c + 1) L).length + 1 = L + 1; rw [len_vl s A L (c + 1)]

def nthB : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: m, i + 1 => nthB m i

/-- **Mask sums are window sums.** -/
theorem sumM_sw (s : Nat) (A : Nat → Nat → Nat) (i : Nat) (hi : i < s) : ∀ L c (m : List Bool), m.length = L →
    sumM i (vl s A c L) m = sw (fun t => A i (c + t)) (fun t => nthB m t) L
  | 0, _, [], _ => rfl
  | 0, _, _ :: _, h => nomatch h
  | _ + 1, _, [], h => nomatch h
  | L + 1, c, b :: m, h => by
    rw [sw_front]
    show cond b (nthN (mkV s (fun i => A i c)) i) 0 + sumM i (vl s A (c + 1) L) m = cond b (A i (c + 0)) 0 + _
    rw [nth_mkV s _ i hi, sumM_sw s A i hi L (c + 1) m (Nat.succ.inj h), Nat.add_zero]
    exact congrArg _ (sw_coef _ _ _ L (fun t _ => by show A i (c + 1 + t) = A i (c + (t + 1)); rw [show c + 1 + t = c + (t + 1) by lib_nat]))

theorem cntM_sw : ∀ L (m : List Bool), m.length = L → cntM m = sw (fun _ => 1) (fun t => nthB m t) L
  | 0, [], _ => rfl
  | 0, _ :: _, h => nomatch h
  | _ + 1, [], h => nomatch h
  | L + 1, b :: m, h => by
    rw [sw_front]
    show cond b 1 0 + cntM m = cond b 1 0 + _
    rw [cntM_sw L m (Nat.succ.inj h)]
    rfl

/-- **Balance identity.** -/
theorem sw4id (f : Nat → Nat) (b1 b2 : Nat → Bool) : ∀ L,
    sw f b1 L + sw f (fun t => b2 t && !b1 t) L = sw f (fun t => b1 t && !b2 t) L + sw f b2 L
  | 0 => rfl
  | L + 1 => by
    show sw f b1 L + cond (b1 L) (f L) 0 + (sw f (fun t => b2 t && !b1 t) L + cond (b2 L && !b1 L) (f L) 0)
      = sw f (fun t => b1 t && !b2 t) L + cond (b1 L && !b2 L) (f L) 0 + (sw f b2 L + cond (b2 L) (f L) 0)
    have ih := sw4id f b1 b2 L
    generalize sw f b1 L = P1 at ih ⊢
    generalize sw f (fun t => b2 t && !b1 t) L = P2 at ih ⊢
    generalize sw f (fun t => b1 t && !b2 t) L = P3 at ih ⊢
    generalize sw f b2 L = P4 at ih ⊢
    generalize f L = F
    cases b1 L <;> cases b2 L
    · show P1 + 0 + (P2 + 0) = P3 + 0 + (P4 + 0); exact ih
    · show P1 + 0 + (P2 + F) = P3 + 0 + (P4 + F)
      rw [show P1 + 0 + (P2 + F) = (P1 + P2) + F by lib_nat, ih]; lib_nat
    · show P1 + F + (P2 + 0) = P3 + F + (P4 + 0)
      rw [show P1 + F + (P2 + 0) = (P1 + P2) + F by lib_nat, ih]; lib_nat
    · show P1 + F + (P2 + 0) = P3 + 0 + (P4 + F)
      rw [show P1 + F + (P2 + 0) = (P1 + P2) + F by lib_nat, ih]; lib_nat

/-- **Equal mask sums mod 6 give balanced signed blocks.** -/
theorem bal6 (f : Nat → Nat) (b1 b2 : Nat → Bool) (L : Nat) (h : md 6 (sw f b1 L) = md 6 (sw f b2 L)) :
    md 6 (sw f (fun t => b2 t && !b1 t) L) = md 6 (sw f (fun t => b1 t && !b2 t) L) :=
  md6_cancel _ _ _ _ (by rw [Nat.add_comm, sw4id f b1 b2 L, Nat.add_comm]) h

/-- **Counts different mod 5 give signed size ≢ 0 mod 5.** -/
theorem sz5 (b1 b2 : Nat → Bool) (L : Nat)
    (h : md 5 (sw (fun _ => 1) b1 L) ≠ md 5 (sw (fun _ => 1) b2 L)) :
    md 5 (sw (fun _ => 1) (fun t => b1 t && !b2 t) L + 4 * sw (fun _ => 1) (fun t => b2 t && !b1 t) L) ≠ 0 := by
  intro z
  apply h
  have e := sw4id (fun _ => 1) b1 b2 L
  generalize sw (fun _ => 1) b1 L = C1 at e ⊢
  generalize sw (fun _ => 1) b2 L = C2 at e ⊢
  generalize sw (fun _ => 1) (fun t => b1 t && !b2 t) L = N at e z
  generalize sw (fun _ => 1) (fun t => b2 t && !b1 t) L = P at e z
  have e2 : C1 + 5 * P = N + 4 * P + C2 := by
    rw [show C1 + 5 * P = (C1 + P) + 4 * P by lib_nat, e]; lib_nat
  rw [← md_add_mul (by decide : 0 < 5) C1 P, e2, md_add (by decide : 0 < 5) (N + 4 * P) C2, z, Nat.zero_add,
    md_md (by decide : 0 < 5)]

theorem hit_id (g : Nat → Nat) (k : Nat) : ∀ W, k < W → hitI (fun _ => true) (fun w => w) g k W = g k
  | 0, h => absurd h (Nat.not_lt_zero k)
  | W + 1, h => by
    show hitI (fun _ => true) (fun w => w) g k W + cond (true && Nat.beq W k) (g W) 0 = g k
    match Nat.lt_or_ge k W with
    | .inl l =>
      rw [hit_id g k W l, LibAccMod2Affine.beq_ne (Nat.ne_of_gt l)]; rfl
    | .inr l =>
      have e : k = W := Nat.le_antisymm (Nat.le_of_lt_succ h) l
      rw [hit_none _ _ g k W (fun w hw => e ▸ Nat.ne_of_lt hw), e, LibMod.beq_self]
      exact Nat.zero_add _

/-- **Block sums of the window map are window sums.** -/
theorem seg_fib (L W e : Nat) (E : Nat → Bool) (hE : ∀ t, E (L * W + t) = false) (a : Nat → Nat) (g : Nat)
    (hg : g < W) : fibN E (fun j => dv L j) a (L * W + e) g = winS L E a g := by
  rw [fib_shift, sw_allF _ _ e (fun t _ => by rw [hE t]; rfl), Nat.add_zero]
  exact (fib_winI L (fun _ => true) E (fun w => w) a g W).trans (hit_id _ g W hg)

end LibAccSegSum

#print axioms LibAccSegSum.sw_front
#print axioms LibAccSegSum.sw_coef
#print axioms LibAccSegSum.nth_mkV
#print axioms LibAccSegSum.len_vl
#print axioms LibAccSegSum.sumM_sw
#print axioms LibAccSegSum.cntM_sw
#print axioms LibAccSegSum.sw4id
#print axioms LibAccSegSum.bal6
#print axioms LibAccSegSum.sz5
#print axioms LibAccSegSum.hit_id
#print axioms LibAccSegSum.seg_fib

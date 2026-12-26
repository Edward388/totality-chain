/-
  lib/acc/AccSubPeriod.lean — T46 shared library, P vs NP cell 5' (round 737). **The high-degree coefficients of a
  mod-6 count gate are periodic, and every window of 4 consecutive degrees >= 6 meets a nonzero one.** For g with
  g (w + 6) = g w: sub (k + 6) g = sub k (Tf g) with Tf g w = g (w + 2) xor g (w + 4) (sub_add6), Tf is idempotent on
  such g (Tf_idem), hence sub (6 (q + 1) + r) g = sub r (Tf g) (sub_high). For the 60 non-affine gate functions
  Fm m c = bit (c mod 6) of m (mod via LibMod.md) (m < 64, m not in {0, 21, 42, 63}): every M >= 9 has a degree d in [M - 3, M] with
  sub d (Fm m) = true (window). Used for the top-degree partner argument of the n^{4/3} wire bound (5' round 736).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDegPartner
import lib.acc.AccLucasCoef
namespace LibAccSubPeriod
set_option autoImplicit false
open LibAccSubXor (sub sub_congr')
open LibAccLucasCoef (hb and_l and_r)

def D2 (g : Nat → Bool) : Nat → Bool := fun w => xor (g w) (g (w + 2))

theorem sub_add2 (k : Nat) (g : Nat → Bool) : sub (k + 2) g = sub k (D2 g) := by
  show sub k (fun w => xor (xor (g w) (g (w + 1))) (xor (g (w + 1)) (g (w + 1 + 1)))) = sub k (D2 g)
  exact sub_congr' k _ _ (fun w => by
    show xor (xor (g w) (g (w + 1))) (xor (g (w + 1)) (g (w + 2))) = xor (g w) (g (w + 2))
    cases g w <;> cases g (w + 1) <;> cases g (w + 2) <;> rfl)

def Tf (g : Nat → Bool) : Nat → Bool := fun w => xor (g (w + 2)) (g (w + 4))

theorem sub_add6 (k : Nat) (g : Nat → Bool) (hp : ∀ w, g (w + 6) = g w) : sub (k + 6) g = sub k (Tf g) := by
  show sub (k + 4 + 2) g = sub k (Tf g)
  rw [sub_add2, show k + 4 = k + 2 + 2 from rfl, sub_add2, sub_add2]
  exact sub_congr' k _ _ (fun w => by
    show xor (xor (xor (g w) (g (w + 2))) (xor (g (w + 2)) (g (w + 2 + 2))))
        (xor (xor (g (w + 2)) (g (w + 2 + 2))) (xor (g (w + 2 + 2)) (g (w + 2 + 2 + 2)))) = xor (g (w + 2)) (g (w + 4))
    rw [show w + 2 + 2 + 2 = w + 6 from rfl, hp w, show w + 2 + 2 = w + 4 from rfl]
    cases g w <;> cases g (w + 2) <;> cases g (w + 4) <;> rfl)

theorem Tf_per (g : Nat → Bool) (hp : ∀ w, g (w + 6) = g w) : ∀ w, Tf g (w + 6) = Tf g w := fun w => by
  show xor (g (w + 6 + 2)) (g (w + 6 + 4)) = xor (g (w + 2)) (g (w + 4))
  rw [show w + 6 + 2 = w + 2 + 6 from rfl, show w + 6 + 4 = w + 4 + 6 from rfl, hp, hp]

theorem Tf_idem (g : Nat → Bool) (hp : ∀ w, g (w + 6) = g w) : ∀ w, Tf (Tf g) w = Tf g w := fun w => by
  show xor (xor (g (w + 2 + 2)) (g (w + 2 + 4))) (xor (g (w + 4 + 2)) (g (w + 4 + 4))) = xor (g (w + 2)) (g (w + 4))
  rw [show w + 2 + 2 = w + 4 from rfl, show w + 2 + 4 = w + 6 from rfl, show w + 4 + 2 = w + 6 from rfl,
    show w + 4 + 4 = w + 2 + 6 from rfl, hp w, hp (w + 2)]
  cases g w <;> cases g (w + 2) <;> cases g (w + 4) <;> rfl

theorem sub_high (g : Nat → Bool) (hp : ∀ w, g (w + 6) = g w) : ∀ q r, sub (6 * (q + 1) + r) g = sub r (Tf g)
  | 0, r => by rw [show 6 * (0 + 1) + r = r + 6 by rw [Nat.add_comm], sub_add6 r g hp]
  | q + 1, r => by
    rw [show 6 * (q + 1 + 1) + r = (6 * (q + 1) + r) + 6 by
      rw [Nat.mul_succ, Nat.add_right_comm], sub_add6 _ g hp, sub_high (Tf g) (Tf_per g hp) q r]
    exact sub_congr' r _ _ (Tf_idem g hp)

def Fm (m : Nat) : Nat → Bool := fun c => hb m (LibMod.md 6 c)

theorem Fm_per (m : Nat) : ∀ w, Fm m (w + 6) = Fm m w := fun w => by
  show hb m (LibMod.md 6 (w + 6)) = hb m (LibMod.md 6 w)
  rw [show w + 6 = w + 6 * 1 from rfl, LibMod.md_add_mul (by decide : 0 < 6) w 1]

def bT (m t : Nat) : Bool := sub t (Tf (Fm m))

def affine (m : Nat) : Bool := Nat.beq m 0 || Nat.beq m 21 || Nat.beq m 42 || Nat.beq m 63

def win (m s : Nat) : Bool := bT m s || bT m (s + 1) || bT m (s + 2) || bT m (s + 3)

def chk (m : Nat) : Bool :=
  affine m || (win m 0 && win m 1 && win m 2 && win m 3 && win m 4 && win m 5)

def allChk : Nat → Bool
  | 0 => true
  | k + 1 => chk k && allChk k

theorem allChk_64 : allChk 64 = true := rfl

theorem allChk_spec : ∀ k, allChk k = true → ∀ m, m < k → chk m = true
  | 0, _, m, hm => absurd hm (Nat.not_lt_zero m)
  | k + 1, h, m, hm => by
    cases Nat.lt_or_ge m k with
    | inl hl => exact allChk_spec k (and_r h) m hl
    | inr hg =>
      have e : m = k := Nat.le_antisymm (Nat.le_of_lt_succ hm) hg
      rw [e]; exact and_l h

theorem win_of (m : Nat) (hm : m < 64) (ha : affine m = false) : ∀ s, s < 6 → win m s = true := by
  have c := allChk_spec 64 allChk_64 m hm
  have c' : (affine m || (win m 0 && win m 1 && win m 2 && win m 3 && win m 4 && win m 5)) = true := c
  rw [ha, Bool.false_or] at c'
  intro s hs
  match s, hs with
  | 0, _ => exact and_l (and_l (and_l (and_l (and_l c'))))
  | 1, _ => exact and_r (and_l (and_l (and_l (and_l c'))))
  | 2, _ => exact and_r (and_l (and_l (and_l c')))
  | 3, _ => exact and_r (and_l (and_l c'))
  | 4, _ => exact and_r (and_l c')
  | 5, _ => exact and_r c'
  | s + 6, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left 6 s))

/-- **Every window of 4 consecutive degrees >= 6 meets a nonzero coefficient (non-affine gates).** -/
theorem window (m : Nat) (hm : m < 64) (ha : affine m = false) (M : Nat) (hM : 9 ≤ M) :
    ∃ d, M ≤ d + 3 ∧ d ≤ M ∧ sub d (Fm m) = true := by
  obtain ⟨e, he⟩ := Nat.le.dest hM
  have dm := (LibMod.spec 6 e).symm
  have sl : LibMod.md 6 e < 6 := LibMod.md_lt (by decide : 0 < 6) e
  have w := win_of m hm ha (LibMod.md 6 e) sl
  generalize LibMod.dv 6 e = q at dm
  generalize LibMod.md 6 e = s at dm sl w
  -- M = 9 + e = 6 * (q + 1) + s + 3
  have hMe : M = 6 * (q + 1) + s + 3 := by
    rw [← he, ← dm]
    show 9 + (6 * q + s) = 6 * q + 6 + s + 3
    generalize 6 * q = A
    lib_nat
  have pick : ∀ j, j ≤ 3 → bT m (s + j) = true → ∃ d, M ≤ d + 3 ∧ d ≤ M ∧ sub d (Fm m) = true := by
    intro j hj hb'
    refine ⟨6 * (q + 1) + (s + j), ?_, ?_, ?_⟩
    · rw [hMe]
      exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_add_right s j) _) 3
    · rw [hMe, Nat.add_assoc (6 * (q + 1)) s 3]
      exact Nat.add_le_add_left (Nat.add_le_add_left hj s) _
    · rw [sub_high (Fm m) (Fm_per m) q (s + j)]; exact hb'
  have w' : (bT m s || bT m (s + 1) || bT m (s + 2) || bT m (s + 3)) = true := w
  cases a0 : bT m s
  · cases a1 : bT m (s + 1)
    · cases a2 : bT m (s + 2)
      · cases a3 : bT m (s + 3)
        · rw [a0, a1, a2, a3] at w'; exact Bool.noConfusion w'
        · exact pick 3 (Nat.le_refl 3) a3
      · exact pick 2 (by decide) a2
    · exact pick 1 (by decide) a1
  · exact pick 0 (Nat.zero_le 3) (by rw [Nat.add_zero]; exact a0)

end LibAccSubPeriod

#print axioms LibAccSubPeriod.D2
#print axioms LibAccSubPeriod.sub_add2
#print axioms LibAccSubPeriod.Tf
#print axioms LibAccSubPeriod.sub_add6
#print axioms LibAccSubPeriod.Tf_per
#print axioms LibAccSubPeriod.Tf_idem
#print axioms LibAccSubPeriod.sub_high
#print axioms LibAccSubPeriod.Fm
#print axioms LibAccSubPeriod.Fm_per
#print axioms LibAccSubPeriod.bT
#print axioms LibAccSubPeriod.affine
#print axioms LibAccSubPeriod.win
#print axioms LibAccSubPeriod.chk
#print axioms LibAccSubPeriod.allChk
#print axioms LibAccSubPeriod.allChk_64
#print axioms LibAccSubPeriod.allChk_spec
#print axioms LibAccSubPeriod.win_of
#print axioms LibAccSubPeriod.window

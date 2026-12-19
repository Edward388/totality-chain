/-
  lib/SU2LevelEven.lean — T46 shared library: at odd level k = 2p + 1 the genus g count is 2^g times the count with even
  labels only, for every p and every g (lib/SU2LevelHandle, lib/SU2LevelLow).
    sN_eo          Σ_(n<2M) f n = Σ_(a<M) f (2a) + Σ_(a<M) f (2a + 1)
    F4_cur         j + j' = k  ->  F4 k i j j n = F4 k i j' j' n
    Fe, He, Hpe, Ze    four-point numbers, handle matrix, its powers and the genus g count with labels 0, 2, ..., 2p
    Hd_even        Hd (2p+1) (2c) n = 2 He p (2c) n
    Hp_even        Hp (2p+1) g (2c) n = 2^g Hpe p g (2c) n
    Zg_even        Zg (2p+1) g = 2^g Ze p g
    Ze_one, Ze_two 2 Ze p 1 = 2p + 2,  4 Ze p 2 = C(2p + 4, 3)
    fib_rec        Ze 1 (g+2) + 5 Ze 1 g = 5 Ze 1 (g+1)       (labels 0, 2 at level 3)
    three_rec      Zg 3 (g+2) + 20 Zg 3 g = 10 Zg 3 (g+1)
    even_check     Ze 1 g = 1, 2, 5, 15, 50 for g = 0, ..., 4
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2LevelLow

namespace LibSU2LevelEven
open LibSU2WalkImages LibSU2PathCK LibSU2LevelMoments LibSU2LevelCG LibSU2LevelRing LibSU2LevelCur LibSU2LevelSym
  LibSU2LevelFree LibSU2LevelRow LibSU2LevelChain LibSU2LevelHandle LibSU2LevelLow

/-- **Even and odd terms of a sum.** -/
theorem sN_eo (f : Nat → Nat) : ∀ M, sN f (M + M) = sN (fun a => f (a + a)) M + sN (fun a => f (a + a + 1)) M
  | 0 => rfl
  | M + 1 => by
    rw [show M + 1 + (M + 1) = (M + M) + 1 + 1 by lib_nat]
    show sN f (M + M) + f (M + M) + f (M + M + 1) = sN (fun a => f (a + a)) M + f (M + M) + (sN (fun a => f (a + a + 1)) M + f (M + M + 1))
    rw [sN_eo f M]
    generalize sN (fun a => f (a + a)) M = x; generalize sN (fun a => f (a + a + 1)) M = y
    generalize f (M + M) = z; generalize f (M + M + 1) = w; lib_nat

/-- Reversal of a finite sum. -/
theorem sN_rev (f h : Nat → Nat) (k : Nat) (e : ∀ n n', n + n' = k → h n = f n') : sN h (k + 1) = sN f (k + 1) := by
  have r := sN_rel f (k + 1) (fun _ => 0) h (fun n n' hh => by rw [Nat.zero_add, e n n' (Nat.succ.inj hh)])
  rw [← r, sN_zero (fun _ => 0) (k + 1) (fun _ _ => rfl), Nat.zero_add]

/-- **The simple current on a repeated label.** -/
theorem F4_cur (k i j j' n : Nat) (hi : i ≤ k) (hn : n ≤ k) (hj : j + j' = k) : F4 k i j j n = F4 k i j' j' n :=
  sN_rev (fun l => fus k i j' l * fus k l j' n) (fun l => fus k i j l * fus k l j n) k (fun l l' hl => by
    rw [fus_comm k i j l, fus_current k j j' i l l' hj hi hl, fus_comm k j' i l', fus_swap k l j n,
      fus_current k l l' n j j' hl hn hj, fus_swap k l' n j'])

/-- Four-point number at level 2p + 1 with even intermediate label. -/
def Fe (p i j h n : Nat) : Nat := sN (fun a => fus (p + p + 1) i j (a + a) * fus (p + p + 1) (a + a) h n) (p + 1)
/-- Handle matrix with even labels only. -/
def He (p i n : Nat) : Nat := sN (fun b => Fe p i (b + b) (b + b) n) (p + 1)
/-- Its powers. -/
def Hpe (p : Nat) : Nat → Nat → Nat → Nat
  | 0 => dl
  | g + 1 => fun i n => sN (fun a => He p i (a + a) * Hpe p g (a + a) n) (p + 1)
/-- Genus g count with even labels only. -/
def Ze (p g : Nat) : Nat := Hpe p g 0 0

theorem top_eq (p : Nat) : p + p + 1 + 1 = p + 1 + (p + 1) := by lib_nat

theorem dbl_le (p c : Nat) (h : c ≤ p) : c + c ≤ p + p + 1 := Nat.le_succ_of_le (Nat.add_le_add h h)

/-- **Between even labels only even labels occur.** -/
theorem F4_even (p c b h n : Nat) : F4 (p + p + 1) (c + c) (b + b) h n = Fe p (c + c) (b + b) h n := by
  unfold F4 Fe
  rw [top_eq, sN_eo, sN_zero (fun a => fus (p + p + 1) (c + c) (b + b) (a + a + 1) * fus (p + p + 1) (a + a + 1) h n) (p + 1)
    (fun a _ => by rw [fus_of_zero _ _ _ _ (cg_odd (c + c) (b + b) (a + a + 1) (c + b + a) (by lib_nat)), Nat.zero_mul])]
  exact Nat.add_zero _

/-- **The handle matrix at odd level is twice the even one.** -/
theorem Hd_even (p c n : Nat) (hc : c ≤ p) (hn : n ≤ p + p + 1) : Hd (p + p + 1) (c + c) n = 2 * He p (c + c) n := by
  unfold Hd
  rw [top_eq, sN_eo, sN_rev (fun b => F4 (p + p + 1) (c + c) (b + b) (b + b) n)
      (fun a => F4 (p + p + 1) (c + c) (a + a + 1) (a + a + 1) n) p (fun a a' h =>
        F4_cur (p + p + 1) (c + c) (a + a + 1) (a' + a') n (dbl_le p c hc) hn (by rw [← h]; lib_nat)),
    sN_congr (fun b => F4 (p + p + 1) (c + c) (b + b) (b + b) n) (fun b => Fe p (c + c) (b + b) (b + b) n) (fun b => F4_even p c b (b + b) n)]
  show He p (c + c) n + He p (c + c) n = _
  generalize He p (c + c) n = x; lib_nat

/-- **Powers of the handle matrix at odd level.** -/
theorem Hp_even (p n : Nat) : ∀ g c, c ≤ p → Hp (p + p + 1) g (c + c) n = 2 ^ g * Hpe p g (c + c) n
  | 0, c, _ => (Nat.one_mul _).symm
  | g + 1, c, hc => by
    show sN (fun m => Hd (p + p + 1) (c + c) m * Hp (p + p + 1) g m n) (p + p + 1 + 1)
      = 2 ^ g * 2 * sN (fun a => He p (c + c) (a + a) * Hpe p g (a + a) n) (p + 1)
    rw [top_eq, sN_eo, sN_zero (fun a => Hd (p + p + 1) (c + c) (a + a + 1) * Hp (p + p + 1) g (a + a + 1) n) (p + 1) (fun a ha => by
        rw [Hd_odd (p + p + 1) (c + c) (a + a + 1) (c + a) (dbl_le p c hc)
          (Nat.succ_le_succ (Nat.add_le_add (Nat.le_of_lt_succ ha) (Nat.le_of_lt_succ ha))) (by lib_nat), Nat.zero_mul]), ← sN_mul_l]
    refine (Nat.add_zero _).trans (sN_congr_lt _ _ _ (fun a ha => ?_))
    show Hd (p + p + 1) (c + c) (a + a) * Hp (p + p + 1) g (a + a) n = 2 ^ g * 2 * (He p (c + c) (a + a) * Hpe p g (a + a) n)
    rw [Hd_even p c (a + a) hc (dbl_le p a (Nat.le_of_lt_succ ha)), Hp_even p n g a (Nat.le_of_lt_succ ha)]
    generalize 2 ^ g = u; generalize He p (c + c) (a + a) = v; generalize Hpe p g (a + a) n = w; lib_nat

/-- **Odd level: Z_g is 2^g times the count with even labels.** -/
theorem Zg_even (p g : Nat) : Zg (p + p + 1) g = 2 ^ g * Ze p g := Hp_even p 0 g 0 (Nat.zero_le p)

theorem Ze_one (p : Nat) : 2 * Ze p 1 = p + p + 2 := (Zg_even p 1).symm.trans (genus_one (p + p + 1))

theorem Ze_two (p : Nat) : 4 * Ze p 2 = LibBinom.C (p + p + 4) 3 := (Zg_even p 2).symm.trans (genus_two (p + p + 1))

/-- **Labels 0 and 2 at level 3.** -/
theorem fib_step (g : Nat) : Hpe 1 (g + 1) 0 0 = 2 * Hpe 1 g 0 0 + Hpe 1 g 2 0 ∧ Hpe 1 (g + 1) 2 0 = Hpe 1 g 0 0 + 3 * Hpe 1 g 2 0 := by
  refine ⟨?_, ?_⟩
  · show 0 + He 1 0 0 * Hpe 1 g 0 0 + He 1 0 2 * Hpe 1 g 2 0 = _
    rw [show He 1 0 0 = 2 by decide, show He 1 0 2 = 1 by decide]
    generalize Hpe 1 g 0 0 = x; generalize Hpe 1 g 2 0 = y; lib_nat
  · show 0 + He 1 2 0 * Hpe 1 g 0 0 + He 1 2 2 * Hpe 1 g 2 0 = _
    rw [show He 1 2 0 = 1 by decide, show He 1 2 2 = 3 by decide]
    generalize Hpe 1 g 0 0 = x; generalize Hpe 1 g 2 0 = y; lib_nat

theorem fib_rec (g : Nat) : Ze 1 (g + 2) + 5 * Ze 1 g = 5 * Ze 1 (g + 1) := by
  show Hpe 1 (g + 2) 0 0 + 5 * Hpe 1 g 0 0 = 5 * Hpe 1 (g + 1) 0 0
  rw [(fib_step (g + 1)).1, (fib_step g).1, (fib_step g).2]
  generalize Hpe 1 g 0 0 = x; generalize Hpe 1 g 2 0 = y; lib_nat

/-- **The genus recursion at level 3.** -/
theorem three_rec (g : Nat) : Zg 3 (g + 2) + 20 * Zg 3 g = 10 * Zg 3 (g + 1) := by
  have e := fib_rec g
  rw [show Zg 3 (g + 2) = 2 ^ (g + 2) * Ze 1 (g + 2) from Zg_even 1 (g + 2), show Zg 3 g = 2 ^ g * Ze 1 g from Zg_even 1 g,
    show Zg 3 (g + 1) = 2 ^ (g + 1) * Ze 1 (g + 1) from Zg_even 1 (g + 1)]
  show 2 ^ g * 2 * 2 * _ + _ = 10 * (2 ^ g * 2 * _)
  generalize 2 ^ g = u; generalize Ze 1 (g + 2) = a at e ⊢; generalize Ze 1 (g + 1) = b at e ⊢; generalize Ze 1 g = c at e ⊢
  have l : u * 2 * 2 * a + 20 * (u * c) = 4 * (u * (a + 5 * c)) := by lib_nat
  rw [l, e]; lib_nat

/-- **Spot checks.** -/
theorem even_check : Ze 1 0 = 1 ∧ Ze 1 1 = 2 ∧ Ze 1 2 = 5 ∧ Ze 1 3 = 15 ∧ Ze 1 4 = 50 ∧ Ze 2 2 = 14 := by decide

end LibSU2LevelEven

#print axioms LibSU2LevelEven.sN_eo
#print axioms LibSU2LevelEven.sN_rev
#print axioms LibSU2LevelEven.F4_cur
#print axioms LibSU2LevelEven.top_eq
#print axioms LibSU2LevelEven.dbl_le
#print axioms LibSU2LevelEven.F4_even
#print axioms LibSU2LevelEven.Hd_even
#print axioms LibSU2LevelEven.Hp_even
#print axioms LibSU2LevelEven.Zg_even
#print axioms LibSU2LevelEven.Ze_one
#print axioms LibSU2LevelEven.Ze_two
#print axioms LibSU2LevelEven.fib_step
#print axioms LibSU2LevelEven.fib_rec
#print axioms LibSU2LevelEven.three_rec
#print axioms LibSU2LevelEven.even_check

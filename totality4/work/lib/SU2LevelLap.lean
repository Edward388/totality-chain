/-
  lib/SU2LevelLap.lean — T46 shared library: the handle matrix of SU(2) at level k = K + 1 inverts the two-step
  Laplacian of the label path, and the growth of the genus g counts (lib/SU2LevelHandle, lib/SU2LevelGreen).
    two_row       a ≤ K + 1  ->  Ch (K+1) [1, 1] 0 a = [a = 0] + [a = 2]
    lap_row       l ≤ k  ->  Σ_a Ch k [1, 1] 0 a Hd k a l + 2(k + 2) [l = 0] = 4 tr_ k l
    lap           i, n ≤ k  ->  Σ_m Ch k [1, 1] i m Hd k m n + 2(k + 2) [i = n] = 4 Hd k i n
    lap_pow       the same for Hp k (g + 1) with 2(k + 2) Hp k g i n
    grow          2(k + 2) Zg k g ≤ 3 Zg k (g + 1)
    grow_pow      (2(k + 2))^g ≤ 3^g Zg k g
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2LevelGreen
import lib.SU2LevelSurf

namespace LibSU2LevelLap
open LibSU2WalkImages LibSU2PathCK LibSU2LevelMoments LibSU2LevelCG LibSU2LevelRing LibSU2LevelRow LibSU2LevelChain
  LibSU2LevelHandle LibSU2LevelSurf LibSU2LevelLow LibSU2LevelGreen

/-- **Two steps from the vacuum.** -/
theorem two_row (K a : Nat) (ha : a ≤ K + 1) : Ch (K + 1) [1, 1] 0 a = dl a 0 + dl a 2 := by
  have s : Ch (K + 1) [1, 1] 0 a = fus (K + 1) 1 1 a := by
    show sN (fun m => fus (K + 1) 0 1 m * Ch (K + 1) [1] m a) (K + 1 + 1) = _
    rw [sN_congr_lt _ (fun m => fus (K + 1) m 1 a * dl m 1) (K + 1 + 1) (fun m hm => by
      rw [Ch_one (K + 1) m 1 a ha, fus_comm (K + 1) 0 1 m,
        fus_unit (K + 1) 1 m (Nat.succ_le_succ (Nat.zero_le K)) (Nat.le_of_lt_succ hm), LibSU2PathSym.dl_symm 1 m, Nat.mul_comm])]
    exact (sum_delta (fun m => fus (K + 1) m 1 a) 1 (K + 1)).1 (Nat.succ_le_succ (Nat.zero_le K))
  have z : fus K 0 0 a = dl 0 a := by
    match Nat.lt_or_ge K a with
    | Or.inr h => exact fus_unit K 0 a (Nat.zero_le K) h
    | Or.inl h => rw [Nat.le_antisymm ha h, fus_wall_n, dl_lt 0 (K + 1) (Nat.zero_lt_succ K)]
  rw [s, fus_ss' K a ha, z, LibSU2PathSym.dl_symm 0 a, LibSU2PathSym.dl_symm 2 a]
where
  fus_ss' (K a : Nat) (ha : a ≤ K + 1) : fus (K + 1) 1 1 a = fus K 0 0 a + dl 2 a := LibSU2LevelGenus.fus_ss K 0 0 a ha

/-- Σ_a Ch [1, 1] 0 a f a. -/
theorem two_sum_row (K : Nat) (f : Nat → Nat) : sN (fun a => Ch (K + 1) [1, 1] 0 a * f a) (K + 1 + 1)
    = f 0 + sN (fun a => f a * dl a 2) (K + 1 + 1) := by
  rw [sN_congr_lt _ (fun a => f a * dl a 0 + f a * dl a 2) (K + 1 + 1) (fun a ha => by
    rw [two_row K a (Nat.le_of_lt_succ ha)]; generalize dl a 0 = x; generalize dl a 2 = y; generalize f a = z; lib_nat), sN_add,
    (sum_delta f 0 (K + 1)).1 (Nat.zero_le _)]

/-- **The vacuum row of the Laplace identity.** -/
theorem lap_row (K l : Nat) (hl : l ≤ K + 1) :
    sN (fun a => Ch (K + 1) [1, 1] 0 a * Hd (K + 1) a l) (K + 1 + 1) + 2 * (K + 1 + 2) * dl 0 l = 4 * tr_ (K + 1) l := by
  rw [two_sum_row K (fun a => Hd (K + 1) a l), Hd_vac (K + 1) l hl]
  have sd := sum_delta (fun a => Hd (K + 1) a l) 2 (K + 1)
  match parity l with
  | Or.inr ⟨p, e⟩ =>
    have o : sN (fun a => Hd (K + 1) a l * dl a 2) (K + 1 + 1) = 0 := by
      match Nat.lt_or_ge (K + 1) 2 with
      | Or.inl h => exact sd.2 h
      | Or.inr h => exact (sd.1 h).trans (Hd_odd (K + 1) 2 l (p + 1) h hl (by rw [e]; lib_nat))
    rw [o, e, tr_odd]; rfl
  | Or.inl ⟨0, e⟩ =>
    have e0 : l = 0 := e
    subst e0
    have t0 : tr_ (K + 1) 0 = K + 2 := by
      have r := tr_even 0 (K + 1)
      rw [show 0 + 0 + (K + 1) = K + 1 from Nat.zero_add _] at r; exact r
    rw [t0]
    match K with
    | 0 => rw [sd.2 (Nat.lt_succ_self 1)]; rfl
    | J + 1 =>
      rw [sd.1 (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le J)))]
      have v : Hd (J + 1 + 1) 2 0 = J + 1 := by
        have r := Hd_val' 2 0 J 1 (Nat.zero_le 2) rfl
        rw [show J + 1 + 1 = 2 + J by lib_nat, r]; lib_nat
      rw [show Hd (J + 1 + 1) 2 0 = J + 1 from v]
      show J + 1 + 2 + (J + 1) + 2 * (J + 1 + 1 + 2) * 1 = _
      lib_nat
  | Or.inl ⟨p + 1, e⟩ =>
    match Nat.le.dest hl with
    | ⟨d, hd⟩ =>
      have h2 : 2 ≤ l := by rw [e]; exact Nat.le.intro (k := p + p) (by lib_nat)
      rw [sd.1 (Nat.le_trans h2 hl), ← hd, Hd_val 2 l d (p + 2) h2 (by rw [e]; lib_nat)]
      have t : tr_ (l + d) l = d + 1 := by rw [e]; exact tr_even (p + 1) d
      rw [t, dl_lt 0 l (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) h2)]
      generalize l + d + 2 = x; lib_nat

/-- **The handle matrix inverts the two-step Laplacian.** -/
theorem lap (K i n : Nat) (hi : i ≤ K + 1) (hn : n ≤ K + 1) :
    sN (fun m => Ch (K + 1) [1, 1] i m * Hd (K + 1) m n) (K + 1 + 1) + 2 * (K + 1 + 2) * dl i n = 4 * Hd (K + 1) i n := by
  have a : sN (fun m => Ch (K + 1) [1, 1] i m * Hd (K + 1) m n) (K + 1 + 1)
      = Mu (K + 1) (fun l => sN (fun a => Ch (K + 1) [1, 1] 0 a * Mu (K + 1) (tr_ (K + 1)) a l) (K + 1 + 1)) i n := by
    rw [← Mu_comp (K + 1) (Ch (K + 1) [1, 1] 0) (tr_ (K + 1)) i n hi hn]
    exact sN_congr_lt _ _ _ (fun m hm => by
      rw [Ch_mu (K + 1) [1, 1] i m hi (Nat.le_of_lt_succ hm), Hd_mu (K + 1) m n (Nat.le_of_lt_succ hm) hn])
  have b : dl i n = Mu (K + 1) (dl 0) i n := Hp_mu (K + 1) 0 i n hi hn
  rw [a, b, Hd_mu (K + 1) i n hi hn]
  unfold Mu
  rw [← sN_mul_l, ← sN_mul_l, ← sN_add]
  refine sN_congr_lt _ _ _ (fun l hl => ?_)
  have hl' : l ≤ K + 1 := Nat.le_of_lt_succ hl
  have r := lap_row K l hl'
  rw [sN_congr_lt (fun a => Ch (K + 1) [1, 1] 0 a * Hd (K + 1) a l) (fun a => Ch (K + 1) [1, 1] 0 a * Mu (K + 1) (tr_ (K + 1)) a l)
    (K + 1 + 1) (fun a ha => by rw [Hd_mu (K + 1) a l (Nat.le_of_lt_succ ha) hl'])] at r
  show sN (fun a => Ch (K + 1) [1, 1] 0 a * Mu (K + 1) (tr_ (K + 1)) a l) (K + 1 + 1) * fus (K + 1) i l n
    + 2 * (K + 1 + 2) * (dl 0 l * fus (K + 1) i l n) = 4 * (tr_ (K + 1) l * fus (K + 1) i l n)
  generalize sN (fun a => Ch (K + 1) [1, 1] 0 a * Mu (K + 1) (tr_ (K + 1)) a l) (K + 1 + 1) = x at r ⊢
  generalize fus (K + 1) i l n = f; generalize dl 0 l = u at r ⊢; generalize tr_ (K + 1) l = t at r ⊢
  generalize 2 * (K + 1 + 2) = c at r ⊢
  show x * f + c * (u * f) = 4 * (t * f)
  rw [show x * f + c * (u * f) = (x + c * u) * f by lib_nat, r]; lib_nat

/-- **The same for every power.** -/
theorem lap_pow (K g i n : Nat) (hi : i ≤ K + 1) :
    sN (fun m => Ch (K + 1) [1, 1] i m * Hp (K + 1) (g + 1) m n) (K + 1 + 1) + 2 * (K + 1 + 2) * Hp (K + 1) g i n
      = 4 * Hp (K + 1) (g + 1) i n := by
  have a : sN (fun m => Ch (K + 1) [1, 1] i m * Hp (K + 1) (g + 1) m n) (K + 1 + 1)
      = sN (fun l => sN (fun m => Ch (K + 1) [1, 1] i m * Hd (K + 1) m l) (K + 1 + 1) * Hp (K + 1) g l n) (K + 1 + 1) :=
    sN_assoc (Ch (K + 1) [1, 1] i) (Hd (K + 1)) (fun l => Hp (K + 1) g l n) (K + 1 + 1)
  have b : Hp (K + 1) g i n = sN (fun l => dl i l * Hp (K + 1) g l n) (K + 1 + 1) := by
    rw [sN_congr _ (fun l => Hp (K + 1) g l n * dl l i) (fun l => by rw [LibSU2PathSym.dl_symm, Nat.mul_comm])]
    exact ((sum_delta (fun l => Hp (K + 1) g l n) i (K + 1)).1 hi).symm
  have c : 4 * Hp (K + 1) (g + 1) i n = sN (fun l => 4 * (Hd (K + 1) i l * Hp (K + 1) g l n)) (K + 1 + 1) := (sN_mul_l 4 _ _).symm
  rw [a, b, c, ← sN_mul_l, ← sN_add]
  refine sN_congr_lt _ _ _ (fun l hl => ?_)
  have r := lap K i l hi (Nat.le_of_lt_succ hl)
  generalize sN (fun m => Ch (K + 1) [1, 1] i m * Hd (K + 1) m l) (K + 1 + 1) = x at r ⊢
  generalize Hp (K + 1) g l n = f; generalize dl i l = u at r ⊢; generalize Hd (K + 1) i l = t at r ⊢
  generalize 2 * (K + 1 + 2) = y at r ⊢
  rw [show x * f + y * (u * f) = (x + y * u) * f by lib_nat, r]; lib_nat

/-- **Adding a handle multiplies the count by at least 2(k + 2)/3.** -/
theorem grow (K g : Nat) : 2 * (K + 1 + 2) * Zg (K + 1) g ≤ 3 * Zg (K + 1) (g + 1) := by
  have r := lap_pow K g 0 0 (Nat.zero_le _)
  rw [two_sum_row K (fun a => Hp (K + 1) (g + 1) a 0)] at r
  show 2 * (K + 1 + 2) * Hp (K + 1) g 0 0 ≤ 3 * Hp (K + 1) (g + 1) 0 0
  generalize sN (fun a => Hp (K + 1) (g + 1) a 0 * dl a 2) (K + 1 + 1) = s at r
  generalize 2 * (K + 1 + 2) * Hp (K + 1) g 0 0 = w at r ⊢
  generalize Hp (K + 1) (g + 1) 0 0 = z at r ⊢
  refine Nat.le.intro (k := s) (LibSU2LevelRefl.add_cancel_l z _ _ ?_)
  rw [show z + (w + s) = z + s + w by lib_nat, r]; lib_nat

/-- **Lower bound in every genus: (2(k + 2))^g ≤ 3^g Z_g.** -/
theorem grow_pow (K : Nat) : ∀ g, (2 * (K + 1 + 2)) ^ g ≤ 3 ^ g * Zg (K + 1) g
  | 0 => Nat.le_refl 1
  | g + 1 => by
    show (2 * (K + 1 + 2)) ^ g * (2 * (K + 1 + 2)) ≤ 3 ^ g * 3 * Zg (K + 1) (g + 1)
    have a := Nat.mul_le_mul_right (2 * (K + 1 + 2)) (grow_pow K g)
    have b := Nat.mul_le_mul_left (3 ^ g) (grow K g)
    refine Nat.le_trans a ?_
    rw [show 3 ^ g * Zg (K + 1) g * (2 * (K + 1 + 2)) = 3 ^ g * (2 * (K + 1 + 2) * Zg (K + 1) g) by
        generalize 3 ^ g = x; generalize Zg (K + 1) g = y; generalize 2 * (K + 1 + 2) = z; lib_nat,
      show 3 ^ g * 3 * Zg (K + 1) (g + 1) = 3 ^ g * (3 * Zg (K + 1) (g + 1)) by
        generalize 3 ^ g = x; generalize Zg (K + 1) (g + 1) = y; lib_nat]
    exact b

end LibSU2LevelLap

#print axioms LibSU2LevelLap.two_row
#print axioms LibSU2LevelLap.two_sum_row
#print axioms LibSU2LevelLap.lap_row
#print axioms LibSU2LevelLap.lap
#print axioms LibSU2LevelLap.lap_pow
#print axioms LibSU2LevelLap.grow
#print axioms LibSU2LevelLap.grow_pow

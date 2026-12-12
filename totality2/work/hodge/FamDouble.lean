/-
  hodge/FamDouble.lean — T41 cycle 1199 (after G749): the Fermat character carried by the seed F_p. At m' = 28p,
    G_p = 14p :: 2·F_p      (length p + 1, entry sum ≡ 0 mod m')
    gp_bal   G_p is balanced at 28p whenever F_p satisfies the hypotheses of FamBal.fam_bal
  (for t a unit of 28p: t is odd, ⟨t·14p⟩ = 14p, ⟨t·2x⟩_{28p} = 2⟨tx⟩_{14p}, so the unit sum is 14p + 2·7p²
  = (p + 1)·14p). With FamIndec3 the seed F_p of G_p is indecomposable for primes p ≡ 3, 5 (mod 14).

  Lean 4 core plus hodge/FamBal, hodge/FamArith (cop_left/right), hodge/APPair1 (dvd_gcd).
-/
import hodge.FamBal

namespace FamDouble
open GcdHand ModHand OrbitSum APPairGen PermSum FamMod FamArith Indecomp FamBal

theorem mod_double (y M : Nat) (hM : 0 < M) : (2 * y) % (2 * M) = 2 * (y % M) := by
  have hs : y % M < M := Nat.mod_lt _ hM
  have ⟨q, hq⟩ := div_mod M hM (y + 1) y (Nat.lt_succ_self y)
  generalize y % M = s at hs hq ⊢
  subst hq
  have e : 2 * (s + M * q) = 2 * s + q * (2 * M) := by lib_nat
  rw [e, add_mul_mod' _ _ (Nat.mul_pos (Nat.succ_pos 1) hM)]
  apply mod_lt'
  exact Nat.mul_lt_mul_of_le_of_lt (Nat.le_refl 2) hs (Nat.succ_pos 1)

theorem odd_of_cop (t : Nat) (h : Nat.gcd t 2 = 1) : ∃ s, t = 2 * s + 1 := by
  have ⟨q, hq⟩ := div_mod 2 (Nat.succ_pos 1) (t + 1) t (Nat.lt_succ_self t)
  have hr : t % 2 < 2 := Nat.mod_lt _ (Nat.succ_pos 1)
  generalize t % 2 = r at hq hr
  match r, hr with
  | 0, _ =>
    exfalso
    have ⟨c, hc⟩ := APPair1.dvd_gcd 2 t 2 ⟨q, by rw [hq]; lib_nat⟩ ⟨1, rfl⟩
    rw [h] at hc
    exact APPair1.one_eq_mul 2 c hc (Nat.le_refl 2)
  | 1, _ => exact ⟨q, by rw [hq]; lib_nat⟩
  | r + 2, hr' => exact absurd hr' (Nat.not_lt.mpr (Nat.le_add_left 2 r))

theorem half_term (t p : Nat) (hp : 0 < p) (ht : Nat.gcd t 2 = 1) : (t * (14 * p)) % (28 * p) = 14 * p := by
  have ⟨s, hs⟩ := odd_of_cop t ht
  subst hs
  have e : (2 * s + 1) * (14 * p) = 14 * p + s * (28 * p) := by lib_nat
  rw [e, add_mul_mod' _ _ (Nat.mul_pos (Nat.succ_pos 27) hp)]
  apply mod_lt'
  have : 14 * p < 14 * p + 14 * p := Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.succ_pos 13) hp)
  rw [show 14 * p + 14 * p = 28 * p by lib_nat] at this; exact this

theorem len_map (f : Nat → Nat) : ∀ L : List Nat, (L.map f).length = L.length
  | [] => rfl
  | _ :: L => by show (L.map f).length + 1 = L.length + 1; rw [len_map f L]

theorem tsum_map2 (M t : Nat) (hM : 0 < M) : ∀ L : List Nat, tsum (2 * M) t (L.map (fun x => 2 * x)) = 2 * tsum M t L
  | [] => rfl
  | x :: L => by
    show (t * (2 * x)) % (2 * M) + tsum (2 * M) t (L.map (fun x => 2 * x)) = 2 * ((t * x) % M + tsum M t L)
    rw [tsum_map2 M t hM L, show t * (2 * x) = 2 * (t * x) by lib_nat, mod_double _ _ hM]; lib_nat

/-- **G_p = 14p :: 2·F_p is balanced at 28p.** -/
theorem gp_bal (p i0 x0 : Nat) (hp : 0 < p) (hi : i0 < p) (hx : 1 + 14 * i0 = p * x0)
    (hs : fcond (x0 % 14) = true) : bal (28 * p) (14 * p :: (fam p i0).map (fun x => 2 * x)) = true := by
  unfold bal FermatPrime.units
  apply all_filter
  intro t ht
  have hg : Nat.gcd t (2 * (14 * p)) = 1 := by
    have := Nat.eq_of_beq_eq_true ht
    rw [show 2 * (14 * p) = 28 * p by lib_nat]; exact this
  have h14 : Nat.gcd t (14 * p) = 1 := cop_right t 2 (14 * p) hg
  have h2 : Nat.gcd t 2 = 1 := cop_left t 2 (14 * p) hg
  have e := fam_tsum p i0 x0 t hp hi hx hs h14
  have hl : ((fam p i0).map (fun x => 2 * x)).length = p := by
    rw [len_map]; exact gl_len _ p
  show Nat.beq (((t * (14 * p)) % (28 * p) + tsum (28 * p) t ((fam p i0).map (fun x => 2 * x)))
      + ((t * (14 * p)) % (28 * p) + tsum (28 * p) t ((fam p i0).map (fun x => 2 * x))))
    ((((fam p i0).map (fun x => 2 * x)).length + 1) * (28 * p)) = true
  rw [half_term t p hp h2, hl, show 28 * p = 2 * (14 * p) by lib_nat, tsum_map2 (14 * p) t (Nat.mul_pos (Nat.succ_pos 13) hp)]
  have goal : 14 * p + 2 * tsum (14 * p) t (fam p i0) + (14 * p + 2 * tsum (14 * p) t (fam p i0)) = (p + 1) * (2 * (14 * p)) := by
    calc 14 * p + 2 * tsum (14 * p) t (fam p i0) + (14 * p + 2 * tsum (14 * p) t (fam p i0))
        = 28 * p + 2 * (tsum (14 * p) t (fam p i0) + tsum (14 * p) t (fam p i0)) := by lib_nat
      _ = 28 * p + 2 * (p * (14 * p)) := by rw [e]
      _ = _ := by lib_nat
  rw [goal]; exact beq_refl' _

theorem g5 : bal 140 (70 :: (fam 5 1).map (fun x => 2 * x)) = true :=
  gp_bal 5 1 3 (Nat.succ_pos 4) (Nat.succ_lt_succ (Nat.succ_pos 3)) rfl rfl
theorem g5_eq : (70 :: (fam 5 1).map (fun x => 2 * x)) = [70, 114, 86, 58, 90, 2] := rfl

end FamDouble

#print axioms FamDouble.mod_double
#print axioms FamDouble.odd_of_cop
#print axioms FamDouble.half_term
#print axioms FamDouble.len_map
#print axioms FamDouble.tsum_map2
#print axioms FamDouble.gp_bal
#print axioms FamDouble.g5
#print axioms FamDouble.g5_eq

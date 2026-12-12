/-
  hodge/CosetBal.lean — T41 cycle 1914 (goal G862c, step 2b): averaging the balance condition of any balanced list L
  at 14p over the coset units t_j = ρ + 14j (j ≠ j₀, ρ coprime to 14, ρ < 14, p prime with gcd(14, p) = 1):
    coset_bal   2·Σ_{x∈L} omitR(p, ρ, j₀, x) + |L|·14p = p·|L|·14p
  (CosetAvg.omitR is the sum over j ≠ j₀ of ⟨(ρ + 14j)x⟩_{14p}). With CosetAvg.coset_omit / coset_omit_div each
  omitR is a residue mod 14, so this is the coset-averaged condition of HODGE_LOG cycle 1914 (G862b).

  Lean 4 core plus hodge/FamIndec3 (swap, gs lemmas, bal_unit), hodge/CosetAvg, hodge/CosetUnit; no axioms.
-/
import hodge.FamIndec3
import hodge.CosetAvg
import hodge.CosetUnit

namespace CosetBal
open GcdHand ModHand OrbitSum APPairGen PermSum FamMod FamArith Indecomp FamIndec3 FamBal CosetAvg CosetUnit QFamPrime

theorem coset_bal (p ρ j0 : Nat) (hp : 0 < p) (hpr : ∀ d, d ∣ p → d = 1 ∨ d = p) (h14 : Nat.gcd 14 p = 1)
    (hρ14 : Nat.gcd ρ 14 = 1) (hρ : ρ < 14) (hj : j0 < p) (h0 : p ∣ ρ + 14 * j0) (L : List Nat)
    (hb : bal (14 * p) L = true) :
    gs (fun x => omitR p ρ j0 x) L + gs (fun x => omitR p ρ j0 x) L + L.length * (14 * p) = p * (L.length * (14 * p)) := by
  have hne_i : ∀ i, Nat.beq i j0 = false ↔ i ≠ j0 := by
    intro i
    constructor
    · intro h e; rw [e, beq_refl'] at h; exact nomatch h
    · intro h
      cases e : Nat.beq i j0 with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true e) h
  have E1 : sumF (fun i => if Nat.beq i j0 = true then 0 else tsum (14 * p) (ρ + 14 * i) L + tsum (14 * p) (ρ + 14 * i) L) p
      + L.length * (14 * p) = p * (L.length * (14 * p)) := by
    have c1 : sumF (fun i => if Nat.beq i j0 = true then 0 else tsum (14 * p) (ρ + 14 * i) L + tsum (14 * p) (ρ + 14 * i) L) p
        = sumF (fun i => if Nat.beq i j0 = true then 0 else L.length * (14 * p)) p := by
      apply sumF_congr_lt; intro i hip
      cases e : Nat.beq i j0 with
      | true => rfl
      | false =>
        show tsum (14 * p) (ρ + 14 * i) L + tsum (14 * p) (ρ + 14 * i) L = L.length * (14 * p)
        have hlt : ρ + 14 * i < 14 * p := by
          have h1 : ρ + 14 * i < 14 + 14 * i := Nat.add_lt_add_right hρ _
          have h2 : 14 + 14 * i ≤ 14 * p := by
            have : 14 * (i + 1) ≤ 14 * p := Nat.mul_le_mul_left 14 hip
            rw [show 14 * (i + 1) = 14 + 14 * i by lib_nat] at this; exact this
          exact Nat.lt_of_lt_of_le h1 h2
        exact bal_unit _ _ L hb hlt (unit_tr p ρ i j0 hρ14 hp hpr h14 hip hj h0 ((hne_i i).1 e))
    have r := sumF_replace (fun i => if Nat.beq i j0 = true then 0 else L.length * (14 * p)) (fun _ => L.length * (14 * p)) j0
      (fun k hk => by
        show (if Nat.beq k j0 = true then 0 else _) = _
        rw [(hne_i k).2 hk]; rfl) p hj
    have r' : sumF (fun i => if Nat.beq i j0 = true then 0 else L.length * (14 * p)) p + L.length * (14 * p)
        = sumF (fun _ => L.length * (14 * p)) p + (if Nat.beq j0 j0 = true then 0 else L.length * (14 * p)) := r
    rw [beq_refl'] at r'
    rw [c1, r', sumF_const]; rfl
  have sw : sumF (fun i => if Nat.beq i j0 = true then 0 else tsum (14 * p) (ρ + 14 * i) L) p
      = gs (fun x => omitR p ρ j0 x) L := by
    show _ = gs (fun x => sumF (fun j => if Nat.beq j j0 = true then 0 else ((ρ + 14 * j) * x) % (14 * p)) p) L
    rw [← swap]
    apply sumF_congr; intro i
    rw [tsum_gs, gs_ite]
  have hsplit : sumF (fun i => if Nat.beq i j0 = true then 0 else tsum (14 * p) (ρ + 14 * i) L + tsum (14 * p) (ρ + 14 * i) L) p
      = sumF (fun i => if Nat.beq i j0 = true then 0 else tsum (14 * p) (ρ + 14 * i) L) p
        + sumF (fun i => if Nat.beq i j0 = true then 0 else tsum (14 * p) (ρ + 14 * i) L) p := by
    rw [← sumF_add]; apply sumF_congr; intro i; exact ite_two _ _
  rw [hsplit, sw] at E1
  exact E1

end CosetBal

#print axioms CosetBal.coset_bal

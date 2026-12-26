/-
  lib/acc/AccZ6Wit.lean — T46 shared library, P vs NP cell 5' (round 1284, linear jzs ladder L5b).
  wit: a nonzero signed-size count gt (Q k v j u) rho at a reduced point u has an explicit 0/1 witness x on [j]:
  sum_i x_i v_i = u mod 6 on the first k digits and |x| = rho mod 4. Built by induction on j (no excluded middle).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccZ6Find
import lib.acc.AccJointZS
namespace LibAccZ6Wit
open LibMod (md md_lt md_add md_add_l md_add_r md_add_mul md_of_lt)
open LibAccCoverB (sumN)
open LibAccTernPar (sum_congr)
open LibAccZ6Sum (sub)
open LibAccZ6Sos (cv)
open LibAccZ6Dp (isZ a0)
open LibAccZ6Low (Q)

def gt (p : Int × Int × Int × Int) : Nat → Int
  | 0 => p.1
  | 1 => p.2.1
  | 2 => p.2.2.1
  | _ + 3 => p.2.2.2

def prv : Nat → Nat
  | 0 => 3
  | n + 1 => n

theorem six : 0 < 6 := LibAccZ6Sum.six_pos
theorem four : 0 < 4 := Nat.zero_lt_succ 3

theorem Q_get (k : Nat) (v : Nat → Nat → Nat) (j : Nat) (u : Nat → Nat) (ρ : Nat) (hρ : ρ < 4) :
    gt (Q k v (j + 1) u) ρ = gt (Q k v j u) ρ + gt (Q k v j (sub u (cv 1 (v j)))) (prv ρ) := by
  match ρ, hρ with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | n + 4, h => exact absurd (Nat.lt_of_add_lt_add_right (show n + 4 < 0 + 4 from h)) (Nat.not_lt_zero n)

theorem prv_lt (ρ : Nat) (hρ : ρ < 4) : prv ρ < 4 := by
  match ρ, hρ with
  | 0, _ => decide
  | n + 1, h => exact Nat.lt_trans (Nat.lt_succ_self n) h

theorem prv_succ (ρ : Nat) (hρ : ρ < 4) : md 4 (prv ρ + 1) = ρ := by
  match ρ, hρ with
  | 0, _ => show md 4 (0 + 4 * 1) = 0; rw [md_add_mul four]; exact md_of_lt four four
  | n + 1, h => exact md_of_lt four h

theorem isZ_zero : ∀ (k : Nat) (u : Nat → Nat), isZ k u = true → ∀ t, t < k → u t = 0
  | 0, _, _, t, ht => absurd ht (Nat.not_lt_zero t)
  | k + 1, u, h, t, ht => by
    have h1 : Nat.beq (u k) 0 = true := LibAccZ6Find.and_l h
    have h2 : isZ k u = true := LibAccZ6Find.and_r h
    match Nat.le.dest (Nat.le_of_lt_succ ht) with
    | ⟨0, e⟩ => rw [show t = k from e]; exact Nat.eq_of_beq_eq_true h1
    | ⟨m + 1, e⟩ => exact isZ_zero k u h2 t (by
        rw [← e]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self t) (Nat.succ_le_succ (Nat.le_add_right t m)))

/-- 0/1 witness: x on [j] with sum_i x_i v_i = u (mod 6 on the first k digits) and |x| = rho mod 4. -/
def Wit (k : Nat) (v : Nat → Nat → Nat) (j : Nat) (u : Nat → Nat) (ρ : Nat) (x : Nat → Nat) : Prop :=
  (∀ i, x i ≤ 1) ∧ (∀ t, t < k → md 6 (sumN (fun i => x i * v i t) j) = u t) ∧ md 4 (sumN x j) = ρ

def ovr (x : Nat → Nat) (j b : Nat) (i : Nat) : Nat := cond (Nat.beq i j) b (x i)

theorem ovr_lt (x : Nat → Nat) (j b i : Nat) (h : i < j) : ovr x j b i = x i := by
  unfold ovr
  have : Nat.beq i j = false := Nat.ne_of_lt h |> fun hne => by
    cases e : Nat.beq i j
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true e) hne
  rw [this]; rfl

theorem beq_self : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self n

theorem ovr_j (x : Nat → Nat) (j b : Nat) : ovr x j b j = b := by
  unfold ovr; rw [beq_self j]; rfl

theorem ovr_le (x : Nat → Nat) (hx : ∀ i, x i ≤ 1) (j b : Nat) (hb : b ≤ 1) (i : Nat) : ovr x j b i ≤ 1 := by
  unfold ovr; cases Nat.beq i j
  · exact hx i
  · exact hb

/-- **wit.** A nonzero signed-size count at a reduced point has an explicit 0/1 witness. -/
theorem wit (k : Nat) (v : Nat → Nat → Nat) : ∀ (j : Nat) (u : Nat → Nat) (ρ : Nat), ρ < 4 → (∀ t, t < k → u t < 6) →
    gt (Q k v j u) ρ ≠ 0 → ∃ x, Wit k v j u ρ x
  | 0, u, ρ, hρ, hu, hne => by
    match ρ, hρ with
    | 0, _ =>
      have hz : isZ k u = true := by
        cases e : isZ k u
        · exact absurd (show a0 k u = 0 by unfold a0; rw [e]; rfl) hne
        · rfl
      exact ⟨fun _ => 0, fun _ => Nat.zero_le 1, fun t ht => by rw [isZ_zero k u hz t ht]; rfl, rfl⟩
    | 1, _ => exact absurd rfl hne
    | 2, _ => exact absurd rfl hne
    | 3, _ => exact absurd rfl hne
    | n + 4, h => exact absurd (Nat.lt_of_add_lt_add_right (show n + 4 < 0 + 4 from h)) (Nat.not_lt_zero n)
  | j + 1, u, ρ, hρ, hu, hne => by
    rw [Q_get k v j u ρ hρ] at hne
    cases e : decide (gt (Q k v j u) ρ = 0)
    · have h1 : gt (Q k v j u) ρ ≠ 0 := fun h => by rw [h] at e; exact absurd e (by decide)
      obtain ⟨x, hx1, hxs, hxc⟩ := wit k v j u ρ hρ hu h1
      refine ⟨ovr x j 0, ovr_le x hx1 j 0 (Nat.zero_le 1), fun t ht => ?_, ?_⟩
      · show md 6 (sumN (fun i => ovr x j 0 i * v i t) j + ovr x j 0 j * v j t) = u t
        rw [ovr_j, Nat.zero_mul, Nat.add_zero,
          sum_congr _ (fun i => x i * v i t) j (fun i hi => by show ovr x j 0 i * v i t = _; rw [ovr_lt x j 0 i hi])]
        exact hxs t ht
      · show md 4 (sumN (ovr x j 0) j + ovr x j 0 j) = ρ
        rw [ovr_j, Nat.add_zero, sum_congr _ x j (fun i hi => ovr_lt x j 0 i hi)]
        exact hxc
    · have h0 : gt (Q k v j u) ρ = 0 := of_decide_eq_true e
      rw [h0] at hne
      have h2 : gt (Q k v j (sub u (cv 1 (v j)))) (prv ρ) ≠ 0 := fun h => hne (by rw [h]; rfl)
      obtain ⟨y, hy1, hys, hyc⟩ := wit k v j (sub u (cv 1 (v j))) (prv ρ) (prv_lt ρ hρ)
        (fun t _ => Nat.mod_lt _ six) h2
      refine ⟨ovr y j 1, ovr_le y hy1 j 1 (Nat.le_refl 1), fun t ht => ?_, ?_⟩
      · show md 6 (sumN (fun i => ovr y j 1 i * v i t) j + ovr y j 1 j * v j t) = u t
        rw [ovr_j, Nat.one_mul,
          sum_congr _ (fun i => y i * v i t) j (fun i hi => by show ovr y j 1 i * v i t = _; rw [ovr_lt y j 1 i hi]),
          ← md_add_l six, hys t ht]
        show md 6 ((u t + 5 * (1 * v j t)) % 6 + v j t) = u t
        rw [LibNatMod.mod_eq_md six, md_add_l six, show u t + 5 * (1 * v j t) + v j t = u t + 6 * v j t by lib_nat,
          md_add_mul six]
        exact md_of_lt six (hu t ht)
      · show md 4 (sumN (ovr y j 1) j + ovr y j 1 j) = ρ
        rw [ovr_j, sum_congr _ y j (fun i hi => ovr_lt y j 1 i hi), ← md_add_l four, hyc]
        exact prv_succ ρ hρ

end LibAccZ6Wit

#print axioms LibAccZ6Wit.six
#print axioms LibAccZ6Wit.four
#print axioms LibAccZ6Wit.Q_get
#print axioms LibAccZ6Wit.prv_lt
#print axioms LibAccZ6Wit.prv_succ
#print axioms LibAccZ6Wit.isZ_zero
#print axioms LibAccZ6Wit.ovr_lt
#print axioms LibAccZ6Wit.beq_self
#print axioms LibAccZ6Wit.ovr_j
#print axioms LibAccZ6Wit.ovr_le
#print axioms LibAccZ6Wit.wit

/-
  lib/acc/AccZs4Lin.lean — T46 shared library, P vs NP cell 5' (round 1389, zs4 route Z1 closed: linear zs4 over Z_6).
  zs4_lin: if 2 * 4^(20k+2) * 15^N < 4^N * 4^N, any N vectors in Z^k contain a 0/1 subfamily whose sum is 0 mod 6 in every
  digit t < k and whose size is 2 or 3 mod 4. The hypothesis holds once N > 430k + 54 (16/15 > 1), so linearly many vectors always suffice.
  Proof: the size-mod-4 counts (c0, c1, c2, c3) of zero-sum subfamilies (AccZ6Low.Q at the zero point) add up to the
  zero-sum count F of AccZsCount (q_F), which is at least 2^(N-20k-2) (AccDavMask.zs_count_lin). The zero coefficient
  (c0 - c2) + i (c1 - c3) of prod (1 + i X^(v_j)) is at most the norm (coef_le), and 4^N |a_N|^2 <= 15^N
  (AccZ6Iter.nrm_iter). If c2 = c3 = 0 then (c0 + c1)^2 <= 2 (c0^2 + c1^2) gives 4^N F^2 <= 2 * 15^N, against the count.
  A nonzero c2 or c3 has an explicit witness (AccZ6Wit.wit). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccZ6Jzs
import lib.acc.AccDavMask
namespace LibAccZs4Lin
set_option autoImplicit false
open LibMod (md md_of_lt)
open LibAccCoverB (sumN)
open LibAccZ6Sum (sumV sub Agree Resp sumV_congr)
open LibAccZ6Sos (NN nn_add nn_cmul nn_sq sumV_sub sumV_cmul cv)
open LibAccZ6Dp (isZ a0 A nrm A_resp)
open LibAccZ6Iter (isZ' isZ_eq sum_ind nrm_iter band_comm)
open LibAccZ6Low (Q tot A_Q tot_succ nn_sumVB)
open LibAccZ6Find (nn_neg)
open LibAccZ6Wit (gt Wit wit)
open LibAccZsCount (F eqB F_congr)

theorem isZ_eqB (u : Nat → Nat) (hu : ∀ t, u t < 6) : ∀ k, isZ k u = eqB u (fun _ => 0) k
  | 0 => rfl
  | k + 1 => by
    show (Nat.beq (u k) 0 && isZ k u) = (eqB u (fun _ => 0) k && Nat.beq (md 6 (u k)) (md 6 0))
    rw [isZ_eqB u hu k, md_of_lt (show (0 : Nat) < 6 by decide) (hu k), md_of_lt (show (0 : Nat) < 6 by decide) (show (0 : Nat) < 6 by decide), band_comm]

theorem mod6 (a : Nat) : a % 6 = md 6 a := LibNatMod.mod_eq_md (by decide) a

/-- **q_F**: the four size classes of subfamilies hitting u add up to the count F. -/
theorem q_F (k : Nat) (v : Nat → Nat → Nat) : ∀ j (u : Nat → Nat), (∀ t, u t < 6) →
    tot (Q k v j u) = Int.ofNat (F k v (fun _ => true) j u)
  | 0, u, hu => by
    show a0 k u + 0 + 0 + 0 = Int.ofNat (cond (eqB u (fun _ => 0) k) 1 0)
    unfold a0
    rw [isZ_eqB u hu k]
    cases eqB u (fun _ => 0) k <;> rfl
  | j + 1, u, hu => by
    have hs : ∀ t, sub u (cv 1 (v j)) t < 6 := fun t => by
      show (u t + 5 * cv 1 (v j) t) % 6 < 6
      rw [mod6]; exact LibMod.md_lt (by decide) _
    have e := tot_succ (Q k v j u) (Q k v j (sub u (cv 1 (v j))))
    show tot ((Q k v j u).1 + (Q k v j (sub u (cv 1 (v j)))).2.2.2, (Q k v j u).2.1 + (Q k v j (sub u (cv 1 (v j)))).1,
      (Q k v j u).2.2.1 + (Q k v j (sub u (cv 1 (v j)))).2.1, (Q k v j u).2.2.2 + (Q k v j (sub u (cv 1 (v j)))).2.2.1) =
      Int.ofNat (F k v (fun _ => true) j u + cond true (F k v (fun _ => true) j (fun t => u t + 5 * v j t)) 0)
    rw [e, q_F k v j u hu, q_F k v j _ hs,
      F_congr k v (fun _ => true) j (fun t => u t + 5 * v j t) (sub u (cv 1 (v j))) (fun t _ => by
        show md 6 (u t + 5 * v j t) = md 6 ((u t + 5 * (1 * v j t)) % 6)
        rw [mod6, LibMod.md_md (show (0 : Nat) < 6 by decide), Nat.one_mul])]
    rfl

theorem isZ_agree (u : Nat → Nat) : ∀ k, isZ k u = true → Agree k u (fun _ => 0)
  | 0, _ => fun t ht => absurd ht (Nat.not_lt_zero t)
  | k + 1, h => fun t ht => by
    have h' : (Nat.beq (u k) 0 && isZ k u) = true := h
    cases e1 : Nat.beq (u k) 0 with
    | false => rw [e1] at h'; exact Bool.noConfusion h'
    | true =>
      rw [e1] at h'
      cases Nat.lt_or_ge t k with
      | inl hl => exact isZ_agree u k h' t hl
      | inr hg => rw [Nat.le_antisymm (Nat.le_of_lt_succ ht) hg]; exact Nat.eq_of_beq_eq_true e1

/-- **coef_le**: the coefficient at the zero point is at most the norm. -/
theorem coef_le (k : Nat) (v : Nat → Nat → Nat) (N : Nat) :
    NN (nrm k v N - ((A k v N (fun _ => 0)).1 * (A k v N (fun _ => 0)).1 + (A k v N (fun _ => 0)).2 * (A k v N (fun _ => 0)).2)) := by
  let f : (Nat → Nat) → Int := fun u => (A k v N u).1 * (A k v N u).1 + (A k v N u).2 * (A k v N u).2
  have hi : sumV k (fun u => cond (isZ' k u) (f (fun _ => 0)) 0) = f (fun _ => 0) := by
    rw [sumV_congr k _ (fun u => f (fun _ => 0) * cond (isZ' k u) (1 : Int) 0) (fun u => by
      cases isZ' k u
      · show (0 : Int) = f (fun _ => 0) * 0; lib_int
      · show f (fun _ => 0) = f (fun _ => 0) * 1; lib_int), sumV_cmul, sum_ind]
    lib_int
  have h := nn_sumVB k (fun u => f u - cond (isZ' k u) (f (fun _ => 0)) 0) (fun u _ => by
    cases e : isZ' k u with
    | false => show NN (f u - 0); rw [show f u - 0 = f u by lib_int]; exact nn_add (nn_sq _) (nn_sq _)
    | true =>
      have ag := isZ_agree u k (by rw [isZ_eq]; exact e)
      have r := A_resp k v N
      show NN (f u - f (fun _ => 0))
      have : f u = f (fun _ => 0) := by
        show (A k v N u).1 * (A k v N u).1 + (A k v N u).2 * (A k v N u).2 = _
        have r1 : (A k v N u).1 = (A k v N (fun _ => 0)).1 := r.1 u _ ag
        have r2 : (A k v N u).2 = (A k v N (fun _ => 0)).2 := r.2 u _ ag
        rw [r1, r2]
      rw [this, show f (fun _ => 0) - f (fun _ => 0) = 0 by lib_int]; exact ⟨0, rfl⟩)
  rw [sumV_sub, hi] at h
  exact h

theorem key_id (c0 c1 P T n : Int) :
    2 * (P - T * n) + 2 * T * (n - (c0 * c0 + c1 * c1)) + T * ((c0 - c1) * (c0 - c1)) = 2 * P - T * ((c0 + c1) * (c0 + c1)) := by
  lib_int

/-- with no zero-sum subfamily of size 2 or 3 mod 4, 4^N F^2 <= 2 * 15^N. -/
theorem no_good_bound (k : Nat) (v : Nat → Nat → Nat) (N : Nat)
    (h2 : (Q k v N (fun _ => 0)).2.2.1 = 0) (h3 : (Q k v N (fun _ => 0)).2.2.2 = 0) :
    NN (2 * Int.ofNat (15 ^ N) - Int.ofNat (4 ^ N) * (Int.ofNat (F k v (fun _ => true) N (fun _ => 0)) *
      Int.ofNat (F k v (fun _ => true) N (fun _ => 0)))) := by
  have hq := q_F k v N (fun _ => 0) (fun _ => Nat.zero_lt_succ 5)
  have ha := A_Q k v N (fun _ => 0)
  rw [h2] at ha; rw [h3] at ha
  have hc := coef_le k v N
  rw [ha.1, ha.2] at hc
  have ht : tot (Q k v N (fun _ => 0)) = (Q k v N (fun _ => 0)).1 + (Q k v N (fun _ => 0)).2.1 := by
    show (Q k v N (fun _ => 0)).1 + (Q k v N (fun _ => 0)).2.1 + (Q k v N (fun _ => 0)).2.2.1 + (Q k v N (fun _ => 0)).2.2.2 = _
    rw [h2, h3]; lib_int
  rw [← hq, ht]
  have h := nn_add (nn_add (nn_cmul 2 (nrm_iter k v N)) (nn_cmul (2 * 4 ^ N) hc))
    (nn_cmul (4 ^ N) (nn_sq ((Q k v N (fun _ => 0)).1 - 0 - ((Q k v N (fun _ => 0)).2.1 - 0))))
  generalize (Q k v N (fun _ => 0)).1 = c0 at h ⊢
  generalize (Q k v N (fun _ => 0)).2.1 = c1 at h ⊢
  generalize nrm k v N = n at h
  generalize Int.ofNat (15 ^ N) = P at h ⊢
  have e1 : Int.ofNat (2 * 4 ^ N) = 2 * Int.ofNat (4 ^ N) := rfl
  rw [e1] at h
  generalize Int.ofNat (4 ^ N) = T at h ⊢
  have e2 : Int.ofNat 2 * (P - T * n) + 2 * T * (n - ((c0 - 0) * (c0 - 0) + (c1 - 0) * (c1 - 0))) + T * ((c0 - 0 - (c1 - 0)) * (c0 - 0 - (c1 - 0))) =
      2 * P - T * ((c0 + c1) * (c0 + c1)) := by lib_int
  rw [e2] at h
  exact h

theorem pow_mul2 : ∀ a b : Nat, 2 ^ a * 2 ^ a * (b * b) = (2 ^ a * b) * (2 ^ a * b)
  | a, b => by
    generalize 2 ^ a = p
    lib_nat

theorem four_pow : ∀ a : Nat, 4 ^ a = 2 ^ a * 2 ^ a
  | 0 => rfl
  | a + 1 => by
    show 4 ^ a * 4 = 2 ^ a * 2 * (2 ^ a * 2)
    rw [four_pow a]
    generalize 2 ^ a = p
    lib_nat

/-- **zs4_lin**. -/
theorem zs4_lin (k : Nat) (v : Nat → Nat → Nat) (N : Nat) (hN : 2 * 4 ^ (20 * k + 2) * 15 ^ N < 4 ^ N * 4 ^ N) :
    Exists fun x : Nat → Nat => (∀ i, x i ≤ 1) ∧ (∀ t, t < k → md 6 (sumN (fun i => x i * v i t) N) = 0) ∧
      (md 4 (sumN x N) = 2 ∨ md 4 (sumN x N) = 3) := by
  have hz : ∀ t, t < k → (fun _ => (0 : Nat)) t < 6 := fun _ _ => Nat.zero_lt_succ 5
  cases e2 : decide ((Q k v N (fun _ => 0)).2.2.1 = 0) with
  | false =>
    have hne : gt (Q k v N (fun _ => 0)) 2 ≠ 0 := fun h => by
      have : decide ((Q k v N (fun _ => 0)).2.2.1 = 0) = true := decide_eq_true h
      rw [e2] at this; exact Bool.noConfusion this
    have ⟨x, hx1, hx2, hx3⟩ := wit k v N (fun _ => 0) 2 (by decide) hz hne
    exact ⟨x, hx1, hx2, Or.inl hx3⟩
  | true =>
    cases e3 : decide ((Q k v N (fun _ => 0)).2.2.2 = 0) with
    | false =>
      have hne : gt (Q k v N (fun _ => 0)) 3 ≠ 0 := fun h => by
        have : decide ((Q k v N (fun _ => 0)).2.2.2 = 0) = true := decide_eq_true h
        rw [e3] at this; exact Bool.noConfusion this
      have ⟨x, hx1, hx2, hx3⟩ := wit k v N (fun _ => 0) 3 (by decide) hz hne
      exact ⟨x, hx1, hx2, Or.inr hx3⟩
    | true =>
      have hb := no_good_bound k v N (of_decide_eq_true e2) (of_decide_eq_true e3)
      generalize hFd : F k v (fun _ => true) N (fun _ => 0) = Fv at hb
      have hc := LibAccDavMask.zs_count_lin N k v
      rw [hFd] at hc
      -- 4^N F^2 <= 2 * 15^N  (Nat)
      have hb' : 4 ^ N * (Fv * Fv) ≤ 2 * 15 ^ N := by
        cases Nat.lt_or_ge (2 * 15 ^ N) (4 ^ N * (Fv * Fv)) with
        | inr q => exact q
        | inl q => exact absurd hb (fun hn => nn_neg _ _ q hn)
      -- 4^N <= 4^(20k+2) F^2
      have hsq : 4 ^ N ≤ 4 ^ (20 * k + 2) * (Fv * Fv) := by
        rw [four_pow N, four_pow (20 * k + 2), pow_mul2, show 2 * (10 * k + 1) = 20 * k + 2 by lib_nat] at *
        exact Nat.mul_le_mul hc hc
      have : 4 ^ N * 4 ^ N ≤ 2 * 4 ^ (20 * k + 2) * 15 ^ N := by
        calc 4 ^ N * 4 ^ N ≤ 4 ^ N * (4 ^ (20 * k + 2) * (Fv * Fv)) := Nat.mul_le_mul_left _ hsq
          _ = 4 ^ (20 * k + 2) * (4 ^ N * (Fv * Fv)) := by
              generalize 4 ^ N = a; generalize 4 ^ (20 * k + 2) = b; generalize Fv * Fv = c; lib_nat
          _ ≤ 4 ^ (20 * k + 2) * (2 * 15 ^ N) := Nat.mul_le_mul_left _ hb'
          _ = 2 * 4 ^ (20 * k + 2) * 15 ^ N := by
              generalize 4 ^ (20 * k + 2) = b; generalize 15 ^ N = c; lib_nat
      exact absurd hN (Nat.not_lt_of_ge this)

end LibAccZs4Lin

#print axioms LibAccZs4Lin.zs4_lin
#print axioms LibAccZs4Lin.no_good_bound
#print axioms LibAccZs4Lin.coef_le
#print axioms LibAccZs4Lin.q_F
#print axioms LibAccZs4Lin.isZ_eqB
#print axioms LibAccZs4Lin.isZ_agree
#print axioms LibAccZs4Lin.mod6
#print axioms LibAccZs4Lin.key_id
#print axioms LibAccZs4Lin.pow_mul2
#print axioms LibAccZs4Lin.four_pow

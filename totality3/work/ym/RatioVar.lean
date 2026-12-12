/-
  ym/RatioVar — T45, G78f (b2): the bond-moving ratio bound with a variable, eventually nonincreasing ratio.
  If H ≥ 0, H_{k+1} ≤ ρ_k H_k for all k, and ρ_k ≤ ρ_c for k ≥ c where 2c ≤ m, then C_{m+1} ≤ 2ρ_c C_m for every
  truncation (each pair of C_{m+1} raises from a pair of C_m by its larger index, which is ≥ c whenever the
  Clebsch–Gordan coefficient is nonzero). Variant of RatioClass.shift_sigma. Lean 4 core only, no axioms.
-/
import ym.RatioClass
import ym.SecondRingStep
import ym.RatioStep
import ym.FlowStep
import ym.HeatL1All
import ym.HeatSecondStep

namespace RatioVar

open YMChain LinkIntegral SU2Char QBinom SecondRingC1 SecondRingShift RatioClass HeatPair MigdalCone

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- one raising step with the variable ratio: for j ≤ k + 1, T(m+1, j, k+1) ≤ ρ_c·T(m, j, k) -/
theorem step_v (h1 : O.le K.zero K.one) (H : Nat → R) (hH : ∀ j, O.le K.zero (H j)) (ρv : Nat → R)
    (hρv : ∀ k, O.le K.zero (ρv k)) (hr : ∀ k, O.le (H (k + 1)) (K.mul (ρv k) (H k))) (c m : Nat) (hc : c + c ≤ m)
    (hmono : ∀ k, c ≤ k → O.le (ρv k) (ρv c)) (j k : Nat) (hjk : j ≤ k + 1) :
    O.le (SecondRingShift.T K H (m + 1) j (k + 1)) (K.mul (ρv c) (SecondRingShift.T K H m j k)) := by
  have Tn := T_nn K O h1 H hH m j k
  cases Nat.lt_or_ge k c with
  | inl hkc =>
    have z : Fusion.cg j (k + 1) (m + 1) = 0 := by
      apply Fusion.cg_top
      have a : j + (k + 1) ≤ (k + 1) + (k + 1) := Nat.add_le_add_right hjk (k + 1)
      have b : (k + 1) + (k + 1) ≤ c + c := Nat.add_le_add hkc hkc
      exact Nat.lt_succ_of_le (Nat.le_trans a (Nat.le_trans b hc))
    unfold SecondRingShift.T at Tn ⊢
    rw [z]
    have e : K.mul (cN K 0) (K.mul (H j) (H (k + 1))) = K.zero := by unfold cN; lib_ring
    rw [e]
    exact O.mul_nonneg _ _ (hρv c) Tn
  | inr hkc =>
    have hc' : Fusion.cg j (k + 1) (m + 1) = Fusion.cg j k m := CgShift.cg_shift j k m hjk
    have r' : O.le (H (k + 1)) (K.mul (ρv c) (H k)) :=
      O.le_trans _ _ _ (hr k) (O.mul_le_mul_right _ _ (H k) (hmono k hkc) (hH k))
    unfold SecondRingShift.T; rw [hc']
    have nc := SU2CharExp.cN_nn K O h1 (Fusion.cg j k m)
    have := O.mul_le_mul_right _ _ (K.mul (cN K (Fusion.cg j k m)) (H j)) r' (O.mul_nonneg _ _ nc (hH j))
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ this (TripleE.le_of_eq' K O _ _ ?_))
    · lib_ring
    · lib_ring

/-- termwise matching with the variable ratio -/
theorem tw_v (h1 : O.le K.zero K.one) (H : Nat → R) (hH : ∀ j, O.le K.zero (H j)) (ρv : Nat → R)
    (hρv : ∀ k, O.le K.zero (ρv k)) (hr : ∀ k, O.le (H (k + 1)) (K.mul (ρv k) (H k))) (c m : Nat) (hc : c + c ≤ m)
    (hmono : ∀ k, c ≤ k → O.le (ρv k) (ρv c)) (j k : Nat) :
    O.le (SecondRingShift.T K H (m + 1) j k) (K.mul (ρv c) (K.add (sh K (fun k' => SecondRingShift.T K H m j k') k)
      (sh K (fun j' => SecondRingShift.T K H m j' k) j))) := by
  have hρ := hρv c
  have hA := sh_nn K O (fun k' => SecondRingShift.T K H m j k') (T_nn K O h1 H hH m j) k
  have hB := sh_nn K O (fun j' => SecondRingShift.T K H m j' k) (fun j' => T_nn K O h1 H hH m j' k) j
  have hR : O.le K.zero (K.mul (ρv c) (K.add (sh K (fun k' => SecondRingShift.T K H m j k') k) (sh K (fun j' => SecondRingShift.T K H m j' k) j))) := by
    have := O.add_le_add _ _ _ _ hA hB
    rw [show K.add K.zero K.zero = K.zero by lib_ring] at this
    exact O.mul_nonneg _ _ hρ this
  have z0 : SecondRingShift.T K H (m + 1) 0 0 = K.zero := SecondRingAll.T_zero0 K H m
  cases Nat.le_total j k with
  | inl hjk =>
    cases k with
    | zero =>
      have e : j = 0 := Nat.le_antisymm hjk (Nat.zero_le _)
      subst e; rw [z0]; exact hR
    | succ k =>
      have step := step_v K O h1 H hH ρv hρv hr c m hc hmono j k hjk
      refine O.le_trans _ _ _ step ?_
      have := O.mul_le_mul_right _ _ (ρv c) (O.add_le_add _ _ _ _ (O.le_refl (sh K (fun k' => SecondRingShift.T K H m j k') (k + 1))) hB) hρ
      rw [show K.add (sh K (fun k' => SecondRingShift.T K H m j k') (k + 1)) K.zero = SecondRingShift.T K H m j k by
        show K.add (SecondRingShift.T K H m j k) K.zero = _; lib_ring] at this
      rw [K.mul_comm (ρv c) (SecondRingShift.T K H m j k), K.mul_comm (ρv c)]; exact this
  | inr hkj =>
    cases j with
    | zero =>
      have e : k = 0 := Nat.le_antisymm hkj (Nat.zero_le _)
      subst e; rw [z0]; exact hR
    | succ j =>
      -- symmetric: swap the roles via T(n, a, b) = T(n, b, a)
      have sw : ∀ n a b, SecondRingShift.T K H n a b = SecondRingShift.T K H n b a := fun n a b => by
        unfold SecondRingShift.T; rw [L1Full.cg_comm]; lib_ring
      have step0 := step_v K O h1 H hH ρv hρv hr c m hc hmono k j hkj
      have step : O.le (SecondRingShift.T K H (m + 1) (j + 1) k) (K.mul (ρv c) (SecondRingShift.T K H m j k)) := by
        rw [sw (m + 1) (j + 1) k, sw m j k]; exact step0
      refine O.le_trans _ _ _ step ?_
      have := O.mul_le_mul_right _ _ (ρv c) (O.add_le_add _ _ _ _ hA (O.le_refl (sh K (fun j' => SecondRingShift.T K H m j' k) (j + 1)))) hρ
      rw [show K.add K.zero (sh K (fun j' => SecondRingShift.T K H m j' k) (j + 1)) = SecondRingShift.T K H m j k by
        show K.add K.zero (SecondRingShift.T K H m j k) = _; lib_ring] at this
      rw [K.mul_comm (ρv c) (SecondRingShift.T K H m j k), K.mul_comm (ρv c)]; exact this

/-- **C_{m+1} ≤ 2ρ_c C_m with a variable ratio** (every truncation) -/
theorem shift_var (h1 : O.le K.zero K.one) (H : Nat → R) (hH : ∀ j, O.le K.zero (H j)) (ρv : Nat → R)
    (hρv : ∀ k, O.le K.zero (ρv k)) (hr : ∀ k, O.le (H (k + 1)) (K.mul (ρv k) (H k))) (c m L : Nat) (hc : c + c ≤ m)
    (hmono : ∀ k, c ≤ k → O.le (ρv k) (ρv c)) (ρ : R) (eρ : ρ = ρv c) :
    O.le (C K H L (m + 1)) (K.mul (K.add ρ ρ) (C K H L m)) := by
  have hρ : O.le K.zero ρ := by rw [eρ]; exact hρv c
  rw [SecondRingShift.C_eq, SecondRingShift.C_eq]
  have tw : ∀ j k, O.le (SecondRingShift.T K H (m + 1) j k) (K.mul ρ (K.add (sh K (fun k' => SecondRingShift.T K H m j k') k)
      (sh K (fun j' => SecondRingShift.T K H m j' k) j))) := fun j k => by
    rw [eρ]; exact tw_v K O h1 H hH ρv hρv hr c m hc hmono j k
  have s1 := sumN_mono K O _ _ (fun j => sumN_mono K O _ _ (fun k => tw j k) L) L
  refine O.le_trans _ _ _ s1 ?_
  -- split the double sum of ρ(A + B)
  have eS : sumN K (fun j => sumN K (fun k => K.mul ρ (K.add (sh K (fun k' => SecondRingShift.T K H m j k') k)
      (sh K (fun j' => SecondRingShift.T K H m j' k) j))) L) L
      = K.mul ρ (K.add (sumN K (fun j => sumN K (sh K (fun k' => SecondRingShift.T K H m j k')) L) L)
          (sumN K (sh K (fun j' => sumN K (fun k => SecondRingShift.T K H m j' k) L)) L)) := by
    rw [← sumN_add, ← sumN_mul]
    apply SecondRing.sumN_ext_lt K _ _ L
    intro j _
    cases j with
    | zero =>
      show sumN K (fun k => K.mul ρ (K.add (sh K (fun k' => SecondRingShift.T K H m 0 k') k) K.zero)) L
        = K.mul ρ (K.add (sumN K (sh K (fun k' => SecondRingShift.T K H m 0 k')) L) K.zero)
      rw [show K.add (sumN K (sh K (fun k' => SecondRingShift.T K H m 0 k')) L) K.zero = sumN K (sh K (fun k' => SecondRingShift.T K H m 0 k')) L by lib_ring,
        ← sumN_mul]
      apply SecondRing.sumN_ext_lt K _ _ L; intro k _; lib_ring
    | succ j =>
      show _ = K.mul ρ (K.add (sumN K (sh K (fun k' => SecondRingShift.T K H m (j + 1) k')) L) (sumN K (fun k => SecondRingShift.T K H m j k) L))
      rw [← sumN_add, ← sumN_mul]; rfl
  rw [eS, show K.mul (K.add ρ ρ) (sumN K (fun j => sumN K (fun k => SecondRingShift.T K H m j k) L) L)
      = K.mul ρ (K.add (sumN K (fun j => sumN K (fun k => SecondRingShift.T K H m j k) L) L)
          (sumN K (fun j => sumN K (fun k => SecondRingShift.T K H m j k) L) L)) by lib_ring]
  rw [K.mul_comm ρ, K.mul_comm ρ]
  apply O.mul_le_mul_right _ _ _ _ hρ
  apply O.add_le_add
  · exact sumN_mono K O _ _ (fun j => sh_sum_le K O _ (T_nn K O h1 H hH m j) L) L
  · exact sh_sum_le K O _ (fun j => sumN_nn K O _ (T_nn K O h1 H hH m j) L) L

/-- **list form**: for a nonnegative list X with X_{k+1} ≤ ρ_k X_k (ρ eventually nonincreasing from c, 2c ≤ m),
  (X·X)_{m+1} ≤ 2ρ_c (X·X)_m -/
theorem cgc_var (h1 : O.le K.zero K.one) (X : List R) (hX : ∀ k, O.le K.zero (co K X k)) (ρv : Nat → R)
    (hρv : ∀ k, O.le K.zero (ρv k)) (hr : ∀ k, O.le (co K X (k + 1)) (K.mul (ρv k) (co K X k))) (c m : Nat)
    (hc : c + c ≤ m) (hmono : ∀ k, c ≤ k → O.le (ρv k) (ρv c)) :
    O.le (MigdalCone.cgc K X X (m + 1)) (K.mul (K.add (ρv c) (ρv c)) (MigdalCone.cgc K X X m)) := by
  rw [SecondRingStep.cgc_eq K X (m + 1), SecondRingStep.cgc_eq K X m]
  exact shift_var K O h1 (co K X) hX ρv hρv hr c m X.length hc hmono (ρv c) rfl

/-- **decimation at one character**: 0 ≤ Y_{n+1} ≤ ρ·Y_n gives (decM Y)_{n+1} ≤ ρ⁴·(decM Y)_n -/
theorem decM_pt (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (l : List R) (ρ : R)
    (hρ : O.le K.zero ρ) (k : Nat) (hn1 : O.le K.zero (co K l (k + 1))) (hn : O.le K.zero (co K l k))
    (hr : O.le (co K l (k + 1)) (K.mul ρ (co K l k))) :
    O.le (co K (decM K O F 0 l) (k + 1)) (K.mul (pwR K ρ 4) (co K (decM K O F 0 l) k)) := by
  have nn := fun k => SU2CharExp.cN_nn K O h1 k
  have ipos : ∀ k, O.le K.zero (F.inv (cN K (k + 1))) := fun k => F.inv_pos _ (nn _) (GridQ.cN_pos K O h1 h10 k)
  rw [RatioStep.co_decM, RatioStep.co_decM, Nat.zero_add, Nat.zero_add]
  have a := SU2Strong4D.pw_mono K O h1 _ _ hn1 hr 4
  rw [GKS2.pwR_mul] at a
  have b := SU2Strong4D.pw_mono K O h1 _ _ (ipos (k + 1))
    (Lambert.inv_anti K O F _ _ (nn _) (GridQ.cN_pos K O h1 h10 k) (GridQ.cN_pos K O h1 h10 (k + 1))
      (SU2CharExp.cN_mono K O h1 (k + 1) (k + 1 + 1) (Nat.le_succ _))) 3
  have s1 := O.mul_le_mul_right _ _ _ a (AreaLower.pw_nn K O _ (ipos (k + 1)) h1 3)
  have s2 := O.mul_le_mul_right _ _ (K.mul (pwR K ρ 4) (pwR K (co K l k) 4)) b
    (O.mul_nonneg _ _ (AreaLower.pw_nn K O ρ hρ h1 4) (AreaLower.pw_nn K O _ hn h1 4))
  have t := O.le_trans _ _ _ s1 (by rw [K.mul_comm (K.mul (pwR K ρ 4) (pwR K (co K l k) 4))]; exact s2)
  rw [show K.mul (pwR K (F.inv (cN K (k + 1))) 3) (K.mul (pwR K ρ 4) (pwR K (co K l k) 4))
    = K.mul (pwR K ρ 4) (K.mul (pwR K (co K l k) 4) (pwR K (F.inv (cN K (k + 1))) 3)) by lib_ring] at t
  exact t

/-- floor of n/2 by recursion (no Nat.div lemmas) -/
def half : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => half n + 1

theorem half_le : ∀ n, half n + half n ≤ n
  | 0 => Nat.le_refl 0
  | 1 => Nat.zero_le 1
  | n + 2 => by
    show half n + 1 + (half n + 1) ≤ n + 2
    have := half_le n
    have e : half n + 1 + (half n + 1) = half n + half n + 2 := by lib_nat
    rw [e]; exact Nat.add_le_add_right this 2

theorem half_mono : ∀ m n, m ≤ n → half m ≤ half n
  | 0, _, _ => Nat.zero_le _
  | 1, n, _ => Nat.zero_le _
  | m + 2, 0, h => absurd h (Nat.not_succ_le_zero _)
  | m + 2, 1, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero _)
  | m + 2, n + 2, h => Nat.succ_le_succ (half_mono m n (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)))

/-- the ratio sequence of the product: ρ′_m = 2ρ_{⌊m/2⌋}; it is nonincreasing wherever ρ is -/
def rho2 (ρv : Nat → R) (m : Nat) : R := K.add (ρv (half m)) (ρv (half m))

/-- **product ratio sequence**: for a nonnegative list X with X_{k+1} ≤ ρ_k X_k and ρ nonincreasing,
  (X·X)_{m+1} ≤ ρ′_m (X·X)_m for every m -/
theorem cgc_rho2 (h1 : O.le K.zero K.one) (X : List R) (hX : ∀ k, O.le K.zero (co K X k)) (ρv : Nat → R)
    (hρv : ∀ k, O.le K.zero (ρv k)) (hr : ∀ k, O.le (co K X (k + 1)) (K.mul (ρv k) (co K X k)))
    (hdec : ∀ a b, a ≤ b → O.le (ρv b) (ρv a)) (m : Nat) :
    O.le (MigdalCone.cgc K X X (m + 1)) (K.mul (rho2 K ρv m) (MigdalCone.cgc K X X m)) :=
  cgc_var K O h1 X hX ρv hρv hr (half m) m (half_le m) (fun k hk => hdec _ _ hk)

theorem rho2_nn (ρv : Nat → R) (hρv : ∀ k, O.le K.zero (ρv k)) (m : Nat) : O.le K.zero (rho2 K ρv m) := by
  have := O.add_le_add _ _ _ _ (hρv (half m)) (hρv (half m))
  rw [show K.add K.zero K.zero = K.zero by lib_ring] at this; exact this

theorem rho2_dec (ρv : Nat → R) (hdec : ∀ a b, a ≤ b → O.le (ρv b) (ρv a)) (a b : Nat) (h : a ≤ b) :
    O.le (rho2 K ρv b) (rho2 K ρv a) :=
  O.add_le_add _ _ _ _ (hdec _ _ (half_mono a b h)) (hdec _ _ (half_mono a b h))

/-- the product list inherits a nonincreasing ratio sequence ρ′ = rho2 ρ -/
theorem prodL_rho2 (h1 : O.le K.zero K.one) (X : List R) (M : Nat) (hX : X.length = M + 2)
    (hXn : ∀ k, O.le K.zero (co K X k)) (ρv : Nat → R) (hρv : ∀ k, O.le K.zero (ρv k))
    (hr : ∀ k, O.le (co K X (k + 1)) (K.mul (ρv k) (co K X k))) (hdec : ∀ a b, a ≤ b → O.le (ρv b) (ρv a)) :
    (∀ k, O.le K.zero (co K (L1Full.prodL K X M) k)) ∧
      ∀ m, O.le (co K (L1Full.prodL K X M) (m + 1)) (K.mul (rho2 K ρv m) (co K (L1Full.prodL K X M) m)) := by
  refine ⟨fun k => ?_, fun m => ?_⟩
  · rw [L1Full.co_prodL K X M hX]; exact HeatL1All.cgc_nn K O X X (M + 1) hX hXn hXn k
  · rw [L1Full.co_prodL K X M hX, L1Full.co_prodL K X M hX]
    exact cgc_rho2 K O h1 X hXn ρv hρv hr hdec m

/-- **the tail ratio after one MK step**: (mk X)_{n+1} ≤ (ρ″_n)⁴ (mk X)_n with ρ″ = rho2 (rho2 ρ) -/
theorem mk_rho (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (M : Nat)
    (hX : X.length = M + 2) (hXn : ∀ k, O.le K.zero (co K X k)) (ρv : Nat → R) (hρv : ∀ k, O.le K.zero (ρv k))
    (hr : ∀ k, O.le (co K X (k + 1)) (K.mul (ρv k) (co K X k))) (hdec : ∀ a b, a ≤ b → O.le (ρv b) (ρv a)) (n : Nat) :
    O.le (co K (FlowStep.mk K O F X M) (n + 1)) (K.mul (pwR K (rho2 K (rho2 K ρv) n) 4) (co K (FlowStep.mk K O F X M) n)) := by
  have Y := prodL_rho2 K O h1 X M hX hXn ρv hρv hr hdec
  have lY : (L1Full.prodL K X M).length = 2 * M + 1 + 2 := HeatSecondStep.len_prodL K X M
  have Z := prodL_rho2 K O h1 _ (2 * M + 1) lY Y.1 (rho2 K ρv) (rho2_nn K O ρv hρv) Y.2 (rho2_dec K O ρv hdec)
  unfold FlowStep.mk FlowStep.Ysq
  exact decM_pt K O F h1 h10 _ _ (rho2_nn K O _ (rho2_nn K O ρv hρv) n) n (Z.1 (n + 1)) (Z.1 n) (Z.2 n)

end RatioVar

#print axioms RatioVar.step_v
#print axioms RatioVar.tw_v
#print axioms RatioVar.shift_var
#print axioms RatioVar.cgc_var
#print axioms RatioVar.decM_pt
#print axioms RatioVar.half_le
#print axioms RatioVar.half_mono
#print axioms RatioVar.cgc_rho2
#print axioms RatioVar.rho2_nn
#print axioms RatioVar.rho2_dec
#print axioms RatioVar.prodL_rho2
#print axioms RatioVar.mk_rho

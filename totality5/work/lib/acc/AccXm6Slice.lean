/-
  lib/acc/AccXm6Slice.lean — T46 shared library, P vs NP cell 5' (round 1193, ladder U6 of slice_unc; wall W66beta).
  xm6_slice: depth-2 circuit, standard MOD_6 bottom gates G (any weights, any constants) on n = 2k inputs, top any
  function phi of the number of gates on, computing the second count bit. If phi is constant on a mod-3 class of gate
  counts that some input reaches (the beta(r) = 0 branch of phi = alpha(c mod 3) xor [c odd] beta(c mod 3)), then
  2^n <= M^2, M = 1 + K + K^2, K = |G| kW n, so |G| >= 2^(n/4)/poly(n).
  Route: the class indicator has the short mod-3 expansion of AccXm6W (cWE, expP); walsh_le_len (an expansion of
  length L hits every mod-3 Walsh support point, via supp_hit) and slice_unc (AccSliceUnc).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSliceUnc
namespace LibAccXm6Slice
open LibAccFpDeg LibAccWalsh3 LibAccB2Walsh LibAccB2Aff LibAccSpars LibAccXm3Par LibAccXm6Top3 LibAccXm6W LibAccXm6Sep
open LibAccE2Polar LibAccSliceUnc
open LibAccUnc3 (Z3 nz)
open LibAccUnc3.Z3
open LibAccResid3 (r3 r3_lt r3_dv)

theorem nz01 (z : Z3) : nz z = 0 ∨ nz z = 1 := by
  cases z
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl

theorem res12u : ∀ (a t : Int) (u : Nat), nz (toZ u) = 1 → a - ((u : Nat) : Int) = 3 * t → u < 3 →
    a = 3 * t + 1 ∨ a = 3 * t + 2
  | _, _, 0, h, _, _ => absurd h (fun e => Nat.noConfusion (show 0 = 1 from e))
  | a, t, 1, _, ht, _ =>
    have ht' : a - 1 = 3 * t := ht
    Or.inl (by rw [← ht']; lib_int)
  | a, t, 2, _, ht, _ =>
    have ht' : a - 2 = 3 * t := ht
    Or.inr (by rw [← ht']; lib_int)
  | _, _, u + 3, _, _, hl => absurd hl (no3 u)

theorem res12 (a : Int) (h : nz (red a) = 1) : ∃ k : Int, a = 3 * k + 1 ∨ a = 3 * k + 2 := by
  obtain ⟨t, ht⟩ := r3_dv a
  exact ⟨t, res12u a t (r3 a) h ht (r3_lt a)⟩

/-- **Expansion length bounds the mod-3 Walsh support.** -/
theorem walsh_le_len (n : Nat) (g : List Bool → Int) (L : List (List Bool × Int)) (hL : lenOK n L)
    (hg : ∀ x, x.length = n → CongM 3 (g x) (evL L x)) :
    sumN n (fun m => nz (red (sumV n (fun x => g x * eps m x)))) ≤ L.length := by
  rw [← sumN_cnt n L hL]
  exact sumN_le n _ _ (fun m hm => by
    cases nz01 (red (sumV n (fun x => g x * eps m x))) with
    | inl h0 => rw [h0]; exact Nat.zero_le _
    | inr h1 => rw [h1]; exact supp_hit n g L hL hg m hm (res12 _ h1))

theorem bI_inj : ∀ a b : Bool, bI a = bI b → a = b
  | false, false, _ => rfl
  | true, true, _ => rfl
  | false, true, h => Int.noConfusion h (fun e => Nat.noConfusion e)
  | true, false, h => Int.noConfusion h (fun e => Nat.noConfusion e)

/-- **xm6_slice (the beta = 0 branch of W66beta).** A depth-2 circuit of standard MOD_6 gates G on n = 2k inputs
    whose top is any function phi of the number of gates on, computing the second count bit, such that phi is
    constant on a mod-3 class {c : triB a0 a1 a2 c} of gate counts that some input reaches, satisfies
    2^n <= M^2 with M = 1 + K + K^2, K = |G| kW n; so |G| >= 2^(n/4) / poly(n). -/
theorem xm6_slice (k : Nat) (G : List (List Nat × Nat)) (hG : allW (2 * k) G) (φ : Nat → Bool)
    (hc : ∀ x, x.length = 2 * k → bI (φ (cntGW G x)) = get4 base (cntB x))
    (a0 a1 a2 κ : Bool) (hβ : ∀ c, triB a0 a1 a2 c = true → φ c = κ)
    (x0 : List Bool) (hx0 : x0.length = 2 * k) (hr : triB a0 a1 a2 (cntGW G x0) = true) :
    2 ^ (2 * k) ≤ (1 + G.length * kW (2 * k) + G.length * kW (2 * k) * (G.length * kW (2 * k))) *
      (1 + G.length * kW (2 * k) + G.length * kW (2 * k) * (G.length * kW (2 * k))) := by
  have h01 : ∀ x, x.length = 2 * k → bI (triB a0 a1 a2 (cntGW G x)) = 0 ∨ bI (triB a0 a1 a2 (cntGW G x)) = 1 :=
    fun x _ => by
      generalize triB a0 a1 a2 (cntGW G x) = b
      cases b
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hcon : ∀ x, x.length = 2 * k → bI (triB a0 a1 a2 (cntGW G x)) = 1 → e2 x = κ := fun x hx h => by
    have hb : triB a0 a1 a2 (cntGW G x) = true := bI_inj _ true h
    have e := hc x hx
    rw [hβ _ hb, ← par_ch2] at e
    exact (bI_inj _ _ e).symm
  have h1 : bI (triB a0 a1 a2 (cntGW G x0)) = 1 := by rw [hr]; rfl
  have hs := slice_unc k (fun x => bI (triB a0 a1 a2 (cntGW G x))) κ h01 hcon x0 hx0 h1
  have hT := walsh_le_len (2 * k) (fun x => bI (triB a0 a1 a2 (cntGW G x)))
    (expP (2 * k) (bI a0) (bI a1) (bI a2) (cWE G)) (ok_expP (2 * k) _ _ _ _ (ok_cWE (2 * k) G hG))
    (fun x hx => by
      show CongM 3 (bI (triB a0 a1 a2 (cntGW G x))) (evL (expP (2 * k) (bI a0) (bI a1) (bI a2) (cWE G)) x)
      rw [evL_expP (2 * k) _ _ _ _ (ok_cWE (2 * k) G hG) x, triB_I]
      exact cm_trans (lag _ _ _ (cntGW G x)) (cm_poly3 _ _ _ (cm_cWE (2 * k) x hx G hG)))
  rw [len_expP, len_cWE (2 * k) G hG] at hT
  exact Nat.le_trans hs (Nat.mul_le_mul hT hT)

end LibAccXm6Slice

#print axioms LibAccXm6Slice.xm6_slice
#print axioms LibAccXm6Slice.walsh_le_len
#print axioms LibAccXm6Slice.res12
#print axioms LibAccXm6Slice.nz01
#print axioms LibAccXm6Slice.bI_inj
#print axioms LibAccXm6Slice.res12u

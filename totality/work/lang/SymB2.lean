/-
  lang/SymB2 — T49 (from A to α, step 7): **the exponent of the Stickelberger product is 1 mod ℓ**.
  For B = Π_(d=1..h) σ(d)(α)^(ℓ−1−d) σ(−d)(α)^(d−1) (StickQs.qsL, ℓ = n + 2 = 2h + 1):
    Σ_d (d^(−1)(ℓ−1−d) + (−d)^(−1)(d−1)) = Σ_d d^(−1)(ℓ − 2d) ≡ −2h ≡ 1 (mod ℓ).
    nu_add, nu_mul     (a + b)·1 = a·1 + b·1, (ab)·1 = (a·1)(b·1) in 𝔽_ℓ
    term               one entry (d = b + 1, a + b = ℓ − 2) contributes −2
    nz_qsL             every d in qsL is nonzero
    expo_qsL           (expo qsL)·1 = c·(−2) for c entries
    expo_one           2h = ℓ − 1 ⇒ (expo qsL)·1 = 1
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.SymB1
import lang.StickQs
import lib.RingTac
import lib.Semi

namespace SymB2

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing

variable (n : Nat)

theorem nu_add (a : Nat) : ∀ b, nsm (ring (n + 1)) (a + b) (ring (n + 1)).one
    = (ring (n + 1)).add (nsm (ring (n + 1)) a (ring (n + 1)).one) (nsm (ring (n + 1)) b (ring (n + 1)).one)
  | 0 => by
    show nsm (ring (n + 1)) a (ring (n + 1)).one = (ring (n + 1)).add (nsm (ring (n + 1)) a (ring (n + 1)).one) (ring (n + 1)).zero
    lib_ring
  | b + 1 => by
    show (ring (n + 1)).add (nsm (ring (n + 1)) (a + b) (ring (n + 1)).one) (ring (n + 1)).one
      = (ring (n + 1)).add (nsm (ring (n + 1)) a (ring (n + 1)).one)
          ((ring (n + 1)).add (nsm (ring (n + 1)) b (ring (n + 1)).one) (ring (n + 1)).one)
    rw [nu_add a b]
    lib_ring

theorem nu_mul (a : Nat) : ∀ b, nsm (ring (n + 1)) (a * b) (ring (n + 1)).one
    = (ring (n + 1)).mul (nsm (ring (n + 1)) a (ring (n + 1)).one) (nsm (ring (n + 1)) b (ring (n + 1)).one)
  | 0 => by
    show (ring (n + 1)).zero = (ring (n + 1)).mul (nsm (ring (n + 1)) a (ring (n + 1)).one) (ring (n + 1)).zero
    lib_ring
  | b + 1 => by
    show nsm (ring (n + 1)) (a * b + a) (ring (n + 1)).one
      = (ring (n + 1)).mul (nsm (ring (n + 1)) a (ring (n + 1)).one)
          ((ring (n + 1)).add (nsm (ring (n + 1)) b (ring (n + 1)).one) (ring (n + 1)).one)
    rw [nu_add n (a * b) a, nu_mul a b]
    lib_ring

/-- −2 in 𝔽_ℓ. -/
def m2 : Zp (n + 1) := (ring (n + 1)).neg ((ring (n + 1)).add (ring (n + 1)).one (ring (n + 1)).one)

/-- n·1 = −2 in 𝔽_(n+2). -/
theorem nu_n : nsm (ring (n + 1)) n (ring (n + 1)).one = m2 n := by
  have h := ZMod.char_p (n + 1)
  have e : nsm (ring (n + 1)) (n + 1 + 1) (ring (n + 1)).one
      = (ring (n + 1)).add (nsm (ring (n + 1)) n (ring (n + 1)).one)
          ((ring (n + 1)).add (ring (n + 1)).one (ring (n + 1)).one) := by
    show (ring (n + 1)).add ((ring (n + 1)).add (nsm (ring (n + 1)) n (ring (n + 1)).one) (ring (n + 1)).one) (ring (n + 1)).one = _
    lib_ring
  rw [e] at h
  show _ = (ring (n + 1)).neg ((ring (n + 1)).add (ring (n + 1)).one (ring (n + 1)).one)
  calc nsm (ring (n + 1)) n (ring (n + 1)).one
      = (ring (n + 1)).add ((ring (n + 1)).add (nsm (ring (n + 1)) n (ring (n + 1)).one)
          ((ring (n + 1)).add (ring (n + 1)).one (ring (n + 1)).one))
          ((ring (n + 1)).neg ((ring (n + 1)).add (ring (n + 1)).one (ring (n + 1)).one)) := by lib_ring
    _ = (ring (n + 1)).add (ring (n + 1)).zero
          ((ring (n + 1)).neg ((ring (n + 1)).add (ring (n + 1)).one (ring (n + 1)).one)) := by rw [h]
    _ = _ := by lib_ring

variable (hℓ : ∀ d, Dv d (n + 1 + 1) → d = 1 ∨ d = n + 1 + 1)

include hℓ in
/-- **one entry contributes −2**: d = b + 1 ≠ 0, a + b = ℓ − 2. -/
theorem term (a b : Nat) (hab : a + b = n) (d : Zp (n + 1)) (hd : d = mk (n + 1) (b + 1)) (hd0 : d ≠ (ring (n + 1)).zero) :
    nsm (ring (n + 1)) ((pw (ring (n + 1)) d n).val * a
        + (pw (ring (n + 1)) ((ring (n + 1)).mul (StickBB.e (n + 1)) d) n).val * b) (ring (n + 1)).one = m2 n := by
  have h1 := SymB1.inv_ne n hℓ d hd0
  have h2 := SymB1.inv_ne n hℓ _ (SymB1.ed_ne n d hd0)
  rw [nu_add, nu_mul, nu_mul, ZMod.every_elem, ZMod.every_elem]
  generalize pw (ring (n + 1)) d n = c1 at h1 ⊢
  generalize pw (ring (n + 1)) ((ring (n + 1)).mul (StickBB.e (n + 1)) d) n = c2 at h2 ⊢
  have hee := StickBB.e_sq (n + 1)
  have hc2 : c2 = (ring (n + 1)).mul c1 (StickBB.e (n + 1)) := by
    calc c2 = (ring (n + 1)).mul c2 ((ring (n + 1)).mul c1 d) := by rw [h1]; lib_ring
      _ = (ring (n + 1)).mul ((ring (n + 1)).mul c2 ((ring (n + 1)).mul (StickBB.e (n + 1)) d)) ((ring (n + 1)).mul c1 (StickBB.e (n + 1))) := by
          rw [show (ring (n + 1)).mul ((ring (n + 1)).mul c2 ((ring (n + 1)).mul (StickBB.e (n + 1)) d)) ((ring (n + 1)).mul c1 (StickBB.e (n + 1)))
              = (ring (n + 1)).mul ((ring (n + 1)).mul c2 ((ring (n + 1)).mul c1 d)) ((ring (n + 1)).mul (StickBB.e (n + 1)) (StickBB.e (n + 1))) by lib_ring, hee]
          lib_ring
      _ = (ring (n + 1)).mul c1 (StickBB.e (n + 1)) := by rw [h2]; lib_ring
  have ha : nsm (ring (n + 1)) a (ring (n + 1)).one
      = (ring (n + 1)).add (m2 n) ((ring (n + 1)).neg (nsm (ring (n + 1)) b (ring (n + 1)).one)) := by
    have h3 := nu_add n a b
    rw [hab, nu_n] at h3
    rw [h3]
    lib_ring
  have hdb : d = (ring (n + 1)).add (nsm (ring (n + 1)) b (ring (n + 1)).one) (ring (n + 1)).one := by
    rw [hd, ← CycUnit.nsm_mk]
    rfl
  rw [hc2, ha]
  rw [hdb] at h1
  unfold m2 at ⊢
  show _ = (ring (n + 1)).neg ((ring (n + 1)).add (ring (n + 1)).one (ring (n + 1)).one)
  unfold StickBB.e
  generalize nsm (ring (n + 1)) b (ring (n + 1)).one = B at h1 ⊢
  calc (ring (n + 1)).add ((ring (n + 1)).mul c1 ((ring (n + 1)).add ((ring (n + 1)).neg ((ring (n + 1)).add (ring (n + 1)).one (ring (n + 1)).one)) ((ring (n + 1)).neg B)))
        ((ring (n + 1)).mul ((ring (n + 1)).mul c1 ((ring (n + 1)).neg (ring (n + 1)).one)) B)
      = (ring (n + 1)).neg ((ring (n + 1)).add ((ring (n + 1)).mul c1 ((ring (n + 1)).add B (ring (n + 1)).one))
          ((ring (n + 1)).mul c1 ((ring (n + 1)).add B (ring (n + 1)).one))) := by lib_ring
    _ = (ring (n + 1)).neg ((ring (n + 1)).add (ring (n + 1)).one (ring (n + 1)).one) := by rw [h1]

theorem nz_qsL : ∀ c i j, c ≤ j → i + j = n → SymB1.NZ n (StickQs.qsL n i j c)
  | 0, _, _, _, _ => True.intro
  | c + 1, _, 0, hc, _ => absurd hc (Nat.not_succ_le_zero c)
  | c + 1, i, j' + 1, hc, hs => by
    refine ⟨fun h0 => ?_, nz_qsL c (i + 1) j' (Nat.le_of_succ_le_succ hc) ((show i + 1 + j' = i + (j' + 1) by lib_nat).trans hs)⟩
    have hi : i ≤ n := hs ▸ Nat.le_add_right i (j' + 1)
    have hv := congrArg Subtype.val h0
    have e1 : (mk (n + 1) (i + 1)).val = i + 1 := md_small (n + 1) (i + 1) (Nat.succ_le_succ (Nat.succ_le_succ hi))
    have e0 : ((ring (n + 1)).zero).val = 0 := md_small (n + 1) 0 (Nat.zero_lt_succ (n + 1))
    rw [e1, e0] at hv
    exact Nat.noConfusion hv

include hℓ in
/-- **(expo qsL)·1 = c·(−2)**. -/
theorem expo_qsL : ∀ c i j, c ≤ j → i + j = n →
    nsm (ring (n + 1)) (SymB1.expo n (StickQs.qsL n i j c)) (ring (n + 1)).one = nsm (ring (n + 1)) c (m2 n)
  | 0, _, _, _, _ => rfl
  | c + 1, _, 0, hc, _ => absurd hc (Nat.not_succ_le_zero c)
  | c + 1, i, j' + 1, hc, hs => by
    have hnz := nz_qsL n (c + 1) i (j' + 1) hc hs
    have ih := expo_qsL c (i + 1) j' (Nat.le_of_succ_le_succ hc) ((show i + 1 + j' = i + (j' + 1) by lib_nat).trans hs)
    show nsm (ring (n + 1)) ((pw (ring (n + 1)) (mk (n + 1) (i + 1)) n).val * (j' + 1)
        + (pw (ring (n + 1)) ((ring (n + 1)).mul (StickBB.e (n + 1)) (mk (n + 1) (i + 1))) n).val * i
        + SymB1.expo n (StickQs.qsL n (i + 1) j' c)) (ring (n + 1)).one
      = (ring (n + 1)).add (nsm (ring (n + 1)) c (m2 n)) (m2 n)
    rw [nu_add, ih, term n hℓ (j' + 1) i ((show j' + 1 + i = i + (j' + 1) by lib_nat).trans hs) _ rfl hnz.1]
    lib_ring

theorem nsm_scal (x : Zp (n + 1)) : ∀ k, nsm (ring (n + 1)) k x = (ring (n + 1)).mul (nsm (ring (n + 1)) k (ring (n + 1)).one) x
  | 0 => by
    show (ring (n + 1)).zero = (ring (n + 1)).mul (ring (n + 1)).zero x
    lib_ring
  | k + 1 => by
    show (ring (n + 1)).add (nsm (ring (n + 1)) k x) x
      = (ring (n + 1)).mul ((ring (n + 1)).add (nsm (ring (n + 1)) k (ring (n + 1)).one) (ring (n + 1)).one) x
    rw [nsm_scal x k]
    lib_ring

theorem h_le (h : Nat) (hh : n + 1 = h + h) : h ≤ n := by
  cases h with
  | zero => exact Nat.noConfusion hh
  | succ h0 =>
    have e : n = h0 + 1 + h0 := Nat.succ.inj (hh.trans (show h0 + 1 + (h0 + 1) = h0 + 1 + h0 + 1 by lib_nat))
    rw [e]
    exact Nat.le_add_right (h0 + 1) h0

include hℓ in
/-- **the Stickelberger exponent is 1 mod ℓ**: (expo qsL)·1 = 1 when ℓ − 1 = 2h. -/
theorem expo_one (h : Nat) (hh : n + 1 = h + h) :
    nsm (ring (n + 1)) (SymB1.expo n (StickQs.qsL n 0 n h)) (ring (n + 1)).one = (ring (n + 1)).one := by
  rw [expo_qsL n hℓ h 0 n (h_le n h hh) (Nat.zero_add n), nsm_scal]
  have e1 : nsm (ring (n + 1)) (h + h) (ring (n + 1)).one
      = (ring (n + 1)).add (nsm (ring (n + 1)) h (ring (n + 1)).one) (nsm (ring (n + 1)) h (ring (n + 1)).one) := nu_add n h h
  rw [← hh] at e1
  have e2 : nsm (ring (n + 1)) (n + 1) (ring (n + 1)).one = (ring (n + 1)).add (m2 n) (ring (n + 1)).one := by
    rw [← nu_n n]
    rfl
  rw [e2] at e1
  unfold m2 at e1 ⊢
  generalize nsm (ring (n + 1)) h (ring (n + 1)).one = H at e1 ⊢
  calc (ring (n + 1)).mul H ((ring (n + 1)).neg ((ring (n + 1)).add (ring (n + 1)).one (ring (n + 1)).one))
      = (ring (n + 1)).neg ((ring (n + 1)).add H H) := by lib_ring
    _ = (ring (n + 1)).neg ((ring (n + 1)).add ((ring (n + 1)).neg ((ring (n + 1)).add (ring (n + 1)).one (ring (n + 1)).one))
          (ring (n + 1)).one) := by rw [← e1]
    _ = (ring (n + 1)).one := by lib_ring

end SymB2

#print axioms SymB2.nu_add
#print axioms SymB2.nu_mul
#print axioms SymB2.nu_n
#print axioms SymB2.term
#print axioms SymB2.nz_qsL
#print axioms SymB2.expo_qsL
#print axioms SymB2.nsm_scal
#print axioms SymB2.h_le
#print axioms SymB2.expo_one

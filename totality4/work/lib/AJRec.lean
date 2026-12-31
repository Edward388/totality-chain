/-
  lib/AJRec.lean — T46 shared library (G2522, for agent1 (Euler factors of the weight j + 1 CM forms)):
    pw_pw_comm    (a^n)^j = (a^j)^n
    sumF_G        Σ_{γ ∈ G m} γ^j = LibHeckeS.S (π^j) m       (G m = the normalized elements of norm p^m)
    aJ_pow        split p:  aJ(p^m) = (V_m(W_j, p^j), 0)          (W_j = π^j + π̄^j = lucas)
    sumF_mapC, aJ_rat   aJ(n) is rational (conjugation permutes the normalized elements)
    aJ_rec        split p:  aJ(p^{m+2}) = W_j aJ(p^{m+1}) − p^j aJ(p^m)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AJMult2
import lib.ASymCM
import lib.ARat

namespace LibAJRec
open LibInt LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibNrmDec LibNormList
  LibNormSplit LibASum LibHeckeS LibInertA LibFactorStrict LibApq LibAPn LibARec LibAPow LibAHeckeJ
  LibAQPow LibAJMult LibAVPoly LibASymCM LibARat

theorem pw_pw_comm (K : Int) (a : Int × Int) (j : Nat) : ∀ n, pw K (pw K a n) j = pw K (pw K a j) n
  | 0 => by
    show pw K (1, 0) j = (1, 0)
    exact LibAJMult2.pw_one_base K j
  | n + 1 => by
    show pw K (mul K a (pw K a n)) j = mul K (pw K a j) (pw K (pw K a j) n)
    rw [pw_mul_distrib, pw_pw_comm K a j n]

theorem add_comm2 : ∀ a b : Int × Int, add a b = add b a
  | (a1, a2), (b1, b2) => by
    show ((a1 + b1, a2 + b2) : Int × Int) = (b1 + a1, b2 + a2)
    exact pair_eq (by lib_int) (by lib_int)

theorem sumF_G (K : Int) (π : Int × Int) (j : Nat) :
    ∀ m, sumF (fun g => pw K g j) (G K π m) = S K (pw K π j) m
  | 0 => by
    show add (pw K (1, 0) j) (0, 0) = (1, 0)
    rw [LibAJMult2.pw_one_base, add_zero']
  | m + 1 => by
    have hf : ∀ a b, (fun g => pw K g j) (mul K a b) = mul K ((fun g => pw K g j) a) ((fun g => pw K g j) b) :=
      fun a b => pw_mul_distrib K a b j
    show sumF _ (mapM K (cj π) (G K π m) ++ [pw K π (m + 1)]) = add (pw K (pw K π j) (m + 1)) (mul K (cj (pw K π j)) (S K (pw K π j) m))
    rw [sumF_app, sumF_mapM K _ hf, sumF_G K π j m]
    show add (mul K (pw K (cj π) j) _) (add (pw K (pw K π (m + 1)) j) (0, 0)) = _
    rw [add_zero', pw_pw_comm, ← cj_pw, add_comm2]

/-- **aJ(p^m) = V_m(W_j, p^j) at a split prime.** -/
theorem aJ_pow (k e j : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) {p : Nat}
    (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) (m : Nat) :
    aJ k e j (pN p m) = (V (lucas (2 * x + y) (p : Int) j) (powI (p : Int) j) m, 0) := by
  have hD := prime_of_table h1 hp
  have hd : ¬ IDv (p : Int) (4 * ((k + 2 : Nat) : Int) - 1) := by rw [hK]; exact p_ndvd_d hD hp1 hpd
  have hG : aJ k e j (pN p m) = sumF (fun g => pw ((k + 2 : Nat) : Int) g j) (G ((k + 2 : Nat) : Int) (x, y) m) := by
    show sumPow _ j _ = _
    rw [sumPow_eq]
    exact sumF_eq _ _ (nd_nrmL k e _) _ (nd_G k hP hp1 x y hxy hd m) (G_char k e h1 hp hn hpm hK hP hp1 x y hxy hπ m)
  rw [hG, sumF_G]
  generalize hw : pw ((k + 2 : Nat) : Int) (x, y) j = w
  obtain ⟨u, v⟩ := w
  rw [S_int, ← hecke_V]
  have htr : 2 * u + v = lucas (2 * x + y) (p : Int) j := by
    have h := T_int ((k + 2 : Nat) : Int) x y j
    rw [← hxy]
    have hc : pw ((k + 2 : Nat) : Int) (cj (x, y)) j = cj (u, v) := by rw [← cj_pw, hw]
    rw [hw, hc] at h
    have := congrArg Prod.fst h
    show 2 * u + v = (lucas (2 * x + y) (N ((k + 2 : Nat) : Int) x y) j)
    refine Eq.trans ?_ this
    show 2 * u + v = u + (u + v); lib_int
  have hnm : N ((k + 2 : Nat) : Int) u v = powI (p : Int) j := by
    have h := norm_pw ((k + 2 : Nat) : Int) (x, y) j
    rw [hw] at h
    have hx : Nm ((k + 2 : Nat) : Int) (x, y) = (p : Int) := hxy
    rw [hx] at h
    exact h
  rw [htr, hnm]

/-- **The ψ^j recursion at a split prime.** -/
theorem aJ_rec (k e j : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) {p : Nat}
    (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) (m : Nat) :
    (aJ k e j (pN p (m + 2))).1 = lucas (2 * x + y) (p : Int) j * (aJ k e j (pN p (m + 1))).1
      - powI (p : Int) j * (aJ k e j (pN p m)).1 := by
  rw [aJ_pow k e j h1 hp hn hpm hK hP hp1 hpd x y hxy hπ (m + 2), aJ_pow k e j h1 hp hn hpm hK hP hp1 hpd x y hxy hπ (m + 1),
    aJ_pow k e j h1 hp hn hpm hK hP hp1 hpd x y hxy hπ m]
  rfl

theorem sumF_mapC (f : Int × Int → Int × Int) (hf : ∀ g, f (cj g) = cj (f g)) :
    ∀ L : List (Int × Int), sumF f (mapC L) = cj (sumF f L)
  | [] => by show ((0, 0) : Int × Int) = (0 + 0, -0); exact pair_eq (by lib_int) (by lib_int)
  | a :: L => by
    show add (f (cj a)) (sumF f (mapC L)) = cj (add (f a) (sumF f L))
    rw [sumF_mapC f hf L, cj_add, hf]

/-- **aJ(n) is rational.** -/
theorem aJ_rat (k e j : Nat) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (n : Nat) :
    (aJ k e j n).2 = 0 := by
  have hf : ∀ g, (fun g => pw ((k + 2 : Nat) : Int) g j) (cj g) = cj ((fun g => pw ((k + 2 : Nat) : Int) g j) g) :=
    fun g => (cj_pw _ g j).symm
  have hs := sumF_eq (fun g => pw ((k + 2 : Nat) : Int) g j) _ (nd_nrmL k e n) _ (nd_mapC _ (nd_nrmL k e n)) (cj_perm k e hK n)
  rw [sumF_mapC _ hf] at hs
  show (sumPow _ j (nrmL k e n)).2 = 0
  rw [sumPow_eq]
  generalize sumF (fun g => pw ((k + 2 : Nat) : Int) g j) (nrmL k e n) = s at hs ⊢
  obtain ⟨s1, s2⟩ := s
  have e2 : s2 = -s2 := congrArg Prod.snd hs
  have h0 : (2 : Int) * s2 = 0 := by
    calc (2 : Int) * s2 = s2 + s2 := by lib_int
      _ = s2 + -s2 := by rw [← e2]
      _ = 0 := by lib_int
  cases LibPrimeRepUnique.int_mul_zero h0 with
  | inl h => exact absurd h (by decide)
  | inr h => exact h

end LibAJRec

#print axioms LibAJRec.pw_pw_comm
#print axioms LibAJRec.sumF_G
#print axioms LibAJRec.aJ_pow
#print axioms LibAJRec.aJ_rec
#print axioms LibAJRec.sumF_mapC
#print axioms LibAJRec.aJ_rat

#print axioms LibAJRec.add_comm2

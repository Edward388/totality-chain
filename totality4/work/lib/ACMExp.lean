/-
  lib/ACMExp.lean — T46 shared library (G2593, for agent1 (moments of CM Hecke eigenvalues) / agent3 (U(1) vs SU(2) moments)):
    cw              cw 0 0 = 1, cw (n+1) 0 = 2p cw n 1, cw (n+1) (m+1) = cw n m + p cw n (m+2)
    cw_zero         n < m ⇒ cw n m = 0
    lh_expand       abstract: t L_0 = L_1, t L_1 = L_2 + 2p L_0, t L_{m+2} = L_{m+3} + p L_{m+1}
                    ⇒ tⁿ = Σ_{m ≤ n} cw(n, m) L_m
    cw_binom        m + 2r = n ⇒ cw(n, m) = C(n, r) p^r
    lucas_expand    tⁿ = Σ_{m ≤ n} cw(n, m) W'_m(t, p)    (W'_0 = 1, W'_{m+1} = W_{m+1} = π^{m+1} + π̄^{m+1})
    aZ_cm_expand    split p:  aZ(p)ⁿ = Σ_{m ≤ n} C(n, (n−m)/2) p^{(n−m)/2} aJ'_m(p)
                    (binomial expansion of (π + π̄)ⁿ into the Hecke character powers ψ^m, aJ'_0 = 1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AFrobCong
import lib.ASU2Exp
import lib.BinomSym

namespace LibACMExp
open LibInt LibAWeil LibHeckeS LibAHeckeJ LibARat LibASum LibASU2Exp LibGcd LibNormPiA LibNormCS LibPowCover
  LibResNorm LibSignTable LibNormalize LibARec LibFactorStrict

def cw (p : Int) : Nat → Nat → Int
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => 2 * p * cw p n 1
  | n + 1, m + 1 => cw p n m + p * cw p n (m + 2)

theorem cw_zero (p : Int) : ∀ n m, n < m → cw p n m = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, m + 1, h => by
    show cw p n m + p * cw p n (m + 2) = 0
    have h1 : n < m := Nat.lt_of_succ_lt_succ h
    rw [cw_zero p n m h1, cw_zero p n (m + 2) (Nat.lt_trans h1 (Nat.lt_succ_of_lt (Nat.lt_succ_self m)))]
    lib_int

def dn (p : Int) (L : Nat → Int) : Nat → Int
  | 0 => 0
  | 1 => 2 * p * L 0
  | m + 2 => p * L (m + 1)

theorem t_L (t p : Int) (L : Nat → Int) (h0 : t * L 0 = L 1) (h1 : t * L 1 = L 2 + 2 * p * L 0)
    (h2 : ∀ m, t * L (m + 2) = L (m + 3) + p * L (m + 1)) : ∀ m, t * L m = L (m + 1) + dn p L m
  | 0 => by rw [h0]; show L 1 = L 1 + 0; lib_int
  | 1 => h1
  | m + 2 => h2 m

theorem down_sum (p : Int) (L : Nat → Int) (a : Nat → Int) (N : Nat) :
    sr (fun m => a m * dn p L m) (N + 2) = 2 * p * a 1 * L 0 + sr (fun m => p * a (m + 2) * L (m + 1)) N := by
  rw [sr_shift (fun m => a m * dn p L m) (N + 1), sr_shift (fun m => a (m + 1) * dn p L (m + 1)) N]
  show a 0 * 0 + (a 1 * (2 * p * L 0) + sr (fun m => a (m + 1 + 1) * (p * L (m + 1))) N) = _
  have e : ∀ m, (fun m => a (m + 1 + 1) * (p * L (m + 1))) m = (fun m => p * a (m + 2) * L (m + 1)) m := fun m => by
    show a (m + 1 + 1) * (p * L (m + 1)) = p * a (m + 1 + 1) * L (m + 1)
    generalize a (m + 1 + 1) = A; generalize L (m + 1) = B; lib_int
  rw [sr_congr _ _ e N]
  generalize sr (fun m => p * a (m + 2) * L (m + 1)) N = S
  generalize a 0 = A0; generalize a 1 = A1; generalize L 0 = B
  lib_int

/-- **Abstract expansion.** -/
theorem lh_expand (t p : Int) (L : Nat → Int) (h00 : L 0 = 1) (h0 : t * L 0 = L 1) (h1 : t * L 1 = L 2 + 2 * p * L 0)
    (h2 : ∀ m, t * L (m + 2) = L (m + 3) + p * L (m + 1)) : ∀ n, powZ t n = sr (fun m => cw p n m * L m) (n + 1)
  | 0 => by show (1 : Int) = 0 + 1 * L 0; rw [h00]; lib_int
  | n + 1 => by
    show t * powZ t n = _
    rw [lh_expand t p L h00 h0 h1 h2 n, sr_mul]
    have e1 : ∀ m, t * (cw p n m * L m) = cw p n m * L (m + 1) + cw p n m * dn p L m := fun m => by
      have h := t_L t p L h0 h1 h2 m
      calc t * (cw p n m * L m) = cw p n m * (t * L m) := by
            generalize cw p n m = A; generalize L m = B; lib_int
        _ = cw p n m * (L (m + 1) + dn p L m) := by rw [h]
        _ = _ := by generalize cw p n m = A; generalize L (m + 1) = B; generalize dn p L m = C; lib_int
    rw [sr_congr _ _ e1, sr_add]
    -- down part
    have hz1 : cw p n (n + 1) = 0 := cw_zero p n (n + 1) (Nat.lt_succ_self n)
    have hz2 : cw p n (n + 2) = 0 := cw_zero p n (n + 2) (Nat.lt_succ_of_lt (Nat.lt_succ_self n))
    have d1 : sr (fun m => cw p n m * dn p L m) (n + 1) = sr (fun m => cw p n m * dn p L m) (n + 2) := by
      show _ = sr _ (n + 1) + cw p n (n + 1) * dn p L (n + 1)
      rw [hz1]; generalize sr (fun m => cw p n m * dn p L m) (n + 1) = A; generalize dn p L (n + 1) = B; lib_int
    have d2 : sr (fun m => p * cw p n (m + 2) * L (m + 1)) (n + 1) = sr (fun m => p * cw p n (m + 2) * L (m + 1)) n := by
      show sr _ n + p * cw p n (n + 2) * L (n + 1) = _
      rw [hz2]; generalize sr (fun m => p * cw p n (m + 2) * L (m + 1)) n = A; generalize L (n + 1) = B; lib_int
    rw [d1, down_sum p L (cw p n) n, ← d2]
    -- right side
    rw [sr_shift (fun m => cw p (n + 1) m * L m) (n + 1)]
    have e2 : ∀ m, (fun m => cw p (n + 1) m * L m) (m + 1) =
        (fun m => cw p n m * L (m + 1)) m + (fun m => p * cw p n (m + 2) * L (m + 1)) m := fun m => by
      show (cw p n m + p * cw p n (m + 2)) * L (m + 1) = cw p n m * L (m + 1) + p * cw p n (m + 2) * L (m + 1)
      generalize cw p n m = A; generalize cw p n (m + 2) = B; generalize L (m + 1) = C; lib_int
    rw [sr_congr _ _ e2, sr_add]
    show _ = 2 * p * cw p n 1 * L 0 + _
    generalize sr (fun m => cw p n m * L (m + 1)) (n + 1) = A
    generalize sr (fun m => p * cw p n (m + 2) * L (m + 1)) (n + 1) = B
    generalize 2 * p * cw p n 1 * L 0 = C
    lib_int

/-- **The expansion coefficients are binomial.** -/
theorem cw_binom (p : Int) : ∀ n m r, m + 2 * r = n → cw p n m = (LibBinom.C n r : Int) * powZ p r
  | 0, m, r, h => by
    cases m with
    | succ m =>
      have h' : m + 2 * r + 1 = 0 := by rw [← h]; lib_nat
      exact Nat.noConfusion h'
    | zero =>
      cases r with
      | succ r =>
        have h' : 2 * r + 1 + 1 = 0 := by rw [← h]; lib_nat
        exact Nat.noConfusion h'
      | zero => rfl
  | n + 1, 0, r, h => by
    cases r with
    | zero => exact Nat.noConfusion h
    | succ s =>
      have hn : 1 + 2 * s = n := Nat.succ.inj (show 1 + 2 * s + 1 = n + 1 by rw [← h]; lib_nat)
      show 2 * p * cw p n 1 = (LibBinom.C (n + 1) (s + 1) : Int) * (p * powZ p s)
      rw [cw_binom p n 1 s hn]
      have hs : LibBinom.C n (s + 1) = LibBinom.C n s :=
        LibBinomSym.C_symm_add n (s + 1) s (by rw [← hn]; lib_nat)
      have hc : (LibBinom.C (n + 1) (s + 1) : Int) = (LibBinom.C n s : Int) + (LibBinom.C n s : Int) := by
        show ((LibBinom.C n s + LibBinom.C n (s + 1) : Nat) : Int) = _
        rw [hs]; rfl
      rw [hc]
      generalize (LibBinom.C n s : Int) = A
      generalize powZ p s = P
      lib_int
  | n + 1, m + 1, r, h => by
    show cw p n m + p * cw p n (m + 2) = _
    have hn : m + 2 * r = n := Nat.succ.inj (show m + 2 * r + 1 = n + 1 by rw [← h]; lib_nat)
    rw [cw_binom p n m r hn]
    cases r with
    | zero =>
      have hm : m = n := hn
      rw [hm, cw_zero p n (n + 2) (Nat.lt_succ_of_lt (Nat.lt_succ_self n))]
      show (LibBinom.C n 0 : Int) * 1 + p * 0 = (LibBinom.C (n + 1) 0 : Int) * 1
      rw [LibBinom.C_zero_right n, LibBinom.C_zero_right (n + 1)]
      lib_int
    | succ s =>
      rw [cw_binom p n (m + 2) s (by rw [← hn]; lib_nat)]
      show (LibBinom.C n (s + 1) : Int) * (p * powZ p s) + p * ((LibBinom.C n s : Int) * powZ p s) =
        ((LibBinom.C n s + LibBinom.C n (s + 1) : Nat) : Int) * (p * powZ p s)
      show _ = ((LibBinom.C n s : Int) + (LibBinom.C n (s + 1) : Int)) * (p * powZ p s)
      generalize (LibBinom.C n s : Int) = A
      generalize (LibBinom.C n (s + 1) : Int) = B
      generalize powZ p s = P
      lib_int

/-- W'_0 = 1, W'_{m+1} = W_{m+1}. -/
def lh (t p : Int) : Nat → Int
  | 0 => 1
  | m + 1 => lucas t p (m + 1)

/-- **Binomial expansion into Lucas traces.** -/
theorem lucas_expand (t p : Int) (n : Nat) : powZ t n = sr (fun m => cw p n m * lh t p m) (n + 1) := by
  refine lh_expand t p (lh t p) rfl ?_ ?_ ?_ n
  · show t * 1 = t; lib_int
  · show t * t = (t * t - p * 2) + 2 * p * 1; lib_int
  · intro m
    show t * lucas t p (m + 2) = (t * lucas t p (m + 2) - p * lucas t p (m + 1)) + p * lucas t p (m + 1)
    generalize t * lucas t p (m + 2) = A; generalize lucas t p (m + 1) = B; lib_int

/-- aJ'_0 = 1, aJ'_{m+1} = aJ_{m+1}(n). -/
def aJh (k e n : Nat) : Nat → Int
  | 0 => 1
  | m + 1 => (aJ k e (m + 1) n).1

/-- **CM moments: binomial expansion of aZ(p)ⁿ into Hecke character powers** (split p). -/
theorem aZ_cm_expand (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) (n : Nat) :
    powZ (aZ k e p) n = sr (fun m => cw (p : Int) n m * aJh k e p m) (n + 1) := by
  have ea : aZ k e p = 2 * x + y := congrArg Prod.fst (a_split k e h1 hp hn hpm hK hP hp1 hpd x y hxy hπ)
  rw [ea, lucas_expand (2 * x + y) (p : Int) n]
  exact sr_congr _ _ (fun m => by
    cases m with
    | zero => rfl
    | succ m =>
      show cw (p : Int) n (m + 1) * lucas (2 * x + y) (p : Int) (m + 1) = cw (p : Int) n (m + 1) * (aJ k e (m + 1) p).1
      rw [aJ_split k e (m + 1) h1 hp hn hpm hK hP hp1 hpd x y hxy hπ]) (n + 1)

end LibACMExp

#print axioms LibACMExp.cw_zero
#print axioms LibACMExp.down_sum
#print axioms LibACMExp.lh_expand
#print axioms LibACMExp.cw_binom
#print axioms LibACMExp.lucas_expand
#print axioms LibACMExp.aZ_cm_expand

#print axioms LibACMExp.t_L

/-
  lib/AVExp.lean — T46 shared library (G2550, for agent1 / agent3 (moments of Hecke eigenvalues via Hecke operators)):
    bw              weighted ballot numbers: bw 0 0 = 1, bw (n+1) 0 = p bw n 1, bw (n+1) (m+1) = bw n m + p bw n (m+2)
    bw_zero         n < m ⇒ bw n m = 0
    vDown, t_V      t V_m = V_{m+1} + p V_{m−1}
    bw_ballot       m + 2r = n ⇒ bw(n, m) = ballot(n, m) p^r
    v_expand        tⁿ = Σ_{m ≤ n} bw(n, m) V_m(t, p)
    aZ_moment       split p:  aZ(p)ⁿ = Σ_{m ≤ n} bw(n, m) aZ(p^m)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASU2Exp
import lib.AVPoly

namespace LibAVExp
open LibInt LibAVPoly LibAWeil LibASU2Exp LibASU2Mom LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize
  LibASum LibARec LibAMult LibARat LibAPn

def bw (p : Int) : Nat → Nat → Int
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => p * bw p n 1
  | n + 1, m + 1 => bw p n m + p * bw p n (m + 2)

theorem bw_zero (p : Int) : ∀ n m, n < m → bw p n m = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, m + 1, h => by
    show bw p n m + p * bw p n (m + 2) = 0
    have h1 : n < m := Nat.lt_of_succ_lt_succ h
    rw [bw_zero p n m h1, bw_zero p n (m + 2) (Nat.lt_trans h1 (Nat.lt_succ_of_lt (Nat.lt_succ_self m)))]
    lib_int

def vDown (t p : Int) : Nat → Int
  | 0 => 0
  | m + 1 => p * V t p m

theorem t_V (t p : Int) : ∀ m, t * V t p m = V t p (m + 1) + vDown t p m
  | 0 => by show t * 1 = t + 0; lib_int
  | m + 1 => by
    show t * V t p (m + 1) = t * V t p (m + 1) - p * V t p m + p * V t p m
    generalize t * V t p (m + 1) = A
    generalize V t p m = B
    lib_int

/-- **Homogeneous character expansion.** -/
theorem v_expand (t p : Int) : ∀ n, powZ t n = sr (fun m => bw p n m * V t p m) (n + 1)
  | 0 => by show (1 : Int) = 0 + 1 * 1; lib_int
  | n + 1 => by
    show t * powZ t n = _
    rw [v_expand t p n, sr_mul]
    have e1 : ∀ m, t * (bw p n m * V t p m) = bw p n m * V t p (m + 1) + bw p n m * vDown t p m := fun m => by
      have h := t_V t p m
      calc t * (bw p n m * V t p m) = bw p n m * (t * V t p m) := by lib_int
        _ = bw p n m * (V t p (m + 1) + vDown t p m) := by rw [h]
        _ = _ := by lib_int
    rw [sr_congr _ _ e1, sr_add]
    rw [sr_shift (fun m => bw p (n + 1) m * V t p m) (n + 1)]
    have e2 : ∀ m, (fun m => bw p (n + 1) m * V t p m) (m + 1) =
        bw p n m * V t p (m + 1) + p * bw p n (m + 2) * V t p (m + 1) := fun m => by
      show (bw p n m + p * bw p n (m + 2)) * V t p (m + 1) = _
      lib_int
    rw [sr_congr _ _ e2, sr_add]
    rw [sr_shift (fun m => bw p n m * vDown t p m) n]
    have e3 : ∀ m, (fun m => bw p n m * vDown t p m) (m + 1) = p * bw p n (m + 1) * V t p m := fun m => by
      show bw p n (m + 1) * (p * V t p m) = _
      lib_int
    rw [sr_congr _ _ e3]
    have hz1 : bw p n (n + 1) = 0 := bw_zero p n (n + 1) (Nat.lt_succ_self n)
    have hz2 : bw p n (n + 2) = 0 := bw_zero p n (n + 2) (Nat.lt_succ_of_lt (Nat.lt_succ_self n))
    have b1 : sr (fun m => p * bw p n (m + 1) * V t p m) n = sr (fun m => p * bw p n (m + 1) * V t p m) (n + 1) := by
      show _ = sr _ n + p * bw p n (n + 1) * V t p n
      rw [hz1]; generalize sr (fun m => p * bw p n (m + 1) * V t p m) n = A; lib_int
    have b2 : sr (fun m => p * bw p n (m + 2) * V t p (m + 1)) (n + 1) = sr (fun m => p * bw p n (m + 2) * V t p (m + 1)) n := by
      show sr _ n + p * bw p n (n + 2) * V t p (n + 1) = _
      rw [hz2]; generalize sr (fun m => p * bw p n (m + 2) * V t p (m + 1)) n = A; lib_int
    rw [b1, sr_shift (fun m => p * bw p n (m + 1) * V t p m) n, b2]
    show sr (fun m => bw p n m * V t p (m + 1)) (n + 1) + (bw p n 0 * vDown t p 0 +
      (p * bw p n (0 + 1) * V t p 0 + sr (fun m => p * bw p n (m + 1 + 1) * V t p (m + 1)) n)) =
      p * bw p n 1 * V t p 0 + (sr (fun m => bw p n m * V t p (m + 1)) (n + 1) +
        sr (fun m => p * bw p n (m + 2) * V t p (m + 1)) n)
    show sr (fun m => bw p n m * V t p (m + 1)) (n + 1) + (bw p n 0 * 0 +
      (p * bw p n 1 * V t p 0 + sr (fun m => p * bw p n (m + 2) * V t p (m + 1)) n)) = _
    generalize sr (fun m => bw p n m * V t p (m + 1)) (n + 1) = A
    generalize sr (fun m => p * bw p n (m + 2) * V t p (m + 1)) n = B
    generalize p * bw p n 1 * V t p 0 = C
    generalize bw p n 0 = Z
    lib_int

/-- **Weighted ballot numbers are ballot numbers times powers of p.** -/
theorem bw_ballot (p : Int) : ∀ n m r, m + 2 * r = n → bw p n m = (ballot n m : Int) * powZ p r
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
      show p * bw p n 1 = (ballot n 1 : Int) * (p * powZ p s)
      rw [bw_ballot p n 1 s hn]
      generalize (ballot n 1 : Int) = A
      generalize powZ p s = P
      lib_int
  | n + 1, m + 1, r, h => by
    show bw p n m + p * bw p n (m + 2) = ((ballot n m + ballot n (m + 2) : Nat) : Int) * powZ p r
    show _ = ((ballot n m : Int) + (ballot n (m + 2) : Int)) * powZ p r
    have hn : m + 2 * r = n := Nat.succ.inj (show m + 2 * r + 1 = n + 1 by rw [← h]; lib_nat)
    rw [bw_ballot p n m r hn]
    cases r with
    | zero =>
      have hm : m = n := hn
      rw [hm, bw_zero p n (n + 2) (Nat.lt_succ_of_lt (Nat.lt_succ_self n)),
        ballot_zero n (n + 2) (Nat.lt_succ_of_lt (Nat.lt_succ_self n))]
      show (ballot n n : Int) * powZ p 0 + p * 0 = ((ballot n n : Int) + ((0 : Nat) : Int)) * powZ p 0
      show (ballot n n : Int) * 1 + p * 0 = ((ballot n n : Int) + 0) * 1
      generalize (ballot n n : Int) = A
      lib_int
    | succ s =>
      rw [bw_ballot p n (m + 2) s (by rw [← hn]; lib_nat)]
      show (ballot n m : Int) * (p * powZ p s) + p * ((ballot n (m + 2) : Int) * powZ p s) = _ * (p * powZ p s)
      generalize (ballot n m : Int) = A
      generalize (ballot n (m + 2) : Int) = B
      generalize powZ p s = P
      lib_int

/-- **Moments of a Hecke eigenvalue through Hecke operators** (split p). -/
theorem aZ_moment (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) (n : Nat) :
    powZ (aZ k e p) n = sr (fun m => bw (p : Int) n m * aZ k e (pN p m)) (n + 1) := by
  rw [v_expand (aZ k e p) (p : Int) n]
  exact sr_congr _ _ (fun m => by
    show bw (p : Int) n m * V (aZ k e p) (p : Int) m = _
    rw [aZ_pow k e h1 hp hn hpm hK hP hp1 hpd x y hxy hπ m]) (n + 1)

end LibAVExp

#print axioms LibAVExp.bw_zero
#print axioms LibAVExp.t_V
#print axioms LibAVExp.v_expand
#print axioms LibAVExp.aZ_moment
#print axioms LibAVExp.bw_ballot

/-
  lib/ARamGlobal.lean — T46 shared library (G2625, for agent1 (Ramanujan–Petersson for the CM newforms, every n)):
    mult_dom       F, G multiplicative (Nat-valued), F(1) ≤ G(1), F(p^{k+1}) ≤ G(p^{k+1}) for all primes ⇒ F(n) ≤ G(n) for n > 0
    tau            τ = 1 ⋆ 1 (number of divisors), multiplicative, τ(p^k) = k + 1
    ramF, ramG     F(n) = |aZ(n)|²,  G(n) = |τ(n)|² · n
    ram_pp         every prime p, every k:  |aZ(p^k)|² ≤ (k + 1)² p^k
    ram_all        class number one, every prime split or inert:  |aZ(n)|² ≤ τ(n)² · n   for all n > 0
    ram_all7, ram_all163
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ARamanujan
import lib.AHeckeAll
import lib.ARSPair2

namespace LibARamGlobal
open DetChain LibNewton LibCvAlg LibInt LibAVPoly LibAWeil LibABound LibNormPiA LibARamanujan LibDirConv LibDirConvPow
  LibGcd LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibAMult LibARat LibAEuler
  LibAHeckeRel LibAHeckeTp LibFactorStrict LibARSPair2

def NMult (F : Nat → Nat) : Prop := ∀ a b, 0 < a → 0 < b → Cop a b → F (a * b) = F a * F b

/-- **Multiplicative domination.** -/
theorem mult_dom (F G : Nat → Nat) (hF : NMult F) (hG : NMult G) (h1 : F 1 ≤ G 1)
    (hpp : ∀ p k, LibPrimePow.Prime p → F (p ^ (k + 1)) ≤ G (p ^ (k + 1))) :
    ∀ N n, n ≤ N → 0 < n → F n ≤ G n
  | 0, n, hN, hn => absurd (Nat.lt_of_lt_of_le hn hN) (Nat.lt_irrefl 0)
  | N + 1, n, hN, hn => by
    cases Nat.lt_or_ge n 2 with
    | inl h2 =>
      have h1' : n = 1 := Nat.le_antisymm (Nat.le_of_lt_succ h2) hn
      rw [h1']; exact h1
    | inr h2 =>
      obtain ⟨q, e, m, hq, he, hm, hm0, hlt⟩ := LibMultUnique.split_one h2
      have hc : Cop (q ^ (e + 1)) m := LibPrimePow.cop_pow hq hm (e + 1)
      have hq0 : 0 < q := Nat.lt_trans (Nat.lt_succ_self 0) hq.1
      rw [he, hF _ _ (LibMobiusPow.pw_pos hq0 _) hm0 hc, hG _ _ (LibMobiusPow.pw_pos hq0 _) hm0 hc]
      exact Nat.mul_le_mul (hpp q e hq) (mult_dom F G hF hG h1 hpp N m (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hN)) hm0)

def one1 (_ : Nat) : Int := 1

def tau : Nat → Int := dconv intR one1 one1

theorem one1_mult : Mult intR one1 := fun _ _ _ _ _ => rfl

theorem tau_mult : Mult intR tau := fun a b ha hb hc => dconv_mult intR _ _ one1_mult one1_mult a b ha hb hc

theorem cv_one : ∀ k, cv intR one1 one1 k = ((k + 1 : Nat) : Int)
  | 0 => rfl
  | k + 1 => by
    show 1 * 1 + cv intR (fun i => one1 (i + 1)) one1 k = ((k + 1 + 1 : Nat) : Int)
    rw [cv_ext intR k (fun i => one1 (i + 1)) one1 one1 one1 (fun _ => rfl) (fun _ => rfl), cv_one k]
    show (1 : Int) * 1 + ((k + 1 : Nat) : Int) = ((k + 1 : Nat) : Int) + 1
    generalize ((k + 1 : Nat) : Int) = A; lib_int

theorem tau_pow {p : Nat} (hp : LibPrimePow.Prime p) (k : Nat) : tau (p ^ k) = ((k + 1 : Nat) : Int) := by
  unfold tau; rw [dconv_pow intR hp]; exact cv_one k

def ramF (k e : Nat) (n : Nat) : Nat := (aZ k e n).natAbs * (aZ k e n).natAbs

def ramG (n : Nat) : Nat := (tau n).natAbs * (tau n).natAbs * n

theorem ramF_mult (k e : Nat) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hM : MultStmt k e) :
    NMult (ramF k e) := fun a b ha _ hc => by
  unfold ramF
  rw [aZ_mult k e hK hM a b ha hc, natAbs_mul]
  generalize (aZ k e a).natAbs = A; generalize (aZ k e b).natAbs = B
  lib_nat

theorem ramG_mult : NMult ramG := fun a b ha hb hc => by
  unfold ramG
  rw [tau_mult a b ha hb hc]
  show (tau a * tau b).natAbs * (tau a * tau b).natAbs * (a * b) = _
  rw [natAbs_mul]
  generalize (tau a).natAbs = A; generalize (tau b).natAbs = B
  lib_nat

theorem ramG_pow {p : Nat} (hp : LibPrimePow.Prime p) (k : Nat) : ramG (p ^ k) = (k + 1) * (k + 1) * p ^ k := by
  unfold ramG; rw [tau_pow hp k]; rfl

/-- **Ramanujan at prime powers.** -/
theorem ram_pp (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hE : EulerStmt k e)
    (hDich : Dich ((k + 2 : Nat) : Int)) {p : Nat} (hpP : LibPrimePow.Prime p) (j : Nat) :
    ramF k e (p ^ j) ≤ ramG (p ^ j) := by
  rw [ramG_pow hpP]
  cases LibPrimePow.dvd_dec (e + 1) p (Nat.lt_trans Nat.zero_lt_one h1d) with
  | inl hdp =>
    have hpd : p = e + 1 := by
      cases hpP.2 (e + 1) hdp with
      | inl h => rw [h] at h1d; exact absurd h1d (Nat.lt_irrefl 1)
      | inr h => exact h.symm
    cases j with
    | zero => show ramF k e 1 ≤ _; unfold ramF; rw [aZ_one k e h1d hn]; exact Nat.le_refl 1
    | succ j =>
      have hz : aZ k e (p ^ (j + 1)) = 0 := by
        rw [show p ^ (j + 1) = (e + 1) * p ^ j by rw [hpd]; exact Nat.mul_comm _ _]
        exact td k e (prime_of_table h1d hp) hK _
      unfold ramF; rw [hz]; exact Nat.zero_le _
  | inr hndp =>
    have hpd : p ≠ e + 1 := fun h => hndp ⟨1, by rw [h, Nat.mul_one]⟩
    have hw := weil_all k e h1d hp hn hpm hK hDich p hpP hpd
    obtain ⟨D, hD⟩ := LibHeckeRel.ex_add (Nat.le_of_lt hw)
    have hDi : 4 * (p : Int) - aZ k e p * aZ k e p = (D : Int) := by
      have h2 : ((4 * p : Nat) : Int) = (D : Int) + ((aZ k e p).natAbs * (aZ k e p).natAbs : Nat) := by
        rw [hD]; rfl
      rw [natAbs_mul_self'] at h2
      have h3 : (4 : Int) * (p : Int) = (D : Int) + aZ k e p * aZ k e p := h2
      rw [h3]; generalize aZ k e p * aZ k e p = X; lib_int
    unfold ramF
    have hv : aZ k e (p ^ j) = V (aZ k e p) (p : Int) j := by rw [← pN_pow, aZ_pow_all k e h1d hn hE p hpP hpd j]
    rw [hv]
    exact v_ram (aZ k e p) p D hDi j

/-- **Ramanujan–Petersson for the CM newforms, all n.** -/
theorem ram_all (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hE : EulerStmt k e)
    (hM : MultStmt k e) (hDich : Dich ((k + 2 : Nat) : Int)) :
    ∀ n, 0 < n → (aZ k e n).natAbs * (aZ k e n).natAbs ≤ (tau n).natAbs * (tau n).natAbs * n := fun n hn0 =>
  mult_dom (ramF k e) ramG (ramF_mult k e hK hM) ramG_mult
    (ram_pp k e h1d hp hn hpm hK hE hDich LibMultUnique.prime2 0)
    (fun _ j hpP => ram_pp k e h1d hp hn hpm hK hE hDich hpP (j + 1)) n n (Nat.le_refl n) hn0

open LibNormAll in
theorem ram_all7 : ∀ n, 0 < n → (aZ 0 6 n).natAbs * (aZ 0 6 n).natAbs ≤ (tau n).natAbs * (tau n).natAbs * n :=
  ram_all 0 6 (by decide) (split3 t7).1 (split3 t7).2.1 (split3 t7).2.2 rfl euler7 amult7 dich7

theorem ram_all163 : ∀ n, 0 < n → (aZ 39 162 n).natAbs * (aZ 39 162 n).natAbs ≤ (tau n).natAbs * (tau n).natAbs * n :=
  ram_all 39 162 (by decide) LibNormFactor.p163 LibNormFactor.n163 LibNormFactor.pm163 rfl euler163 amult163
    (dich_Kodd 19 LibRepClassOne.rep163)

end LibARamGlobal

#print axioms LibARamGlobal.mult_dom
#print axioms LibARamGlobal.tau_mult
#print axioms LibARamGlobal.cv_one
#print axioms LibARamGlobal.tau_pow
#print axioms LibARamGlobal.ramF_mult
#print axioms LibARamGlobal.ramG_mult
#print axioms LibARamGlobal.ramG_pow
#print axioms LibARamGlobal.ram_pp
#print axioms LibARamGlobal.ram_all
#print axioms LibARamGlobal.ram_all7
#print axioms LibARamGlobal.ram_all163

#print axioms LibARamGlobal.one1_mult

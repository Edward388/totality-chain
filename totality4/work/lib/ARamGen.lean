/-
  lib/ARamGen.lean — T46 shared library (G2628–G2629, for agent2 (Ramanujan for 11a and other curves) / agent1 (ψ^j)):
    pow_comm'       (p^w)^m = (p^m)^w,  (ab)^w = a^w b^w
    v0_bound        |V_m(0, c)|² ≤ |c|^m
    LocalW          the local alternatives at a prime p in weight w:
                      (good)  a(p^m) = V_m(T, p^w) with T² + D = 4 p^w,
                      (inert) a(p^m) = V_m(0, c) with |c| = p^w,
                      (bad)   |a(p^k)| ≤ 1 for all k
    ram_gen         a multiplicative, a(1) = 1, LocalW at every prime ⇒ |a(n)|² ≤ τ(n)² n^w   (all n > 0)
    ramJ            the Hecke character powers of the class-number-one CM fields:  |aJ_j(n)|² ≤ τ(n)² n^j
    ramJ7, ramJ163
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ARamGlobal
import lib.AJInert
import lib.ASym2L
import lib.ASym3G
import lib.ARSGlobal2

namespace LibARamGen
open DetChain LibNewton LibCvAlg LibInt LibAVPoly LibAWeil LibABound LibNormPiA LibARamanujan LibDirConv LibDirConvPow
  LibGcd LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibAMult LibARat LibAEuler
  LibAHeckeRel LibAHeckeTp LibFactorStrict LibARSPair2 LibARamGlobal LibAHeckeJ LibAJMult2 LibAJInert LibASym2L
  LibHeckeS LibAJRec LibNormSplit LibASym3G

theorem mul_pow' (a b : Nat) : ∀ w, (a * b) ^ w = a ^ w * b ^ w
  | 0 => rfl
  | w + 1 => by
    show (a * b) ^ w * (a * b) = a ^ w * a * (b ^ w * b)
    rw [mul_pow' a b w]; lib_nat

theorem pow_comm' (p w : Nat) : ∀ m, (p ^ w) ^ m = (p ^ m) ^ w
  | 0 => by show 1 = 1 ^ w; exact (Nat.one_pow w).symm
  | m + 1 => by
    show (p ^ w) ^ m * p ^ w = (p ^ m * p) ^ w
    rw [pow_comm' p w m, mul_pow']

theorem one_pow' : ∀ w, (1 : Nat) ^ w = 1
  | 0 => rfl
  | w + 1 => by show 1 ^ w * 1 = 1; rw [one_pow' w]

theorem v0_bound (c : Int) : ∀ m, (V 0 c m).natAbs * (V 0 c m).natAbs ≤ c.natAbs ^ m
  | 0 => Nat.le_refl 1
  | 1 => Nat.zero_le _
  | m + 2 => by
    have h : V 0 c (m + 2) = -c * V 0 c m := by
      show 0 * V 0 c (m + 1) - c * V 0 c m = _; generalize V 0 c (m + 1) = A; generalize V 0 c m = B; lib_int
    rw [h, natAbs_mul, LibNormPiF.natAbs_neg']
    have hb := v0_bound c m
    rw [show c.natAbs * (V 0 c m).natAbs * (c.natAbs * (V 0 c m).natAbs) =
      c.natAbs * c.natAbs * ((V 0 c m).natAbs * (V 0 c m).natAbs) by lib_nat,
      show c.natAbs ^ (m + 2) = c.natAbs * c.natAbs * c.natAbs ^ m by rw [show c.natAbs ^ (m + 2) = c.natAbs ^ m * c.natAbs * c.natAbs from rfl]; lib_nat]
    exact Nat.mul_le_mul_left _ hb

theorem one_le_bound (p k w : Nat) (hp : 0 < p) : 1 ≤ (k + 1) * (k + 1) * (p ^ k) ^ w := by
  have h1 : 1 ≤ (k + 1) * (k + 1) := Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le k)) (Nat.succ_le_succ (Nat.zero_le k))
  have h2 : 1 ≤ (p ^ k) ^ w := LibMobiusPow.pw_pos (LibMobiusPow.pw_pos hp k) w
  have := Nat.mul_le_mul h1 h2
  exact this

def LocalW (a : Nat → Int) (w p : Nat) : Prop :=
  (∃ T : Int, ∃ D : Nat, 4 * ((p ^ w : Nat) : Int) - T * T = (D : Int) ∧ ∀ m, a (p ^ m) = V T ((p ^ w : Nat) : Int) m) ∨
  (∃ c : Int, c.natAbs = p ^ w ∧ ∀ m, a (p ^ m) = V 0 c m) ∨
  (∀ k, (a (p ^ k)).natAbs ≤ 1)

def ramGw (w : Nat) (n : Nat) : Nat := (tau n).natAbs * (tau n).natAbs * n ^ w

theorem ramGw_mult (w : Nat) : NMult (ramGw w) := fun a b ha hb hc => by
  unfold ramGw
  rw [tau_mult a b ha hb hc]
  show (tau a * tau b).natAbs * (tau a * tau b).natAbs * (a * b) ^ w = _
  rw [natAbs_mul, mul_pow']
  generalize (tau a).natAbs = A; generalize (tau b).natAbs = B; generalize a ^ w = X; generalize b ^ w = Y
  lib_nat

theorem local_bound (a : Nat → Int) (w : Nat) {p : Nat} (hpP : LibPrimePow.Prime p) (hL : LocalW a w p) (k : Nat) :
    (a (p ^ k)).natAbs * (a (p ^ k)).natAbs ≤ ramGw w (p ^ k) := by
  have hG : ramGw w (p ^ k) = (k + 1) * (k + 1) * (p ^ k) ^ w := by unfold ramGw; rw [tau_pow hpP k]; rfl
  rw [hG]
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hpP.1
  cases hL with
  | inl hg =>
    obtain ⟨T, D, hD, hv⟩ := hg
    rw [hv k, ← pow_comm']
    exact v_ram T (p ^ w) D hD k
  | inr hr =>
    cases hr with
    | inl hi =>
      obtain ⟨c, hc, hv⟩ := hi
      rw [hv k, ← pow_comm']
      have h1 := v0_bound c k
      rw [hc] at h1
      exact Nat.le_trans h1 (by
        have := Nat.mul_le_mul_right ((p ^ w) ^ k) (Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le k)) (Nat.succ_le_succ (Nat.zero_le k)))
        rw [Nat.one_mul] at this; exact this)
    | inr hb =>
      have h := hb k
      exact Nat.le_trans (Nat.mul_le_mul h h) (one_le_bound p k w hp0)

/-- **Ramanujan bound from local data.** -/
theorem ram_gen (a : Nat → Int) (w : Nat) (ha : Mult intR a) (h1 : a 1 = 1)
    (hL : ∀ p, LibPrimePow.Prime p → LocalW a w p) :
    ∀ n, 0 < n → (a n).natAbs * (a n).natAbs ≤ (tau n).natAbs * (tau n).natAbs * n ^ w := fun n hn0 =>
  mult_dom (fun n => (a n).natAbs * (a n).natAbs) (ramGw w)
    (fun x y hx hy hc => by
      show (a (x * y)).natAbs * (a (x * y)).natAbs = _
      rw [ha x y hx hy hc]
      show (a x * a y).natAbs * (a x * a y).natAbs = (a x).natAbs * (a x).natAbs * ((a y).natAbs * (a y).natAbs)
      rw [natAbs_mul]
      generalize (a x).natAbs = A; generalize (a y).natAbs = B; lib_nat)
    (ramGw_mult w)
    (by show (a 1).natAbs * (a 1).natAbs ≤ ramGw w 1; rw [h1]
        show 1 ≤ (tau 1).natAbs * (tau 1).natAbs * 1 ^ w
        have ht : tau 1 = 1 := by
          have := tau_pow LibMultUnique.prime2 0; exact this
        rw [ht, one_pow']; exact Nat.le_refl 1)
    (fun p k hpP => local_bound a w hpP (hL p hpP) (k + 1)) n n (Nat.le_refl n) hn0

/-- **Local data for the Hecke character powers.** -/
theorem localJ (k e j : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hE : EulerStmt k e)
    (hDich : Dich ((k + 2 : Nat) : Int)) (p : Nat) (hpP : LibPrimePow.Prime p) :
    LocalW (fun n => (aJ k e j n).1) j p := by
  cases LibPrimePow.dvd_dec (e + 1) p (Nat.lt_trans Nat.zero_lt_one h1d) with
  | inl hdp =>
    refine Or.inr (Or.inr (fun t => ?_))
    cases t with
    | zero => show (aJ k e j 1).1.natAbs ≤ 1; rw [aJ_one' k e j h1d hn]; exact Nat.le_refl 1
    | succ t =>
      have hpd : p = e + 1 := by
        cases hpP.2 (e + 1) hdp with
        | inl h => rw [h] at h1d; exact absurd h1d (Nat.lt_irrefl 1)
        | inr h => exact h.symm
      have hdv : IDv ((e + 1 : Nat) : Int) ((p ^ (t + 1) : Nat) : Int) :=
        ⟨((p ^ t : Nat) : Int), by rw [hpd]; show (((e + 1) ^ t * (e + 1) : Nat) : Int) = (((e + 1) * (e + 1) ^ t : Nat) : Int); rw [Nat.mul_comm]⟩
      show (aJ k e j (p ^ (t + 1))).1.natAbs ≤ 1
      rw [aJ_ram k e j (prime_of_table h1d hp) hK _ hdv]; exact Nat.zero_le 1
  | inr hndp =>
    have hpd : p ≠ e + 1 := fun h => hndp ⟨1, by rw [h, Nat.mul_one]⟩
    have hqd : ¬ IDv ((e + 1 : Nat) : Int) (p : Int) := fun h => hndp (idv_natAbs h)
    cases hDich p hpP with
    | inl hs =>
      obtain ⟨π, hπ⟩ := hs
      obtain ⟨π', hπ'N, hπ'n, _⟩ := split_exists e h1d hp hn hpm _ hK hpP.2 hpd π hπ
      obtain ⟨x, y⟩ := π'
      have hb := aJ_bound k e j h1d hp hn hpm hK hpP.2 hpP.1 hpd x y hπ'N hπ'n
      rw [aJ_split k e j h1d hp hn hpm hK hpP.2 hpP.1 hpd x y hπ'N hπ'n] at hb
      obtain ⟨D, hD⟩ := LibHeckeRel.ex_add hb
      refine Or.inl ⟨lucas (2 * x + y) (p : Int) j, D, ?_, fun m => ?_⟩
      · have h2 : ((4 * p ^ j : Nat) : Int) = (D : Int) + (((lucas (2 * x + y) (p : Int) j, (0 : Int)).1.natAbs *
            (lucas (2 * x + y) (p : Int) j, (0 : Int)).1.natAbs : Nat) : Int) := by rw [hD]; rfl
        rw [natAbs_mul_self'] at h2
        have h3 : (4 : Int) * ((p ^ j : Nat) : Int) = (D : Int) + lucas (2 * x + y) (p : Int) j * lucas (2 * x + y) (p : Int) j := h2
        rw [h3]; generalize lucas (2 * x + y) (p : Int) j * lucas (2 * x + y) (p : Int) j = X; lib_int
      · show (aJ k e j (p ^ m)).1 = _
        rw [← pN_pow, aJ_pow k e j h1d hp hn hpm hK hpP.2 hpP.1 hpd x y hπ'N hπ'n m, powI_nat]
    | inr hI =>
      refine Or.inr (Or.inl ⟨-powZ (-(p : Int)) j, ?_, fun m => ?_⟩)
      · rw [LibNormPiF.natAbs_neg', natAbs_powZ, LibNormPiF.natAbs_neg']; rfl
      · show (aJ k e j (p ^ m)).1 = _
        rw [← pN_pow]
        exact aJ_inert_Vj k e j h1d hp hn hpm hK p hpP.1 hI hqd
          (LibARSGlobal2.hneg_of_euler k e h1d hn hE hpP hI hpd) m

/-- **Ramanujan for ψ^j.** -/
theorem ramJ (k e j : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hE : EulerStmt k e)
    (hMJ : MultJStmt k e j) (hDich : Dich ((k + 2 : Nat) : Int)) :
    ∀ n, 0 < n → (aJ k e j n).1.natAbs * (aJ k e j n).1.natAbs ≤ (tau n).natAbs * (tau n).natAbs * n ^ j :=
  ram_gen (fun n => (aJ k e j n).1) j (aJ_mult_int k e j hK hMJ) (by show (aJ k e j 1).1 = 1; rw [aJ_one' k e j h1d hn])
    (localJ k e j h1d hp hn hpm hK hE hDich)

open LibNormAll in
theorem ramJ7 (j : Nat) : ∀ n, 0 < n → (aJ 0 6 j n).1.natAbs * (aJ 0 6 j n).1.natAbs ≤ (tau n).natAbs * (tau n).natAbs * n ^ j :=
  ramJ 0 6 j (by decide) (split3 t7).1 (split3 t7).2.1 (split3 t7).2.2 rfl euler7 (amultJ7 j) dich7

theorem ramJ163 (j : Nat) : ∀ n, 0 < n → (aJ 39 162 j n).1.natAbs * (aJ 39 162 j n).1.natAbs ≤ (tau n).natAbs * (tau n).natAbs * n ^ j :=
  ramJ 39 162 j (by decide) LibNormFactor.p163 LibNormFactor.n163 LibNormFactor.pm163 rfl euler163 (amultJ163 j)
    (dich_Kodd 19 LibRepClassOne.rep163)

end LibARamGen

#print axioms LibARamGen.mul_pow'
#print axioms LibARamGen.pow_comm'
#print axioms LibARamGen.v0_bound
#print axioms LibARamGen.one_le_bound
#print axioms LibARamGen.ramGw_mult
#print axioms LibARamGen.local_bound
#print axioms LibARamGen.ram_gen
#print axioms LibARamGen.localJ
#print axioms LibARamGen.ramJ
#print axioms LibARamGen.ramJ7
#print axioms LibARamGen.ramJ163

#print axioms LibARamGen.one_pow'

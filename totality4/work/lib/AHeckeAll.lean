/-
  lib/AHeckeAll.lean — T46 shared library (G2619–G2620, for agent1 T48/T51 (the full Hecke algebra on the CM newforms)):
    aZ_zero        aZ(0) = 0
    cD             c(n) = n if d ∤ n, 0 if d ∣ n   (the weight-2 factor with the trivial character mod d)
    cD_one, cD_mult   c(1) = 1, c completely multiplicative
    eig_all        every prime q:  T_q aZ = aZ(q) aZ   (q ≠ d from TpStmt, q = d from aZ(d n) = 0)
    hecke_all      0 < m, 0 < n:  aZ(m) aZ(n) = Σ_{e ∣ gcd(m,n)} c(e) aZ((m/e)(n/e))
    hecke_all7, hecke_all163
    fusion_pp      p prime ≠ d:  aZ(p^i) aZ(p^{i+r}) = Σ_{c ≤ r+2i} wt(i,r,c) aZ(p^c)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AHeckeTp
import lib.HeckeRel
import lib.AFusion

namespace LibAHeckeAll
open DetChain LibInt LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARat LibARec
  LibAMult LibAEuler LibAHeckeTp LibMod LibHeckeOp LibNormList LibAVPoly LibAHeckeRel LibAFusion LibASU2Exp

theorem aZ_zero (k e : Nat) : aZ k e 0 = 0 := by
  show (sumL (grid (test k e 0) (ints (2 * 0)) (ints 0))).1 = 0
  show (sumL (collect (test k e 0) 0 [0] ++ [])).1 = 0
  show (sumL (cond (test k e 0 0 0) [((0 : Int), (0 : Int))] [] ++ [])).1 = 0
  cases test k e 0 0 0 <;> rfl

def cD (d : Nat) (n : Nat) : Int := cond (Nat.beq (md d n) 0) 0 (n : Int)

theorem cD_dvd {d n : Nat} (hd : 0 < d) (h : d ∣ n) : cD d n = 0 := by
  unfold cD; rw [md_zero_of_dvd hd h]; rfl

theorem cD_ndvd {d n : Nat} (h : ¬ d ∣ n) : cD d n = (n : Int) := by
  unfold cD
  cases hb : Nat.beq (md d n) 0 with
  | true => exact absurd (dvd_of_md_zero (Nat.eq_of_beq_eq_true hb)) h
  | false => rfl

theorem cD_one {d : Nat} (hd : 1 < d) : cD d 1 = 1 :=
  cD_ndvd (fun h => by rw [dvd_one' h] at hd; exact Nat.lt_irrefl 1 hd)

theorem cD_mult {d : Nat} (hP : ∀ x, x ∣ d → x = 1 ∨ x = d) (hd : 1 < d) (x y : Nat) :
    cD d (x * y) = cD d x * cD d y := by
  have hd0 : 0 < d := Nat.lt_trans Nat.zero_lt_one hd
  cases LibPrimePow.dvd_dec d x hd0 with
  | inl hx =>
    rw [cD_dvd hd0 (LibAMult.dvd_trans' hx ⟨y, rfl⟩), cD_dvd hd0 hx]
    generalize cD d y = Y; lib_int
  | inr hx =>
    cases LibPrimePow.dvd_dec d y hd0 with
    | inl hy =>
      rw [cD_dvd hd0 (LibAMult.dvd_trans' hy ⟨x, Nat.mul_comm _ _⟩), cD_dvd hd0 hy]
      generalize cD d x = X; lib_int
    | inr hy =>
      rw [cD_ndvd (euclid_nat hP hx hy), cD_ndvd hx, cD_ndvd hy]; rfl

/-- **Every T_q is diagonal on the CM form.** -/
theorem eig_all (k e : Nat) (h1d : 1 < e + 1) (hD : ∀ x, x ∣ e + 1 → x = 1 ∨ x = e + 1)
    (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hT : TpStmt k e)
    (q : Nat) (hq : LibPrimePow.Prime q) (n : Nat) :
    hk intR q (cD (e + 1) q) (aZ k e) n = aZ k e q * aZ k e n := by
  have hq0 : 0 < q := Nat.lt_trans Nat.zero_lt_one hq.1
  cases LibPrimePow.dvd_dec (e + 1) q (Nat.lt_trans Nat.zero_lt_one h1d) with
  | inl hdq =>
    -- q = d
    have hqd : q = e + 1 := by
      cases hq.2 (e + 1) hdq with
      | inl h => rw [h] at h1d; exact absurd h1d (Nat.lt_irrefl 1)
      | inr h => exact h.symm
    rw [cD_dvd (Nat.lt_trans Nat.zero_lt_one h1d) hdq]
    have hz : aZ k e q = 0 := by
      have := td k e hD hK 1; rw [Nat.mul_one] at this; rw [hqd]; exact this
    have hz2 : aZ k e (q * n) = 0 := by rw [hqd]; exact td k e hD hK n
    unfold hk
    rw [hz, hz2]
    cases Nat.beq (md q n) 0 <;> (show (0 : Int) + _ = 0 * aZ k e n; first | (show (0 : Int) + 0 * aZ k e (dv q n) = 0 * aZ k e n) | (show (0 : Int) + 0 = 0 * aZ k e n)) <;>
      (generalize aZ k e n = A; first | (generalize aZ k e (dv q n) = B; lib_int) | lib_int)
  | inr hndq =>
    have hqd : q ≠ e + 1 := fun h => hndq ⟨1, by rw [h, Nat.mul_one]⟩
    rw [cD_ndvd hndq]
    cases LibPrimePow.dvd_dec q n hq0 with
    | inl hqn =>
      obtain ⟨u, hu⟩ := hqn
      rw [hu, hk_mul intR hq0]
      show aZ k e (q * (q * u)) + (q : Int) * aZ k e u = aZ k e q * aZ k e (q * u)
      cases u with
      | zero =>
        rw [Nat.mul_zero, Nat.mul_zero, aZ_zero]; lib_int
      | succ u =>
        rw [(hT q (u + 1) hq hqd (Nat.zero_lt_succ u)).1]
        generalize aZ k e (q * (u + 1)) = A; generalize aZ k e (u + 1) = B; generalize aZ k e q = T; lib_int
    | inr hqn =>
      have hmd : md q n ≠ 0 := fun h => hqn (dvd_of_md_zero h)
      obtain ⟨r, hr⟩ : ∃ r, md q n = r + 1 := by
        cases hm : md q n with
        | zero => exact absurd hm hmd
        | succ r => exact ⟨r, rfl⟩
      rw [hk_nd intR hr]
      cases n with
      | zero => exact absurd ⟨0, rfl⟩ hqn
      | succ n =>
        rw [(hT q (n + 1) hq hqd (Nat.zero_lt_succ n)).2 hqn]
        show aZ k e q * aZ k e (n + 1) + 0 = _
        generalize aZ k e q * aZ k e (n + 1) = A; lib_int

/-- **The full Hecke relation for the CM newforms.** -/
theorem hecke_all (k e : Nat) (h1d : 1 < e + 1) (hD : ∀ x, x ∣ e + 1 → x = 1 ∨ x = e + 1) (hn : negT (e + 1) = true)
    (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hT : TpStmt k e) {m n : Nat} (hm : 0 < m) (hn0 : 0 < n) :
    aZ k e m * aZ k e n =
      LibSum.sum (LibSum.toSemi intR) (fun d => cD (e + 1) d * aZ k e (LibDivSum.cof m d * LibDivSum.cof n d)) (LibDivs.divs (LibFastGcd.fgcd m n)) :=
  LibHeckeRel.hecke_rel intR (cD (e + 1)) (aZ k e) (fun q hq n => eig_all k e h1d hD hK hT q hq n) (aZ_one k e h1d hn)
    (cD_one h1d) (cD_mult hD h1d) hm hn0

open LibNormAll in
theorem hecke_all7 {m n : Nat} (hm : 0 < m) (hn0 : 0 < n) :
    aZ 0 6 m * aZ 0 6 n =
      LibSum.sum (LibSum.toSemi intR) (fun d => cD 7 d * aZ 0 6 (LibDivSum.cof m d * LibDivSum.cof n d)) (LibDivs.divs (LibFastGcd.fgcd m n)) :=
  hecke_all 0 6 (by decide) (prime_of_table (by decide) (split3 t7).1) (split3 t7).2.1 rfl tp7 hm hn0

theorem hecke_all163 {m n : Nat} (hm : 0 < m) (hn0 : 0 < n) :
    aZ 39 162 m * aZ 39 162 n =
      LibSum.sum (LibSum.toSemi intR) (fun d => cD 163 d * aZ 39 162 (LibDivSum.cof m d * LibDivSum.cof n d)) (LibDivs.divs (LibFastGcd.fgcd m n)) :=
  hecke_all 39 162 (by decide) (prime_of_table (by decide) LibNormFactor.p163) LibNormFactor.n163 rfl tp163 hm hn0

/-- **Hecke fusion at one prime.** -/
theorem fusion_pp (k e : Nat) (h1d : 1 < e + 1) (hn : negT (e + 1) = true) (hE : EulerStmt k e)
    (p : Nat) (hq : LibPrimePow.Prime p) (hpd : p ≠ e + 1) (i r : Nat) :
    aZ k e (pN p i) * aZ k e (pN p (i + r)) = sr (fun c => wt (p : Int) i r c * aZ k e (pN p c)) (r + 2 * i + 1) := by
  rw [aZ_pow_all k e h1d hn hE p hq hpd i, aZ_pow_all k e h1d hn hE p hq hpd (i + r), v_fusion]
  exact sr_congr _ _ (fun c => by rw [aZ_pow_all k e h1d hn hE p hq hpd c]) _

end LibAHeckeAll

#print axioms LibAHeckeAll.aZ_zero
#print axioms LibAHeckeAll.cD_dvd
#print axioms LibAHeckeAll.cD_ndvd
#print axioms LibAHeckeAll.cD_one
#print axioms LibAHeckeAll.cD_mult
#print axioms LibAHeckeAll.eig_all
#print axioms LibAHeckeAll.hecke_all
#print axioms LibAHeckeAll.hecke_all7
#print axioms LibAHeckeAll.hecke_all163
#print axioms LibAHeckeAll.fusion_pp

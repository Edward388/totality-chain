/-
  lib/AEuler.lean — T46 shared library (G2487–G2488, for agent1 T48 (the Euler product of the CM newforms)):
    aZ_two_neg     2 inert, 2 not a square mod d (decided: sqB) ⇒ aZ(4) = −2
    aZ_rec_two     2 inert ⇒ aZ(2^{m+2}) = aZ(2) aZ(2^{m+1}) − 2 aZ(2^m)
    EulerStmt      for every prime p ≠ d and every m:  aZ(p^{m+2}) = aZ(p) aZ(p^{m+1}) − p aZ(p^m)
    euler_of       the statement from the tables, Dich, and the decided case p = 2
    euler7 … euler163   the six instances
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AQSign
import lib.NrmDec
import lib.NormAll

namespace LibAEuler
open LibInt LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARat
  LibInertA LibFactorStrict LibFactorO LibHeckeS LibALocal LibAQSign LibNrmDec LibNormSplit LibARec

theorem not_idv_two (e : Nat) (h2 : 2 < e + 1) : ¬ IDv ((e + 1 : Nat) : Int) ((2 : Nat) : Int) := fun h =>
  not_dvd_small (by decide) h2 (idv_natAbs h)

/-- **aZ(4) = −2 when 2 is inert and not a square mod d.** -/
theorem aZ_two_neg (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (h2 : 2 < e + 1) (hns : sqB e 2 = false)
    (hI : Inert ((k + 2 : Nat) : Int) 2) : aZ k e (2 * 2) = -((2 : Nat) : Int) := by
  obtain ⟨s, hs, hN, ha⟩ := a_inert_sq k e h1d hp hn hpm 2 (by decide) hI (not_idv_two e h2)
  show (aS k e _).1 = _
  rw [ha]
  cases hs with
  | inr e2 => rw [e2]; rfl
  | inl e1 =>
    exfalso
    rw [e1] at hN
    have hr : rho ((k + 2 : Nat) : Int) (((2 : Nat) : Int), 0) = ((2 : Nat) : Int) + ((e + 1 : Nat) : Int) * 0 := by
      show ((2 : Nat) : Int) + 2 * ((k + 2 : Nat) : Int) * 0 = _
      generalize ((k + 2 : Nat) : Int) = K'
      generalize ((e + 1 : Nat) : Int) = D
      lib_int
    have hc := sqB_complete e _ 2 (Nat.le_of_lt_succ h2) 0 hr hN.2
    rw [hns] at hc; exact Bool.noConfusion hc

theorem aZ_rec_two (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    (h2 : 2 < e + 1) (hns : sqB e 2 = false) (hI : Inert ((k + 2 : Nat) : Int) 2) (m : Nat) :
    aZ k e (pN 2 (m + 2)) = aZ k e 2 * aZ k e (pN 2 (m + 1)) - ((2 : Nat) : Int) * aZ k e (pN 2 m) := by
  rw [aZ_qrec k e h1d hp hn hpm hK 2 (by decide) hI (not_idv_two e h2) m, aZ_two_neg k e h1d hp hn hpm h2 hns hI,
    aZ_inert k e 2 (by decide) hI]
  generalize aZ k e (pN 2 (m + 1)) = A
  generalize aZ k e (pN 2 m) = B
  generalize ((2 : Nat) : Int) = Q
  lib_int

def EulerStmt (k e : Nat) : Prop :=
  ∀ p m, LibPrimePow.Prime p → p ≠ e + 1 →
    aZ k e (pN p (m + 2)) = aZ k e p * aZ k e (pN p (m + 1)) - (p : Int) * aZ k e (pN p m)

/-- **The Euler recursion at every prime p ≠ d.** -/
theorem euler_of (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    (hDich : Dich ((k + 2 : Nat) : Int)) (h2 : 2 < e + 1)
    (htwo : Inert ((k + 2 : Nat) : Int) 2 → sqB e 2 = false) : EulerStmt k e := fun p m hq hpd => by
  cases hDich p hq with
  | inl hs =>
    obtain ⟨π, hπ⟩ := hs
    obtain ⟨π', hπ'N, hπ'n, _⟩ := split_exists e h1d hp hn hpm _ hK hq.2 hpd π hπ
    obtain ⟨x, y⟩ := π'
    exact aZ_rec k e h1d hp hn hpm hK hq.2 hq.1 hpd x y hπ'N hπ'n m
  | inr hI =>
    cases LibQRNegD.even_or_odd p with
    | inl hev =>
      obtain ⟨b, hb⟩ := hev
      -- p even and prime ⇒ p = 2
      have hp2 : p = 2 := by
        cases hq.2 2 ⟨b, by rw [hb]; lib_nat⟩ with
        | inl e1 => exact absurd e1 (by decide)
        | inr e2 => exact e2.symm
      subst hp2
      exact aZ_rec_two k e h1d hp hn hpm hK h2 (htwo hI) hI m
    | inr hod =>
      obtain ⟨b, hb⟩ := hod
      cases b with
      | zero => subst hb; exact absurd hq.1 (Nat.lt_irrefl 1)
      | succ c =>
        have hb' : p = c + 1 + (c + 1) + 1 := hb
        subst hb'
        exact aZ_rec_inert k e c h1d hp hn hpm hK hq hpd hI m

/-- d = 7: 2 is not inert (N(0, 1) = 2). -/
theorem two_not_inert7 : ¬ Inert ((0 + 2 : Nat) : Int) 2 := fun hI => by
  have h := (hI 0 1 ⟨1, by show N 2 0 1 = 2 * 1; unfold N; lib_int⟩).2
  exact not_dvd_small (Nat.succ_pos 0) (by decide) (idv_natAbs h)

open LibNormAll in
theorem euler7 : EulerStmt 0 6 :=
  euler_of 0 6 (by decide) (split3 t7).1 (split3 t7).2.1 (split3 t7).2.2 rfl dich7 (by decide)
    (fun h => absurd h two_not_inert7)
open LibNormAll in
theorem euler11 : EulerStmt 1 10 :=
  euler_of 1 10 (by decide) (split3 t11).1 (split3 t11).2.1 (split3 t11).2.2 rfl (dich_Kodd 0 LibRepClassOne.rep11)
    (by decide) (fun _ => by decide)
open LibNormAll in
theorem euler19 : EulerStmt 3 18 :=
  euler_of 3 18 (by decide) (split3 t19).1 (split3 t19).2.1 (split3 t19).2.2 rfl (dich_Kodd 1 LibRepClassOne.rep19)
    (by decide) (fun _ => by decide)
open LibNormAll in
theorem euler43 : EulerStmt 9 42 :=
  euler_of 9 42 (by decide) (split3 t43).1 (split3 t43).2.1 (split3 t43).2.2 rfl (dich_Kodd 4 LibRepClassOne.rep43)
    (by decide) (fun _ => by decide)
open LibNormAll in
theorem euler67 : EulerStmt 15 66 :=
  euler_of 15 66 (by decide) (split3 t67).1 (split3 t67).2.1 (split3 t67).2.2 rfl (dich_Kodd 7 LibRepClassOne.rep67)
    (by decide) (fun _ => by decide)
theorem euler163 : EulerStmt 39 162 :=
  euler_of 39 162 (by decide) LibNormFactor.p163 LibNormFactor.n163 LibNormFactor.pm163 rfl
    (dich_Kodd 19 LibRepClassOne.rep163) (by decide) (fun _ => by decide)

end LibAEuler

#print axioms LibAEuler.aZ_two_neg
#print axioms LibAEuler.aZ_rec_two
#print axioms LibAEuler.euler_of
#print axioms LibAEuler.euler7
#print axioms LibAEuler.euler11
#print axioms LibAEuler.euler19
#print axioms LibAEuler.euler43
#print axioms LibAEuler.euler67
#print axioms LibAEuler.euler163

#print axioms LibAEuler.not_idv_two
#print axioms LibAEuler.two_not_inert7

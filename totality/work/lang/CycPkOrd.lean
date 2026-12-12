/-
  lang/CycPkOrd — ζ = y has exact order p^(k+1) in ℤ[y]/(Φ_(p^(k+1))) (P1j tool J5a).
  If ζ^m = 1 with 1 ≤ m < p^(k+1), the least such exponent d + 1 divides p^(k+1) (Order.ord_dvd) and is a proper divisor,
  so d + 1 | p^k (PrimePowerOne.proper_div) and ζ^N = 1, N = p^k. Then 0 = Φ(ζ) = Σ_(i<p) (ζ^N)^i = p, impossible
  (constants c ≠ 0 are nonzero, NFCl.cst_ne).
    mgsN, degS, p_ne, hN1    the class map on geometric sums; deg Φ ≥ 1; p ≠ 0; ζ^N ≠ 1
    ho                       ζ^m ≠ 1 for 1 ≤ m < p^(k+1)
  Lean 4 core plus lang/CycPkFrob, lang/CycAll, lang/Order, lang/PrimePowerOne; proofs by hand, no axioms.
-/
import lang.CycPkFrob
import lang.CycAll
import lang.Order
import lang.PrimePowerOne

namespace CycPkOrd

open NumField ZPDeg ZPRing PDiv CycAut FTAChain

theorem mgsN (j k : Nat) (x : T) : ∀ n, NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) (gs polyR x n) = gs (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) x) n
  | 0 => rfl
  | n + 1 => by
    show NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) (polyR.add (gs polyR x n) (Frobenius.pw polyR x n))
      = ((NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k))).add (gs (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) x) n) (Frobenius.pw (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) x) n)
    rw [NFCl.madd, mgsN j k x n, NFCl.mpw]

theorem degS (j k : Nat) : Exists fun n : Nat => degZ (CycPkFrob.F j k) = n + 1 :=
  match Nat.le.dest (Nat.mul_le_mul (CycPk.hN j k) (Nat.succ_le_succ (Nat.zero_le j)) : 1 * 1 ≤ ((j + 1 + 1) ^ k) * (j + 1)) with
  | ⟨n, hn⟩ => ⟨n, (CycPk.phiPk_deg j k).trans (hn.symm.trans (by lib_nat))⟩

theorem p_ne (j k : Nat) : NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) (cst (Int.ofNat (j + 1 + 1))) ≠ ((NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k))).zero :=
  match degS j k with
  | ⟨n, hn⟩ => NFCl.cst_ne (CycPkFrob.F j k) (CycPkFrob.hmF j k) n hn _ (fun e => Nat.noConfusion (Int.ofNat.inj e))

/-- **ζ^N ≠ 1**. -/
theorem hN1 (j k : Nat) : Frobenius.pw (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) Y) ((j + 1 + 1) ^ k) ≠ ((NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k))).one := fun h => p_ne j k (
  calc NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) (cst (Int.ofNat (j + 1 + 1))) = NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) (gs polyR polyR.one (j + 1 + 1)) := by rw [CycAll.gs_one]
    _ = gs (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) ((NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k))).one (j + 1 + 1) := mgsN j k polyR.one (j + 1 + 1)
    _ = gs (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (Frobenius.pw (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) Y) ((j + 1 + 1) ^ k)) (j + 1 + 1) := by rw [h]
    _ = NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) (gs polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1)) := by rw [mgsN, NFCl.mpw]
    _ = ((NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k))).zero := CycPkFrob.clPhi j k)

/-- **ζ^m ≠ 1 for 1 ≤ m < p^(k+1)**. -/
theorem ho (j k : Nat) (hp : PrimeN (j + 1 + 1)) : ∀ m, 1 ≤ m → m < ((j + 1 + 1) ^ k) * (j + 1 + 1) → Frobenius.pw (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) Y) m ≠ ((NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k))).one
  | 0, h1, _, _ => absurd h1 (Nat.not_succ_le_zero 0)
  | m + 1, _, h2, hm => by
    letI : DecidableEq (NFCl.E (CycPkFrob.F j k) (CycPkFrob.hmF j k)) := NFQuot.decEqQ (CycPkFrob.F j k) (CycPkFrob.hmF j k)
    obtain ⟨d, hd, hmin⟩ := Order.ord_exists (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) Y) m hm
    have hle : d + 1 ≤ m + 1 := match Nat.lt_or_ge (m + 1) (d + 1) with
      | Or.inl hlt => absurd hm (hmin (m + 1) (Nat.zero_lt_succ m) hlt)
      | Or.inr hge => hge
    have hlt : d + 1 < ((j + 1 + 1) ^ k) * (j + 1 + 1) := Nat.lt_of_le_of_lt hle h2
    obtain ⟨c, hc⟩ := Order.ord_dvd (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) Y) d hd hmin (((j + 1 + 1) ^ k) * (j + 1 + 1)) (CycPkFrob.hw j k)
    match c, hc with
    | 0, hc =>
      have e : ((j + 1 + 1) ^ k) * (j + 1 + 1) = 0 := hc.trans (Nat.zero_mul _)
      rw [e] at hlt
      exact absurd hlt (Nat.not_lt_zero _)
    | 1, hc =>
      have e : ((j + 1 + 1) ^ k) * (j + 1 + 1) = d + 1 := hc.trans (Nat.one_mul _)
      rw [e] at hlt
      exact absurd hlt (Nat.lt_irrefl _)
    | c' + 2, hc =>
      have hpr := SplitI.hpr_of _ hp
      have hpd : (d + 1) * (c' + 1 + 1) = (j + 1 + 1) ^ (k + 1) := (nmul_comm _ _).trans hc.symm
      obtain ⟨c2, hc2⟩ := PrimePowerOne.proper_div j k (d + 1) c' hpr hpd
      apply hN1 j k
      calc Frobenius.pw (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) Y) ((j + 1 + 1) ^ k) = Frobenius.pw (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) Y) ((d + 1) * c2) := by
            rw [hc2, nmul_comm c2 (d + 1)]
        _ = Frobenius.pw (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (Frobenius.pw (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) Y) (d + 1)) c2 := (CycRoots.pw_pw _ _ _ _).symm
        _ = Frobenius.pw (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) ((NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k))).one c2 := by rw [hd]
        _ = ((NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k))).one := CycRoots.pw_one _ _

end CycPkOrd

#print axioms CycPkOrd.mgsN
#print axioms CycPkOrd.degS
#print axioms CycPkOrd.p_ne
#print axioms CycPkOrd.hN1
#print axioms CycPkOrd.ho

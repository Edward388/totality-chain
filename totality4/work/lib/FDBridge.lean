/-
  lib/FDBridge.lean — T46 shared library (G1609, G1613): finite-field data (LibKumTower.FFData, e.g. Kummer/Artin–Schreier
  tower fields) satisfy the hypotheses of LibFFSum / LibFFPoly / LibBetaFF, with |U| = n + 1.

    els_len        |els| = n + 2
    fer_n          x ≠ 0 ⇒ x^(n+1) = 1
    char_q         q·1 = 0  (q = n + 2 = p^e, e ≥ 1)
    powsum_FD      Σ_x x^e = 0 for e ≠ n + 1, e < 2(n + 1)
    coeff_top_FD   Σ_x f(x) = −[x^(q−1)] f   (|f| = q)
    beta_FD        Σ_x x^a (1 − x)^b = −(−1)^(n+1−a) C(b, n + 1 − a)    (1 ≤ a ≤ n + 1 ≤ a + b < 2(n + 1))
    jacobi_FD      n + 1 = 2h ⇒ Σ_x (x(1 − x))^h = −(−1)^h
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASStep
import lib.BetaFF
import lib.KumTowerList

namespace LibFDBridge
open DetChain LibRing LibSum LibSemi LibKumUnits LibKumTower LibKumTowerList

variable {R : Type} (F : FFData R) (n : Nat) (hn : usz F = n + 1)

include hn in
theorem els_len : F.els.length = n + 2 := by
  rw [← len_units F]; show usz F + 1 = n + 2; rw [hn]

include hn in
theorem fer_n (x : R) (hx : x ≠ F.K.zero) : pw F.K x (n + 1) = F.K.one := by
  letI : DecidableEq R := F.dec
  rw [← hn]; exact F.fer x (mem_erase F.dec F.K.zero hx (F.comp x))

include hn in
theorem char_q : castN F.K (n + 2) = F.K.zero := by
  have hQ : n + 2 = (F.p1 + 1) ^ F.e := by rw [← F.hQ]; show n + 2 = usz F + 1; rw [hn]
  cases he : F.e with
  | zero =>
    rw [he] at hQ
    exact absurd (show n + 2 = 1 from hQ) (fun h => Nat.noConfusion (Nat.succ.inj h))
  | succ e =>
    rw [hQ, he]
    exact LibFrob.castN_dvd_zero F.K F.p1 F.hch ⟨(F.p1 + 1) ^ e, by show (F.p1 + 1) ^ e * (F.p1 + 1) = _; exact Nat.mul_comm _ _⟩

include hn in
theorem powsum_FD (e : Nat) (hne : e ≠ n + 1) (hlt : e < 2 * (n + 1)) :
    sum (toSemi F.K) (fun x => pw F.K x e) F.els = F.K.zero := by
  letI : DecidableEq R := F.dec
  exact LibBetaFF.powsum_ne F.K F.nozd F.one_ne F.els F.dist F.comp n (els_len F n hn) (fer_n F n hn) (char_q F n hn) e hne hlt

include hn in
theorem coeff_top_FD (f : List R) (hf : f.length = n + 2) :
    sum (toSemi F.K) (fun x => LibPoly.ev F.K f x) F.els = F.K.neg (LibFFPoly.coeff F.K f (n + 1)) := by
  letI : DecidableEq R := F.dec
  exact LibFFPoly.coeff_top F.K F.nozd F.one_ne F.els F.dist F.comp n (els_len F n hn) (fer_n F n hn) (char_q F n hn) f hf

include hn in
theorem beta_FD (a b : Nat) (ha1 : 1 ≤ a) (ha : a ≤ n + 1) (hab : n + 1 ≤ a + b) (hab2 : a + b < 2 * (n + 1)) :
    sum (toSemi F.K) (fun x => F.K.mul (pw F.K x a) (pw F.K (sub F.K F.K.one x) b)) F.els
      = F.K.neg (F.K.mul (pw F.K (F.K.neg F.K.one) (n + 1 - a)) (castN F.K (LibBinom.C b (n + 1 - a)))) := by
  letI : DecidableEq R := F.dec
  exact LibBetaFF.beta_ff F.K F.nozd F.one_ne F.els F.dist F.comp n (els_len F n hn) (fer_n F n hn) (char_q F n hn) a b ha1 ha hab hab2

include hn in
theorem jacobi_FD (h : Nat) (hh : n + 1 = 2 * h) :
    sum (toSemi F.K) (fun x => pw F.K (F.K.mul x (sub F.K F.K.one x)) h) F.els = F.K.neg (pw F.K (F.K.neg F.K.one) h) := by
  letI : DecidableEq R := F.dec
  exact LibBetaFF.jacobi_ff F.K F.nozd F.one_ne F.els F.dist F.comp n (els_len F n hn) (fer_n F n hn) (char_q F n hn) h hh

end LibFDBridge

#print axioms LibFDBridge.char_q
#print axioms LibFDBridge.powsum_FD
#print axioms LibFDBridge.coeff_top_FD
#print axioms LibFDBridge.beta_FD
#print axioms LibFDBridge.jacobi_FD

#print axioms LibFDBridge.els_len
#print axioms LibFDBridge.fer_n

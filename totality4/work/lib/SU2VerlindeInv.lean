/-
  lib/SU2VerlindeInv.lean — T46 shared library: Verlinde inversion for SU(2) at a root of unity. The S-matrix rows
  s_c(j) = (q^j)^(c+1) − (q'^j)^(c+1) (lib/SU2SMatrix, q q' = 1) recover the coefficient of chi_c from character
  values at the points t_j = q^j + q'^j.
    s0_chi        s_0(j) chi_a(t_j) = s_a(j)
    inv_diag      Σ_(j<N) s_c(j) s_0(j) chi_c(t_j) = −2N            (domain, q^N = 1, q^(2c+2) ≠ 1)
    inv_up        Σ_(j<N) s_(a+r+1)(j) s_0(j) chi_a(t_j) = 0
    inv_down      Σ_(j<N) s_c(j) s_0(j) chi_(c+r+1)(t_j) = 0
    fus_point     chi_1 chi_(a+1) = chi_(a+2) + chi_a  (d = 1)
    fus_split     Σ s_c s_0 chi_1 chi_(a+1) = Σ s_c s_0 chi_(a+2) + Σ s_c s_0 chi_a
    verlinde_1    Σ_(j<N) s_(a+2)(j) s_0(j) chi_1(t_j) chi_(a+1)(t_j) = −2N   (N_(1,a+1)^(a+2) = 1 read off by the S-matrix)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2SMatrix

namespace LibSU2VerlindeInv
open DetChain LibRing LibCharOrth LibSU2SMatrix

variable {R : Type} (K : CRing R)

/-- the point t_j = q^j + q'^j. -/
def tp (q q' : R) (j : Nat) : R := K.add (pw K q j) (pw K q' j)

def ch (q q' : R) (a j : Nat) : R := LibSU2Char.chi K (tp K q q' j) K.one a

/-- **s_0(j) chi_a(t_j) = s_a(j).** -/
theorem s0_chi (q q' : R) (hq : K.mul q q' = K.one) (a j : Nat) :
    K.mul (sv K q q' 0 j) (ch K q q' a j) = sv K q q' a j := by
  rw [sv_weyl K q q' hq a j]
  show K.mul (K.add (K.mul K.one (pw K q j)) (K.neg (K.mul K.one (pw K q' j)))) (ch K q q' a j)
    = K.mul (K.add (pw K q j) (K.neg (pw K q' j))) (ch K q q' a j)
  generalize pw K q j = x; generalize pw K q' j = y; generalize ch K q q' a j = c; lib_ring

theorem congr_sa (q q' : R) (hq : K.mul q q' = K.one) (c a N : Nat) :
    sS K (fun j => K.mul (sv K q q' c j) (K.mul (sv K q q' 0 j) (ch K q q' a j))) N
      = sS K (fun j => K.mul (sv K q q' c j) (sv K q q' a j)) N :=
  sS_congr K _ _ (fun j => by rw [s0_chi K q q' hq a j]) N

/-- **Diagonal: Σ_(j<N) s_c s_0 chi_c(t_j) = −2N.** -/
theorem inv_diag (hK : NoZD K) (q q' : R) (hq : K.mul q q' = K.one) (N : Nat) (hN : pw K q N = K.one)
    (c : Nat) (h2 : pw K q (2 * c + 0 + 2) ≠ K.one) :
    sS K (fun j => K.mul (sv K q q' c j) (K.mul (sv K q q' 0 j) (ch K q q' c j))) N = K.neg (K.add (castN K N) (castN K N)) := by
  rw [congr_sa K q q' hq]; exact s_diag K hK q q' hq N hN c h2

/-- **Above the diagonal: Σ_(j<N) s_(a+r+1) s_0 chi_a(t_j) = 0.** -/
theorem inv_up (hK : NoZD K) (q q' : R) (hq : K.mul q q' = K.one) (N : Nat) (hN : pw K q N = K.one)
    (a r : Nat) (h1 : pw K q (r + 1) ≠ K.one) (h2 : pw K q (2 * a + (r + 1) + 2) ≠ K.one) :
    sS K (fun j => K.mul (sv K q q' (a + (r + 1)) j) (K.mul (sv K q q' 0 j) (ch K q q' a j))) N = K.zero := by
  rw [congr_sa K q q' hq]; exact s_orth K hK q q' hq N hN a r h1 h2

/-- **Below the diagonal: Σ_(j<N) s_c s_0 chi_(c+r+1)(t_j) = 0.** -/
theorem inv_down (hK : NoZD K) (q q' : R) (hq : K.mul q q' = K.one) (N : Nat) (hN : pw K q N = K.one)
    (c r : Nat) (h1 : pw K q (r + 1) ≠ K.one) (h2 : pw K q (2 * c + (r + 1) + 2) ≠ K.one) :
    sS K (fun j => K.mul (sv K q q' c j) (K.mul (sv K q q' 0 j) (ch K q q' (c + (r + 1)) j))) N = K.zero := by
  rw [congr_sa K q q' hq,
    sS_congr K _ (fun j => K.mul (sv K q q' (c + (r + 1)) j) (sv K q q' c j))
      (fun j => by generalize sv K q q' c j = u; generalize sv K q q' (c + (r + 1)) j = v; lib_ring) N]
  exact s_orth K hK q q' hq N hN c r h1 h2

/-- **chi_1 chi_(a+1) = chi_(a+2) + chi_a (d = 1).** -/
theorem fus_point (t : R) (a : Nat) :
    K.mul (LibSU2Char.chi K t K.one 1) (LibSU2Char.chi K t K.one (a + 1))
      = K.add (LibSU2Char.chi K t K.one (a + 2)) (LibSU2Char.chi K t K.one a) := by
  have c := (LibSU2Char.cg_char K t K.one 1).1 a
  rw [show 1 + a = a + 1 by lib_nat] at c
  rw [c]
  show K.add (K.mul K.one (LibSU2Char.chi K t K.one a)) (LibSU2Char.chi K t K.one (a + 1 + 1)) = _
  generalize LibSU2Char.chi K t K.one a = x; generalize LibSU2Char.chi K t K.one (a + 1 + 1) = y; lib_ring

/-- **Linearity: the S-transform of chi_1 chi_(a+1) splits.** -/
theorem fus_split (q q' : R) (c a N : Nat) :
    sS K (fun j => K.mul (sv K q q' c j) (K.mul (sv K q q' 0 j) (K.mul (ch K q q' 1 j) (ch K q q' (a + 1) j)))) N
      = K.add (sS K (fun j => K.mul (sv K q q' c j) (K.mul (sv K q q' 0 j) (ch K q q' (a + 2) j))) N)
          (sS K (fun j => K.mul (sv K q q' c j) (K.mul (sv K q q' 0 j) (ch K q q' a j))) N) := by
  rw [← sS_add]
  apply sS_congr
  intro j
  show K.mul _ (K.mul _ (K.mul (LibSU2Char.chi K (tp K q q' j) K.one 1) (LibSU2Char.chi K (tp K q q' j) K.one (a + 1)))) = _
  rw [fus_point]
  show _ = K.add (K.mul (sv K q q' c j) (K.mul (sv K q q' 0 j) (LibSU2Char.chi K (tp K q q' j) K.one (a + 2))))
    (K.mul (sv K q q' c j) (K.mul (sv K q q' 0 j) (LibSU2Char.chi K (tp K q q' j) K.one a)))
  generalize sv K q q' c j = u; generalize sv K q q' 0 j = v
  generalize LibSU2Char.chi K (tp K q q' j) K.one (a + 2) = x; generalize LibSU2Char.chi K (tp K q q' j) K.one a = y; lib_ring

/-- **Verlinde read-off: Σ_(j<N) s_(a+2) s_0 chi_1 chi_(a+1)(t_j) = −2N, i.e. N_(1,a+1)^(a+2) = 1.** -/
theorem verlinde_1 (hK : NoZD K) (q q' : R) (hq : K.mul q q' = K.one) (N : Nat) (hN : pw K q N = K.one)
    (a : Nat) (hd : pw K q (2 * (a + 2) + 0 + 2) ≠ K.one) (h1 : pw K q (1 + 1) ≠ K.one) (h2 : pw K q (2 * a + (1 + 1) + 2) ≠ K.one) :
    sS K (fun j => K.mul (sv K q q' (a + 2) j) (K.mul (sv K q q' 0 j) (K.mul (ch K q q' 1 j) (ch K q q' (a + 1) j)))) N
      = K.neg (K.add (castN K N) (castN K N)) := by
  rw [fus_split, inv_diag K hK q q' hq N hN (a + 2) hd]
  rw [show a + 2 = a + (1 + 1) from rfl, inv_up K hK q q' hq N hN a 1 h1 h2]
  generalize castN K N = n; lib_ring

end LibSU2VerlindeInv

#print axioms LibSU2VerlindeInv.s0_chi
#print axioms LibSU2VerlindeInv.inv_diag
#print axioms LibSU2VerlindeInv.inv_up
#print axioms LibSU2VerlindeInv.inv_down
#print axioms LibSU2VerlindeInv.fus_point
#print axioms LibSU2VerlindeInv.fus_split
#print axioms LibSU2VerlindeInv.verlinde_1

#print axioms LibSU2VerlindeInv.congr_sa

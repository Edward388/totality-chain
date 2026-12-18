/-
  lib/ChiRamanujan.lean — T46 shared library: the Ramanujan-type bound for SU(2)/GL2 characters without square roots.
  With p_k the Adams sums (lib/ChiStepJ.pa) and disc = t^2 − 4d (lib/ChiPell.disc):
    pa_cassini    p_(k+1)^2 − p_k p_(k+2) = −(t^2 − 4d) d^k
    pa_dbl2, pa_dbl    p_(2k) = p_k^2 − 2 d^k,  p_(2k+1) = p_k p_(k+1) − t d^k
    chi_sq_step   chi_(n+1)^2 = d chi_n^2 + chi_(2n+2)
    even_bnd      t^2 ≤ 4d, 0 ≤ d  ⇒  |chi_(2m)| ≤ (2m + 1) d^m
    ram_sq        t^2 ≤ 4d, 0 ≤ d  ⇒  chi_n^2 ≤ (n + 1)^2 d^n    (|a(p^n)| ≤ (n+1) p^(n w/2) in squared form)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ChiPell

namespace LibChiRamanujan
open DetChain YMChain LibORingBnd LibORingGeo LibRing LibChiStepJ LibChiPell

section
variable {R : Type} (K : DetChain.CRing R)

/-- **Cassini for Adams sums.** -/
theorem pa_cassini (t d : R) : ∀ k, K.add (K.mul (pa K t d (k + 1)) (pa K t d (k + 1))) (K.neg (K.mul (pa K t d k) (pa K t d (k + 2))))
    = K.neg (K.mul (disc K t d) (LibRing.pw K d k))
  | 0 => by
    rw [pa_two]
    show K.add (K.mul t t) (K.neg (K.mul (K.add K.one K.one) (K.add (K.mul t t) (K.neg (K.add d d))))) = K.neg (K.mul (disc K t d) K.one)
    unfold disc; lib_ring
  | k + 1 => by
    have ih := pa_cassini t d k
    show K.add (K.mul (pa K t d (k + 2)) (pa K t d (k + 2))) (K.neg (K.mul (pa K t d (k + 1)) (pa K t d (k + 1 + 2))))
      = K.neg (K.mul (disc K t d) (K.mul (LibRing.pw K d k) d))
    rw [pa_rec K t d (k + 1)]
    have e : K.mul (disc K t d) (K.mul (LibRing.pw K d k) d) = K.mul (K.mul (disc K t d) (LibRing.pw K d k)) d := by lib_ring
    rw [e, ← show K.neg (K.neg (K.mul (disc K t d) (LibRing.pw K d k))) = K.mul (disc K t d) (LibRing.pw K d k) from by lib_ring, ← ih]
    show K.add (K.mul (pa K t d (k + 2)) (pa K t d (k + 2)))
      (K.neg (K.mul (pa K t d (k + 1)) (K.add (K.mul t (pa K t d (k + 2))) (K.neg (K.mul d (pa K t d (k + 1))))))) = _
    rw [pa_rec K t d k]
    generalize pa K t d (k + 1) = a; generalize pa K t d k = b
    lib_ring

theorem pa_dbl2 (t d : R) : ∀ k, And
    (pa K t d (2 * k) = K.add (K.mul (pa K t d k) (pa K t d k)) (K.neg (K.add (LibRing.pw K d k) (LibRing.pw K d k))))
    (pa K t d (2 * k + 1) = K.add (K.mul (pa K t d k) (pa K t d (k + 1))) (K.neg (K.mul t (LibRing.pw K d k))))
  | 0 => ⟨by show K.add K.one K.one = K.add (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.neg (K.add K.one K.one)); lib_ring,
          by show t = K.add (K.mul (K.add K.one K.one) t) (K.neg (K.mul t K.one)); lib_ring⟩
  | k + 1 => by
    have ih := pa_dbl2 t d k
    have hc := pa_cassini K t d k
    have hev : pa K t d (2 * (k + 1)) = K.add (K.mul (pa K t d (k + 1)) (pa K t d (k + 1))) (K.neg (K.add (LibRing.pw K d (k + 1)) (LibRing.pw K d (k + 1)))) := by
      show pa K t d (2 * k + 2) = _
      rw [pa_rec, ih.2, ih.1]
      show _ = K.add (K.mul (pa K t d (k + 1)) (pa K t d (k + 1))) (K.neg (K.add (K.mul (LibRing.pw K d k) d) (K.mul (LibRing.pw K d k) d)))
      have hp : K.mul (pa K t d (k + 1)) (pa K t d (k + 1))
          = K.add (K.mul (pa K t d k) (pa K t d (k + 2))) (K.neg (K.mul (disc K t d) (LibRing.pw K d k))) := by
        rw [← hc]; lib_ring
      rw [hp, pa_rec K t d k]; unfold disc
      generalize pa K t d (k + 1) = a; generalize pa K t d k = b; generalize LibRing.pw K d k = D
      lib_ring
    refine ⟨hev, ?_⟩
    show pa K t d (2 * k + 2 + 1) = _
    rw [show 2 * k + 2 + 1 = (2 * k + 1) + 2 from rfl, pa_rec, show 2 * k + 1 + 1 = 2 * (k + 1) from rfl, hev, ih.2, pa_rec K t d k]
    show _ = K.add (K.mul (pa K t d (k + 1)) (K.add (K.mul t (pa K t d (k + 1))) (K.neg (K.mul d (pa K t d k)))))
      (K.neg (K.mul t (K.mul (LibRing.pw K d k) d)))
    show K.add (K.mul t (K.add (K.mul (pa K t d (k + 1)) (pa K t d (k + 1))) (K.neg (K.add (K.mul (LibRing.pw K d k) d) (K.mul (LibRing.pw K d k) d)))))
      (K.neg (K.mul d (K.add (K.mul (pa K t d k) (pa K t d (k + 1))) (K.neg (K.mul t (LibRing.pw K d k)))))) = _
    generalize pa K t d (k + 1) = a; generalize pa K t d k = b; generalize LibRing.pw K d k = D
    lib_ring

/-- **p_(2k) = p_k^2 − 2 d^k.** -/
theorem pa_dbl (t d : R) (k : Nat) :
    pa K t d (2 * k) = K.add (K.mul (pa K t d k) (pa K t d k)) (K.neg (K.add (LibRing.pw K d k) (LibRing.pw K d k))) :=
  (pa_dbl2 K t d k).1

/-- **chi_(n+1)^2 = d chi_n^2 + chi_(2n+2).** -/
theorem chi_sq_step (t d : R) (n : Nat) :
    K.mul (LibSU2Char.chi K t d (n + 1)) (LibSU2Char.chi K t d (n + 1))
      = K.add (K.mul d (K.mul (LibSU2Char.chi K t d n) (LibSU2Char.chi K t d n))) (LibSU2Char.chi K t d (2 * n + 2)) := by
  have h1 := (LibSU2Char.cg_char K t d n).2 0
  have h0 := (LibSU2Char.cg_char K t d n).1 0
  show K.mul (LibSU2Char.chi K t d (n + 1)) (LibSU2Char.chi K t d (n + 1 + 0)) = _
  rw [h1]
  show K.add (K.mul d (LibSU2Char.cgS K t d n 0)) (LibSU2Char.chi K t d (0 + (n + 1) + (n + 1))) = _
  rw [← h0, show 0 + (n + 1) + (n + 1) = 2 * n + 2 by lib_nat]
  rfl
end

section
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem pa_even_bnd (t d : R) (h : O.le (K.mul t t) (K.add (K.add d d) (K.add d d))) (k : Nat) :
    Bnd K O (K.add (LibRing.pw K d (k + 1)) (LibRing.pw K d (k + 1))) (pa K t d (2 * (k + 1))) := by
  rw [pa_dbl]
  have hu := pell_le K O t d h k
  have hs := sq_nn K O (pa K t d (k + 1))
  constructor
  · have := O.add_le_add _ _ _ _ hs (O.le_refl (K.neg (K.add (LibRing.pw K d (k + 1)) (LibRing.pw K d (k + 1)))))
    exact le_congr K O (by lib_ring) rfl this
  · have := O.add_le_add _ _ _ _ hu (O.le_refl (K.neg (K.add (LibRing.pw K d (k + 1)) (LibRing.pw K d (k + 1)))))
    exact le_congr K O rfl (by lib_ring) this

/-- **|chi_(2m)| ≤ (2m + 1) d^m.** -/
theorem even_bnd (t d : R) (h : O.le (K.mul t t) (K.add (K.add d d) (K.add d d))) (hd : O.le K.zero d)
    (h01 : O.le K.zero K.one) : ∀ m, Bnd K O (K.mul (castN K (2 * m + 1)) (LibRing.pw K d m)) (LibSU2Char.chi K t d (2 * m))
  | 0 => by
    have e : K.mul (castN K (2 * 0 + 1)) (LibRing.pw K d 0) = K.one := by
      show K.mul (K.add K.one K.zero) K.one = K.one; lib_ring
    rw [e]; exact LibORingBnd2.bnd_one K O h01
  | m + 1 => by
    have ih := even_bnd t d h hd h01 m
    have hp := pa_even_bnd K O t d h m
    have hc : LibSU2Char.chi K t d (2 * (m + 1)) = K.add (pa K t d (2 * m + 2)) (K.mul d (LibSU2Char.chi K t d (2 * m))) := by
      rw [pa_chi]; show LibSU2Char.chi K t d (2 * m + 2) = _; lib_ring
    rw [hc]
    have hs := bnd_add K O hp (bnd_scale K O hd ih)
    have e : K.add (K.add (LibRing.pw K d (m + 1)) (LibRing.pw K d (m + 1))) (K.mul d (K.mul (castN K (2 * m + 1)) (LibRing.pw K d m)))
        = K.mul (castN K (2 * (m + 1) + 1)) (LibRing.pw K d (m + 1)) := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by lib_nat, LibORingShift.castN_add' K (2 * m + 1) 2]
      show _ = K.mul (K.add (castN K (2 * m + 1)) (K.add K.one (K.add K.one K.zero))) (K.mul (LibRing.pw K d m) d)
      show K.add (K.add (K.mul (LibRing.pw K d m) d) (K.mul (LibRing.pw K d m) d)) _ = _
      lib_ring
    rw [e] at hs; exact hs

/-- **Ramanujan-type bound, squared form: chi_n^2 ≤ (n + 1)^2 d^n.** -/
theorem ram_sq (t d : R) (h : O.le (K.mul t t) (K.add (K.add d d) (K.add d d))) (hd : O.le K.zero d)
    (h01 : O.le K.zero K.one) : ∀ n,
    O.le (K.mul (LibSU2Char.chi K t d n) (LibSU2Char.chi K t d n)) (K.mul (K.mul (castN K (n + 1)) (castN K (n + 1))) (LibRing.pw K d n))
  | 0 => by
    have e1 : K.mul (LibSU2Char.chi K t d 0) (LibSU2Char.chi K t d 0) = K.one := by show K.mul K.one K.one = K.one; lib_ring
    have e2 : K.mul (K.mul (castN K (0 + 1)) (castN K (0 + 1))) (LibRing.pw K d 0) = K.one := by
      show K.mul (K.mul (K.add K.one K.zero) (K.add K.one K.zero)) K.one = K.one; lib_ring
    rw [e1, e2]; exact O.le_refl _
  | n + 1 => by
    have ih := ram_sq t d h hd h01 n
    rw [chi_sq_step]
    have u1 := O.mul_le_mul_right _ _ _ ih hd
    have u2 := (even_bnd K O t d h hd h01 (n + 1)).2
    have u := O.add_le_add _ _ _ _ u1 u2
    refine le_congr K O (by show _ = K.add (K.mul d _) (LibSU2Char.chi K t d (2 * (n + 1))); lib_ring) ?_ u
    rw [show 2 * (n + 1) + 1 = (n + 1) + (n + 1) + 1 by lib_nat]
    show K.add (K.mul (K.mul (K.mul (castN K (n + 1)) (castN K (n + 1))) (LibRing.pw K d n)) d)
        (K.mul (K.add K.one (castN K ((n + 1) + (n + 1)))) (K.mul (LibRing.pw K d n) d))
      = K.mul (K.mul (K.add K.one (castN K (n + 1))) (K.add K.one (castN K (n + 1)))) (K.mul (LibRing.pw K d n) d)
    rw [LibORingShift.castN_add' K (n + 1) (n + 1)]
    lib_ring
end

end LibChiRamanujan

#print axioms LibChiRamanujan.pa_cassini
#print axioms LibChiRamanujan.pa_dbl2
#print axioms LibChiRamanujan.pa_dbl
#print axioms LibChiRamanujan.chi_sq_step
#print axioms LibChiRamanujan.pa_even_bnd
#print axioms LibChiRamanujan.even_bnd
#print axioms LibChiRamanujan.ram_sq

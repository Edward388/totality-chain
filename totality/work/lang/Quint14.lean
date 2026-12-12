/-
  lang/Quint14 — T49, cycle 762 (ℓ = 5 symbol project, step 14): **the case q ≡ 4 (mod 5) in symbol form**, over any commutative ring
  K receiving 𝔽_q (ring map ι) and containing a root u of Φ₅ (e.g. 𝔽_(q²), where the primes of ℤ[ζ₅] above q have residue field):
    map5, map5_mul, map5_pow     ι extended coordinatewise is a ring map T[ζ₅] → K[ζ₅]
    iota_castN, iota_castZ       ι ∘ castZ_T = castZ_K, so map5 ∘ ph5_T = ph5_K
    quint_sym_inert              q = 5m + 4:  ev_u ι ψ(q) = (J(u)² J(u²))^(m+1) · (J(u) J(u⁴))^m     in K
  (from Quint12.quint_J_inert, p = J conj(J), Quint13: ev_u ∘ σ₂ = ev_(u²), ev_u ∘ conj = ev_(u⁴)).
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.Quint13

namespace Quint14

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius
open LibRing (castZ castN)

section Gen
variable {R K' : Type} (T : CRing R) (K : CRing K') (ι : R → K')

def map5 (x : R × R × R × R) : K' × K' × K' × K' := (ι x.1, ι x.2.1, ι x.2.2.1, ι x.2.2.2)

theorem map5_mul (hadd : ∀ a b, ι (T.add a b) = K.add (ι a) (ι b)) (hmul : ∀ a b, ι (T.mul a b) = K.mul (ι a) (ι b)) (hneg : ∀ a, ι (T.neg a) = K.neg (ι a)) (_hone : ι T.one = K.one) (_hzero : ι T.zero = K.zero) : ∀ x y : R × R × R × R, map5 ι ((Cyclo5.cyc5 T).mul x y) = (Cyclo5.cyc5 K).mul (map5 ι x) (map5 ι y)
  | (a0, a1, a2, a3), (b0, b1, b2, b3) => by
    apply Prod.ext
    · show ι (T.add (T.add (T.mul a0 b0) (T.neg (T.add (T.add (T.mul a1 b3) (T.mul a2 b2)) (T.mul a3 b1)))) (T.add (T.mul a2 b3) (T.mul a3 b2))) = (K.add (K.add (K.mul (ι a0) (ι b0)) (K.neg (K.add (K.add (K.mul (ι a1) (ι b3)) (K.mul (ι a2) (ι b2))) (K.mul (ι a3) (ι b1))))) (K.add (K.mul (ι a2) (ι b3)) (K.mul (ι a3) (ι b2))))
      repeat (first | rw [hadd] | rw [hneg] | rw [hmul])
    apply Prod.ext
    · show ι (T.add (T.add (T.add (T.mul a0 b1) (T.mul a1 b0)) (T.neg (T.add (T.add (T.mul a1 b3) (T.mul a2 b2)) (T.mul a3 b1)))) (T.mul a3 b3)) = (K.add (K.add (K.add (K.mul (ι a0) (ι b1)) (K.mul (ι a1) (ι b0))) (K.neg (K.add (K.add (K.mul (ι a1) (ι b3)) (K.mul (ι a2) (ι b2))) (K.mul (ι a3) (ι b1))))) (K.mul (ι a3) (ι b3)))
      repeat (first | rw [hadd] | rw [hneg] | rw [hmul])
    apply Prod.ext
    · show ι (T.add (T.add (T.add (T.mul a0 b2) (T.mul a1 b1)) (T.mul a2 b0)) (T.neg (T.add (T.add (T.mul a1 b3) (T.mul a2 b2)) (T.mul a3 b1)))) = (K.add (K.add (K.add (K.mul (ι a0) (ι b2)) (K.mul (ι a1) (ι b1))) (K.mul (ι a2) (ι b0))) (K.neg (K.add (K.add (K.mul (ι a1) (ι b3)) (K.mul (ι a2) (ι b2))) (K.mul (ι a3) (ι b1)))))
      repeat (first | rw [hadd] | rw [hneg] | rw [hmul])
    · show ι (T.add (T.add (T.add (T.add (T.mul a0 b3) (T.mul a1 b2)) (T.mul a2 b1)) (T.mul a3 b0)) (T.neg (T.add (T.add (T.mul a1 b3) (T.mul a2 b2)) (T.mul a3 b1)))) = (K.add (K.add (K.add (K.add (K.mul (ι a0) (ι b3)) (K.mul (ι a1) (ι b2))) (K.mul (ι a2) (ι b1))) (K.mul (ι a3) (ι b0))) (K.neg (K.add (K.add (K.mul (ι a1) (ι b3)) (K.mul (ι a2) (ι b2))) (K.mul (ι a3) (ι b1)))))
      repeat (first | rw [hadd] | rw [hneg] | rw [hmul])

theorem map5_one (_hadd : ∀ a b, ι (T.add a b) = K.add (ι a) (ι b)) (_hmul : ∀ a b, ι (T.mul a b) = K.mul (ι a) (ι b)) (_hneg : ∀ a, ι (T.neg a) = K.neg (ι a)) (hone : ι T.one = K.one) (hzero : ι T.zero = K.zero) : map5 ι (Cyclo5.cyc5 T).one = (Cyclo5.cyc5 K).one := by
  show (ι T.one, ι T.zero, ι T.zero, ι T.zero) = (K.one, K.zero, K.zero, K.zero)
  rw [hone, hzero]

theorem map5_pow (hadd : ∀ a b, ι (T.add a b) = K.add (ι a) (ι b)) (hmul : ∀ a b, ι (T.mul a b) = K.mul (ι a) (ι b)) (hneg : ∀ a, ι (T.neg a) = K.neg (ι a)) (hone : ι T.one = K.one) (hzero : ι T.zero = K.zero) (x : R × R × R × R) : ∀ k, map5 ι (pw (Cyclo5.cyc5 T) x k) = pw (Cyclo5.cyc5 K) (map5 ι x) k
  | 0 => map5_one T K ι hadd hmul hneg hone hzero
  | k + 1 => by
    show map5 ι ((Cyclo5.cyc5 T).mul (pw (Cyclo5.cyc5 T) x k) x) = (Cyclo5.cyc5 K).mul (pw (Cyclo5.cyc5 K) (map5 ι x) k) (map5 ι x)
    rw [map5_mul T K ι hadd hmul hneg hone hzero, map5_pow hadd hmul hneg hone hzero x k]

theorem iota_castN (hadd : ∀ a b, ι (T.add a b) = K.add (ι a) (ι b)) (hmul : ∀ a b, ι (T.mul a b) = K.mul (ι a) (ι b)) (hneg : ∀ a, ι (T.neg a) = K.neg (ι a)) (hone : ι T.one = K.one) (hzero : ι T.zero = K.zero) : ∀ k, ι (castN T k) = castN K k
  | 0 => hzero
  | k + 1 => by
    show ι (T.add T.one (castN T k)) = K.add K.one (castN K k)
    rw [hadd, hone, iota_castN hadd hmul hneg hone hzero k]

theorem iota_castZ (hadd : ∀ a b, ι (T.add a b) = K.add (ι a) (ι b)) (hmul : ∀ a b, ι (T.mul a b) = K.mul (ι a) (ι b)) (hneg : ∀ a, ι (T.neg a) = K.neg (ι a)) (hone : ι T.one = K.one) (hzero : ι T.zero = K.zero) : ∀ z : Int, ι (castZ T z) = castZ K z
  | .ofNat k => iota_castN T K ι hadd hmul hneg hone hzero k
  | .negSucc k => by
    show ι (T.neg (castN T (k + 1))) = K.neg (castN K (k + 1))
    rw [hneg, iota_castN T K ι hadd hmul hneg hone hzero]

theorem map5_ph5 (hadd : ∀ a b, ι (T.add a b) = K.add (ι a) (ι b)) (hmul : ∀ a b, ι (T.mul a b) = K.mul (ι a) (ι b)) (hneg : ∀ a, ι (T.neg a) = K.neg (ι a)) (hone : ι T.one = K.one) (hzero : ι T.zero = K.zero) (z : Int × Int × Int × Int) : map5 ι (Quint6.ph5 T z) = Quint6.ph5 K z := by
  show (ι (castZ T z.1), ι (castZ T z.2.1), ι (castZ T z.2.2.1), ι (castZ T z.2.2.2)) = (castZ K z.1, castZ K z.2.1, castZ K z.2.2.1, castZ K z.2.2.2)
  rw [iota_castZ T K ι hadd hmul hneg hone hzero, iota_castZ T K ι hadd hmul hneg hone hzero, iota_castZ T K ι hadd hmul hneg hone hzero, iota_castZ T K ι hadd hmul hneg hone hzero]
end Gen

variable (n m : Nat)

/-- **q ≡ 4 (mod 5) in symbol form**: ev_u ι ψ(q) = (J(u)² J(u²))^(m+1) (J(u) J(u⁴))^m in any K ⊇ 𝔽_q with Φ₅(u) = 0. -/
theorem quint_sym_inert (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) (hq : ∀ d, Dv d (5 * m + 2 + 1 + 1) → d = 1 ∨ d = 5 * m + 2 + 1 + 1) (hQ : (nsm (ring (2 * (5 * n + 4) + 1 + 1)) (5 * m + 2 + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).one) ≠ (ring (2 * (5 * n + 4) + 1 + 1)).zero)
    {K' : Type} (K : CRing K') (ι : Zp (5 * m + 2 + 1) → K') (hadd : ∀ a b, ι ((ring (5 * m + 2 + 1)).add a b) = K.add (ι a) (ι b)) (hmul : ∀ a b, ι ((ring (5 * m + 2 + 1)).mul a b) = K.mul (ι a) (ι b)) (hneg : ∀ a, ι ((ring (5 * m + 2 + 1)).neg a) = K.neg (ι a)) (hone : ι (ring (5 * m + 2 + 1)).one = K.one) (hzero : ι (ring (5 * m + 2 + 1)).zero = K.zero) (u : K') (hu : (K.add (K.add (K.add (K.add K.one u) (K.mul u u)) (K.mul (K.mul u u) u)) (K.mul (K.mul (K.mul u u) u) u)) = K.zero) :
    Quint13.ev K u (map5 ι (Quint6.psi n (ring (5 * m + 2 + 1)) w (nsm (ring (2 * (5 * n + 4) + 1 + 1)) (5 * m + 2 + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).one)))
      = K.mul (pw K (K.mul (K.mul (Quint13.ev K u (Quint6.ph5 K (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w)))) (Quint13.ev K u (Quint6.ph5 K (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w))))) (Quint13.ev K (K.mul u u) (Quint6.ph5 K (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w))))) (m + 1)) (pw K (K.mul (Quint13.ev K u (Quint6.ph5 K (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w)))) (Quint13.ev K (K.mul (K.mul (K.mul u u) u) u) (Quint6.ph5 K (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w))))) m) := by
  have h := Quint12.quint_J_inert n m hpr w hw1 hw5 hq hQ
  rw [Quint13.Pp_eq n hpr w hw1 hw5 (ring (5 * m + 2 + 1))] at h
  rw [h, map5_mul (ring (5 * m + 2 + 1)) K ι hadd hmul hneg hone hzero, map5_pow (ring (5 * m + 2 + 1)) K ι hadd hmul hneg hone hzero, map5_pow (ring (5 * m + 2 + 1)) K ι hadd hmul hneg hone hzero, map5_ph5 (ring (5 * m + 2 + 1)) K ι hadd hmul hneg hone hzero, map5_ph5 (ring (5 * m + 2 + 1)) K ι hadd hmul hneg hone hzero,
    Quint13.ev_mul K u hu, Quint13.ev_pow K u hu, Quint13.ev_pow K u hu]
  repeat rw [Quint13.evph_mul K u hu]
  rw [Quint13.ev_sig2 K u hu, Quint13.ev_conj K u hu]

end Quint14

#print axioms Quint14.map5_mul
#print axioms Quint14.map5_one
#print axioms Quint14.map5_pow
#print axioms Quint14.iota_castN
#print axioms Quint14.iota_castZ
#print axioms Quint14.map5_ph5
#print axioms Quint14.quint_sym_inert

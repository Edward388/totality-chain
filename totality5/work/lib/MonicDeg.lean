/-
  lib/MonicDeg.lean — T46 shared library: a degree bound through a monic factor (any commutative ring).
  If f is monic of degree m' + 1 and every coefficient of f · W from index m' + 1 + t on vanishes, then every
  coefficient of W from index t on vanishes (downward induction from the length of W, using lib/CfMul.cf_mulP).
    top_coeff        cf (f W) (m' + 1 + c) = W_c + Σ_(i ≤ m') f_i W_(c + m' + 1 − i)   (f of length m' + 2)
    monic_deg        the bound
    monic_zero       f W = 0 in all coefficients ⇒ W = 0 in all coefficients
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CfMul
import lib.ResTop

namespace LibMonicDeg
open DetChain LibRing LibSum LibSemi LibPoly LibSylvRes LibCfMul LibResTop

variable {R : Type} (K : CRing R)

theorem top_coeff (m' : Nat) (f W : List R) (hf : f.length = m' + 2) (hm : cf K f (m' + 1) = K.one) (c : Nat) :
    cf K (mulP K f W) (m' + 1 + c)
      = K.add (cf K W c) (sum (toSemi K) (fun i => K.mul (cf K f i) (cf K W (m' + 1 + c - i))) (rng (m' + 1))) := by
  rw [cf_mulP, show m' + 1 + c + 1 = (m' + 1) + (1 + c) by lib_nat, sum_rng_add, sum_rng_add (toSemi K) _ 1 c, LibBinom.sum_rng_one]
  have hz : sum (toSemi K) (fun j => K.mul (cf K f (m' + 1 + (1 + j))) (cf K W (m' + 1 + c - (m' + 1 + (1 + j))))) (rng c) = K.zero :=
    LibResMulB.sum_none K _ c (fun j _ => by
      rw [cf_ge K f _ (by
        rw [hf]
        exact Nat.le_trans (Nat.le_of_eq (show m' + 2 = m' + 1 + (1 + 0) by lib_nat))
          (Nat.add_le_add_left (Nat.add_le_add_left (Nat.zero_le j) 1) (m' + 1)))]
      lib_ring)
  rw [hz, show m' + 1 + 0 = m' + 1 from rfl, hm, show m' + 1 + c - (m' + 1) = c from add_sub_left' (m' + 1) c]
  show K.add _ (K.add (K.mul K.one (cf K W c)) K.zero) = _
  lib_ring

theorem monic_aux (m' t : Nat) (f W : List R) (hf : f.length = m' + 2) (hm : cf K f (m' + 1) = K.one)
    (h : ∀ c, m' + 1 + t ≤ c → cf K (mulP K f W) c = K.zero) :
    ∀ d c, t ≤ c → W.length ≤ c + d → cf K W c = K.zero
  | 0, c, _, hl => cf_ge K W c hl
  | d + 1, c, hc, hl => by
    have e := top_coeff K m' f W hf hm c
    rw [h (m' + 1 + c) (Nat.add_le_add_left hc _)] at e
    have hs : sum (toSemi K) (fun i => K.mul (cf K f i) (cf K W (m' + 1 + c - i))) (rng (m' + 1)) = K.zero :=
      LibResMulB.sum_none K _ (m' + 1) (fun i hi => by
        obtain ⟨u, hu⟩ := Nat.le.dest hi
        have hidx : m' + 1 + c - i = c + 1 + u := by
          rw [show m' + 1 + c = i + (c + 1 + u) by rw [← hu]; lib_nat]; exact add_sub_left' i _
        rw [hidx, monic_aux m' t f W hf hm h d (c + 1 + u)
          (Nat.le_trans hc (Nat.le_trans (Nat.le_succ c) (Nat.le_add_right _ u)))
          (Nat.le_trans hl (Nat.le_trans (Nat.le_of_eq (show c + (d + 1) = c + 1 + d by lib_nat))
            (Nat.add_le_add_right (Nat.le_add_right (c + 1) u) d)))]
        lib_ring)
    rw [hs] at e
    calc cf K W c = K.add (cf K W c) K.zero := by lib_ring
      _ = K.zero := e.symm

/-- **f monic of degree m' + 1, (f W)_c = 0 for c ≥ m' + 1 + t ⇒ W_c = 0 for c ≥ t.** -/
theorem monic_deg (m' t : Nat) (f W : List R) (hf : f.length = m' + 2) (hm : cf K f (m' + 1) = K.one)
    (h : ∀ c, m' + 1 + t ≤ c → cf K (mulP K f W) c = K.zero) : ∀ c, t ≤ c → cf K W c = K.zero :=
  fun c hc => monic_aux K m' t f W hf hm h W.length c hc (Nat.le_add_left _ _)

/-- **f monic, f W = 0 ⇒ W = 0** (coefficientwise). -/
theorem monic_zero (m' : Nat) (f W : List R) (hf : f.length = m' + 2) (hm : cf K f (m' + 1) = K.one)
    (h : ∀ c, cf K (mulP K f W) c = K.zero) : ∀ c, cf K W c = K.zero :=
  fun c => monic_deg K m' 0 f W hf hm (fun c' _ => h c') c (Nat.zero_le c)

end LibMonicDeg

#print axioms LibMonicDeg.top_coeff
#print axioms LibMonicDeg.monic_aux
#print axioms LibMonicDeg.monic_deg
#print axioms LibMonicDeg.monic_zero

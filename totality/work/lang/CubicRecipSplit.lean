/-
  lang/CubicRecipSplit — G2 (T43): cubic reciprocity at a split prime q ≡ 1 (mod 3).

  p = 6n + 7, χ, J as in CubicRecip; q = 3(m + 1) + 1 prime, q ≠ p. In 𝔽_q[ω][C_p] (ω^q = ω now):
    g^q = Σ χ(a) ζ^{qa} = χ̄(q) g                                  (Frobenius, reindex a ↦ qa, χ(q⁻¹) = χ̄(q))
    g^q = (g³)^{m+1} g = (JX)^{m+1} g = J^{m+1} p^m X g = J^{m+1} p^{m+1} g     (X g = p g since N g = 0)
  and the ζ¹ coefficient of g is 1:
      cubic_recip_split    χ̄_p(q) = (J p)^{(q−1)/3}  in 𝔽_q[ω]
  With CubicRecip (q ≡ 2 mod 3) this gives the cubic residue character of every rational prime q ≠ 3, p modulo the primary prime J
  through J mod q: cubic reciprocity between J and every rational prime.
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.CubicRecip

namespace CubicRecipSplit

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius CubicChar JacobiSum JacobiNorm GroupRing GroupRingFrob CubicRecip
open LibRing (castZ castN)

variable (n m : Nat)

def mp' (u : V (Int × Int) ((6 * n + 5 + 1) + 1)) : V (Zp (3 * m + 2 + 1) × Zp (3 * m + 2 + 1)) ((6 * n + 5 + 1) + 1) := tb (6 * n + 5 + 1) (fun a => ph (ring (3 * m + 2 + 1)) (gt (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) u a))

theorem mp_mul' (u v : V (Int × Int) ((6 * n + 5 + 1) + 1)) : gmul (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1) (mp' n m u) (mp' n m v) = mp' n m (gmul (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) u v) :=
  ext (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1) _ _ (fun c => by
    unfold mp'
    rw [gt_tb, gt_mul, gt_mul, ph_sum]
    exact sumK_ext (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) _ _ (fun a => by rw [gt_tb, gt_tb, ph_mul]) _)

theorem mp_mono' (s : Int × Int) (a : Zp (6 * n + 5 + 1)) : mp' n m (mono (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) a s) = mono (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1) a (ph (ring (3 * m + 2 + 1)) s) :=
  ext (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1) _ _ (fun c => by unfold mp'; rw [gt_tb, gt_mono, gt_mono, ph_mul, ph_delta])

theorem charq' : nsm (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (3 * m + 2 + 1 + 1) (Cyclo3.cyc3 (ring (3 * m + 2 + 1))).one = (Cyclo3.cyc3 (ring (3 * m + 2 + 1))).zero := by
  have h := char_p (3 * m + 2 + 1)
  have hn : ∀ j, nsm (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) j (Cyclo3.cyc3 (ring (3 * m + 2 + 1))).one = (nsm (ring (3 * m + 2 + 1)) j (ring (3 * m + 2 + 1)).one, nsm (ring (3 * m + 2 + 1)) j (ring (3 * m + 2 + 1)).zero) := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => show (Cyclo3.cyc3 (ring (3 * m + 2 + 1))).add (nsm (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) j (Cyclo3.cyc3 (ring (3 * m + 2 + 1))).one) (Cyclo3.cyc3 (ring (3 * m + 2 + 1))).one = _; rw [ih]; rfl
  rw [hn, h]
  apply Prod.ext
  · rfl
  · show nsm (ring (3 * m + 2 + 1)) (3 * m + 2 + 1 + 1) (ring (3 * m + 2 + 1)).zero = (ring (3 * m + 2 + 1)).zero
    rw [nsm_eq_mul, mul_zero]

theorem coefK' (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (Q : Zp (6 * n + 5 + 1)) (hQ : Q ≠ (ring (6 * n + 5 + 1)).zero) (s : Zp (6 * n + 5 + 1) → Zp (3 * m + 2 + 1) × Zp (3 * m + 2 + 1)) (c : Zp (6 * n + 5 + 1)) :
    sumK (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (fun a => (Cyclo3.cyc3 (ring (3 * m + 2 + 1))).mul (s a) (delta (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) c ((ring (6 * n + 5 + 1)).mul Q a))) (GroupRing.L (6 * n + 5 + 1)) = s ((ring (6 * n + 5 + 1)).mul (iv n Q) c) := by
  have hQQ := iv_mul n hpr Q hQ
  have e := reindex (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) _ (CMInert.complete_allZ (6 * n + 5 + 1) (Cyclo3.cyc3 (ring (3 * m + 2 + 1)))) (fun a => (ring (6 * n + 5 + 1)).mul Q a) (fun b => (ring (6 * n + 5 + 1)).mul (iv n Q) b)
    (fun x => by rw [show (ring (6 * n + 5 + 1)).mul (iv n Q) ((ring (6 * n + 5 + 1)).mul Q x) = (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul (iv n Q) Q) x by lib_ring, hQQ]; lib_ring)
    (fun y => by rw [show (ring (6 * n + 5 + 1)).mul Q ((ring (6 * n + 5 + 1)).mul (iv n Q) y) = (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul (iv n Q) Q) y by lib_ring, hQQ]; lib_ring)
    (fun b => (Cyclo3.cyc3 (ring (3 * m + 2 + 1))).mul (delta (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) b c) (s ((ring (6 * n + 5 + 1)).mul (iv n Q) b)))
  have e2 : sumK (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (fun a => (Cyclo3.cyc3 (ring (3 * m + 2 + 1))).mul (s a) (delta (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) c ((ring (6 * n + 5 + 1)).mul Q a))) (GroupRing.L (6 * n + 5 + 1))
      = sumK (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (fun a => (fun b => (Cyclo3.cyc3 (ring (3 * m + 2 + 1))).mul (delta (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) b c) (s ((ring (6 * n + 5 + 1)).mul (iv n Q) b))) ((ring (6 * n + 5 + 1)).mul Q a)) (GroupRing.L (6 * n + 5 + 1)) :=
    sumK_ext (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) _ _ (fun a => by
      show _ = (Cyclo3.cyc3 (ring (3 * m + 2 + 1))).mul (delta (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) ((ring (6 * n + 5 + 1)).mul Q a) c) (s ((ring (6 * n + 5 + 1)).mul (iv n Q) ((ring (6 * n + 5 + 1)).mul Q a)))
      rw [show (ring (6 * n + 5 + 1)).mul (iv n Q) ((ring (6 * n + 5 + 1)).mul Q a) = a by rw [show (ring (6 * n + 5 + 1)).mul (iv n Q) ((ring (6 * n + 5 + 1)).mul Q a) = (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul (iv n Q) Q) a by lib_ring, hQQ]; lib_ring,
        delta_symm, (Cyclo3.cyc3 (ring (3 * m + 2 + 1))).mul_comm]) _
  rw [e2]
  exact e.trans (pick (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) _ (CMInert.complete_allZ (6 * n + 5 + 1) (Cyclo3.cyc3 (ring (3 * m + 2 + 1)))) _ c)

theorem om_pow1 (z : Zp (3 * m + 2 + 1) × Zp (3 * m + 2 + 1)) (h3 : pw (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) z 3 = (Cyclo3.cyc3 (ring (3 * m + 2 + 1))).one) : ∀ j, pw (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) z (3 * j + 1) = z
  | 0 => (Cyclo3.cyc3 (ring (3 * m + 2 + 1))).one_mul z
  | j + 1 => by
    rw [show 3 * (j + 1) + 1 = (3 * j + 1) + 3 by lib_nat, HasseCM.pw_add', om_pow1 z h3 j, h3]; lib_ring

theorem ph_pow' (z : Int × Int) : ∀ j, pw (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (ph (ring (3 * m + 2 + 1)) z) j = ph (ring (3 * m + 2 + 1)) (pw (Cyclo3.cyc3 LibInt.intR) z j)
  | 0 => (ph_one (ring (3 * m + 2 + 1))).symm
  | j + 1 => by show (Cyclo3.cyc3 (ring (3 * m + 2 + 1))).mul (pw (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (ph (ring (3 * m + 2 + 1)) z) j) (ph (ring (3 * m + 2 + 1)) z) = ph (ring (3 * m + 2 + 1)) ((Cyclo3.cyc3 LibInt.intR).mul (pw (Cyclo3.cyc3 LibInt.intR) z j) z); rw [ph_pow' z j, ph_mul]

/-- (φχ(x))^q = φχ(x) for q ≡ 1 (mod 3). -/
theorem frob_val' (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) (x : Zp (6 * n + 5 + 1)) : pw (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (ph (ring (3 * m + 2 + 1)) (chi3 n w x)) (3 * m + 2 + 1 + 1) = ph (ring (3 * m + 2 + 1)) (chi3 n w x) := by
  by_cases hx : x = (ring (6 * n + 5 + 1)).zero
  · rw [hx, chi3_zero]
    show (Cyclo3.cyc3 (ring (3 * m + 2 + 1))).mul (pw (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (ph (ring (3 * m + 2 + 1)) (Cyclo3.cyc3 LibInt.intR).zero) (3 * m + 2 + 1)) (ph (ring (3 * m + 2 + 1)) (Cyclo3.cyc3 LibInt.intR).zero) = ph (ring (3 * m + 2 + 1)) (Cyclo3.cyc3 LibInt.intR).zero
    rw [ph_zero, mul_zero]
  · have h3 : pw (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (ph (ring (3 * m + 2 + 1)) (chi3 n w x)) 3 = (Cyclo3.cyc3 (ring (3 * m + 2 + 1))).one := by
      rw [ph_pow']
      match exists_i n hpr w hw1 hw3 x hx with
      | ⟨i, hi, ei⟩ =>
        rw [val_of n hpr w hw1 hw3 x hx i hi ei]
        match i, hi with
        | 0, _ => exact ph_one (ring (3 * m + 2 + 1))
        | 1, _ => exact ph_one (ring (3 * m + 2 + 1))
        | 2, _ => exact ph_one (ring (3 * m + 2 + 1))
        | j + 3, hj => exact absurd hj (fun h => Nat.lt_irrefl 3 (Nat.lt_of_le_of_lt (Nat.le_add_left 3 j) h))
    rw [show 3 * m + 2 + 1 + 1 = 3 * (m + 1) + 1 by lib_nat, om_pow1 m _ h3 (m + 1)]

/-- N ⋆ g = 0. -/
theorem Ng (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) : gmul (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (Nv n) (G1 n w) = gzero (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) :=
  ext (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) _ _ (fun c => by
    rw [gt_mul]
    unfold gzero; rw [gt_tb]
    have e : sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).mul (gt (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (Nv n) a) (gt (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (G1 n w) ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg a)))) (GroupRing.L (6 * n + 5 + 1))
        = sumK (Cyclo3.cyc3 LibInt.intR) (fun a => chi3 n w ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg a))) (GroupRing.L (6 * n + 5 + 1)) :=
      sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun a => by unfold Nv G1; rw [gt_tb, gt_tb]; exact (Cyclo3.cyc3 LibInt.intR).one_mul _) _
    rw [e]
    exact (flip (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (chi3 n w) c).trans (chi3_sum n hpr w hw1 hw3))

theorem Xg (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) : gmul (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (Xv n) (G1 n w) = gmul (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (mono (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (Pe n)) (G1 n w) := by
  have h := Ng n hpr w hw1 hw3
  show (gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).mul ((gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).add (mono (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (Pe n)) ((gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).neg (Nv n))) (G1 n w) = (gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).mul (mono (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (Pe n)) (G1 n w)
  have h' : (gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).mul (Nv n) (G1 n w) = (gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).zero := h
  rw [show (gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).mul ((gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).add (mono (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (Pe n)) ((gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).neg (Nv n))) (G1 n w)
      = (gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).add ((gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).mul (mono (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (Pe n)) (G1 n w)) ((gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).neg ((gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).mul (Nv n) (G1 n w))) by lib_ring, h']
  lib_ring

/-- **Cubic reciprocity at a split q = 3(m + 1) + 1**: χ̄_p(q) = (J p)^{m+1} in 𝔽_q[ω]. -/
theorem cubic_recip_split (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (hq : ∀ d, Dv d (3 * m + 2 + 1 + 1) → d = 1 ∨ d = 3 * m + 2 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) (hQ : nsm (ring (6 * n + 5 + 1)) (3 * m + 2 + 1 + 1) (ring (6 * n + 5 + 1)).one ≠ (ring (6 * n + 5 + 1)).zero) :
    ph (ring (3 * m + 2 + 1)) (cb n w (nsm (ring (6 * n + 5 + 1)) (3 * m + 2 + 1 + 1) (ring (6 * n + 5 + 1)).one)) = (Cyclo3.cyc3 (ring (3 * m + 2 + 1))).mul (pw (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (ph (ring (3 * m + 2 + 1)) (J n w)) (m + 1)) (pw (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (ph (ring (3 * m + 2 + 1)) (Pe n)) (m + 1)) := by
  have hfrob : pw (gring (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1)) (mp' n m (G1 n w)) (3 * m + 2 + 1 + 1) = gmul (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1) (mono (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (ph (ring (3 * m + 2 + 1)) (cb n w (nsm (ring (6 * n + 5 + 1)) (3 * m + 2 + 1 + 1) (ring (6 * n + 5 + 1)).one)))) (mp' n m (G1 n w)) :=
    ext (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1) _ _ (fun c => by
      have hd := decomp (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1) (mp' n m (G1 n w))
      refine (congrArg (fun u => gt (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1) (pw (gring (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1)) u (3 * m + 2 + 1 + 1)) c) hd).trans ?_
      show gt (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1) (pw (gring (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1)) (sumK (gring (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1)) _ (GroupRing.L (6 * n + 5 + 1))) (3 * m + 2 + 1 + 1)) c = _
      rw [frob_sum (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1) (3 * m + 2) hq (charq' m), gt_sum, mono0_mulg]
      have e2 : sumK (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (fun a => gt (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1) (pw (gring (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1)) (mono (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1) a (gt (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1) (mp' n m (G1 n w)) a)) (3 * m + 2 + 1 + 1)) c) (GroupRing.L (6 * n + 5 + 1))
          = sumK (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (fun a => (Cyclo3.cyc3 (ring (3 * m + 2 + 1))).mul (pw (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (ph (ring (3 * m + 2 + 1)) (chi3 n w a)) (3 * m + 2 + 1 + 1)) (delta (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) c ((ring (6 * n + 5 + 1)).mul (nsm (ring (6 * n + 5 + 1)) (3 * m + 2 + 1 + 1) (ring (6 * n + 5 + 1)).one) a))) (GroupRing.L (6 * n + 5 + 1)) :=
        sumK_ext (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) _ _ (fun a => by
          rw [mono_pow, gt_mono, nsm_eq_mul]
          unfold mp' G1; rw [gt_tb, gt_tb]) _
      rw [e2, coefK' n m hpr _ hQ (fun a => pw (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (ph (ring (3 * m + 2 + 1)) (chi3 n w a)) (3 * m + 2 + 1 + 1)) c, frob_val' n m hpr w hw1 hw3, chi3_mul n hpr w hw1 hw3,
        chi_iv n hpr w hw1 hw3 _ hQ, ph_mul]
      unfold mp' G1; rw [gt_tb, gt_tb])
  have hg3 : pw (gring (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1)) (mp' n m (G1 n w)) 3 = gmul (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1) (mono (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (ph (ring (3 * m + 2 + 1)) (J n w))) (mp' n m (Xv n)) := by
    show gmul (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1) (gmul (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1) (gmul (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1) (gone (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1)) (mp' n m (G1 n w))) (mp' n m (G1 n w))) (mp' n m (G1 n w)) = _
    rw [gm_one, mp_mul', mp_mul', sq1 n hpr w hw1 hw3,
      show gmul (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (gmul (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (mono (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (J n w)) (G1 n ((ring (6 * n + 5 + 1)).mul w w))) (G1 n w)
        = gmul (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (mono (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (J n w)) (gmul (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (G1 n w) (G1 n ((ring (6 * n + 5 + 1)).mul w w))) by
          rw [gm_assoc, gm_comm (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (G1 n ((ring (6 * n + 5 + 1)).mul w w))],
      gg n hpr w hw1 hw3, ← mp_mul', mp_mono']
  have hYY : (gring (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1)).mul (mp' n m (Xv n)) (mp' n m (Xv n)) = (gring (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1)).mul (mono (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (ph (ring (3 * m + 2 + 1)) (Pe n))) (mp' n m (Xv n)) := by
    show gmul (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1) _ _ = gmul (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1) _ _
    rw [mp_mul', XX, ← mp_mul', mp_mono']
  have hYg : (gring (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1)).mul (mp' n m (Xv n)) (mp' n m (G1 n w)) = (gring (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1)).mul (mono (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (ph (ring (3 * m + 2 + 1)) (Pe n))) (mp' n m (G1 n w)) := by
    show gmul (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1) _ _ = gmul (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1) _ _
    rw [mp_mul', Xg n hpr w hw1 hw3, ← mp_mul', mp_mono']
  have L2 : pw (gring (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1)) (mp' n m (G1 n w)) (3 * m + 2 + 1 + 1) = gmul (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1) (mono (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero ((Cyclo3.cyc3 (ring (3 * m + 2 + 1))).mul (pw (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (ph (ring (3 * m + 2 + 1)) (J n w)) (m + 1)) (pw (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (ph (ring (3 * m + 2 + 1)) (Pe n)) (m + 1)))) (mp' n m (G1 n w)) := by
    rw [show 3 * m + 2 + 1 + 1 = 3 * (m + 1) + 1 by lib_nat]
    show (gring (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1)).mul (pw (gring (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1)) (mp' n m (G1 n w)) (3 * (m + 1))) (mp' n m (G1 n w)) = _
    rw [pw_mul_split, hg3]
    rw [show gmul (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1) (mono (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (ph (ring (3 * m + 2 + 1)) (J n w))) (mp' n m (Xv n)) = (gring (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1)).mul (mono (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (ph (ring (3 * m + 2 + 1)) (J n w))) (mp' n m (Xv n)) from rfl,
      pow_SY (gring (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1)) _ _ _ hYY m]
    rw [show (gring (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1)).mul ((gring (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1)).mul ((gring (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1)).mul (pw (gring (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1)) (mono (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (ph (ring (3 * m + 2 + 1)) (J n w))) (m + 1)) (pw (gring (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1)) (mono (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (ph (ring (3 * m + 2 + 1)) (Pe n))) m)) (mp' n m (Xv n))) (mp' n m (G1 n w))
        = (gring (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1)).mul ((gring (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1)).mul (pw (gring (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1)) (mono (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (ph (ring (3 * m + 2 + 1)) (J n w))) (m + 1)) (pw (gring (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1)) (mono (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (ph (ring (3 * m + 2 + 1)) (Pe n))) m)) ((gring (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1)).mul (mp' n m (Xv n)) (mp' n m (G1 n w))) by lib_ring, hYg]
    show gmul (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1) (gmul (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1) (pw (gring (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1)) (mono (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (ph (ring (3 * m + 2 + 1)) (J n w))) (m + 1)) (pw (gring (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1)) (mono (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (ph (ring (3 * m + 2 + 1)) (Pe n))) m))
      (gmul (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1) (mono (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (ph (ring (3 * m + 2 + 1)) (Pe n))) (mp' n m (G1 n w))) = _
    rw [mono0_pow, mono0_pow, mono0_mul2, ← gm_assoc, mono0_mul2]
    rw [show (Cyclo3.cyc3 (ring (3 * m + 2 + 1))).mul ((Cyclo3.cyc3 (ring (3 * m + 2 + 1))).mul (pw (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (ph (ring (3 * m + 2 + 1)) (J n w)) (m + 1)) (pw (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (ph (ring (3 * m + 2 + 1)) (Pe n)) m)) (ph (ring (3 * m + 2 + 1)) (Pe n))
        = (Cyclo3.cyc3 (ring (3 * m + 2 + 1))).mul (pw (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (ph (ring (3 * m + 2 + 1)) (J n w)) (m + 1)) (pw (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (ph (ring (3 * m + 2 + 1)) (Pe n)) (m + 1)) by
          show _ = (Cyclo3.cyc3 (ring (3 * m + 2 + 1))).mul (pw (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (ph (ring (3 * m + 2 + 1)) (J n w)) (m + 1)) ((Cyclo3.cyc3 (ring (3 * m + 2 + 1))).mul (pw (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (ph (ring (3 * m + 2 + 1)) (Pe n)) m) (ph (ring (3 * m + 2 + 1)) (Pe n))); lib_ring]
  have key := hfrob.symm.trans L2
  have k1 := congrArg (fun u => gt (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1) u (ring (6 * n + 5 + 1)).one) key
  have k2 : (Cyclo3.cyc3 (ring (3 * m + 2 + 1))).mul (ph (ring (3 * m + 2 + 1)) (cb n w (nsm (ring (6 * n + 5 + 1)) (3 * m + 2 + 1 + 1) (ring (6 * n + 5 + 1)).one))) (gt (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1) (mp' n m (G1 n w)) (ring (6 * n + 5 + 1)).one)
      = (Cyclo3.cyc3 (ring (3 * m + 2 + 1))).mul ((Cyclo3.cyc3 (ring (3 * m + 2 + 1))).mul (pw (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (ph (ring (3 * m + 2 + 1)) (J n w)) (m + 1)) (pw (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (ph (ring (3 * m + 2 + 1)) (Pe n)) (m + 1))) (gt (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1) (mp' n m (G1 n w)) (ring (6 * n + 5 + 1)).one) := by
    have := k1
    rw [mono0_mulg, mono0_mulg] at this
    exact this
  have hg1 : gt (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) (6 * n + 5 + 1) (mp' n m (G1 n w)) (ring (6 * n + 5 + 1)).one = (Cyclo3.cyc3 (ring (3 * m + 2 + 1))).one := by
    unfold mp' G1; rw [gt_tb, gt_tb, chi_one n hpr w hw1 hw3, ph_one]
  rw [hg1, (Cyclo3.cyc3 (ring (3 * m + 2 + 1))).mul_comm, (Cyclo3.cyc3 (ring (3 * m + 2 + 1))).one_mul, (Cyclo3.cyc3 (ring (3 * m + 2 + 1))).mul_comm, (Cyclo3.cyc3 (ring (3 * m + 2 + 1))).one_mul] at k2
  exact k2

end CubicRecipSplit

#print axioms CubicRecipSplit.mp_mul'
#print axioms CubicRecipSplit.mp_mono'
#print axioms CubicRecipSplit.charq'
#print axioms CubicRecipSplit.coefK'
#print axioms CubicRecipSplit.om_pow1
#print axioms CubicRecipSplit.ph_pow'
#print axioms CubicRecipSplit.frob_val'
#print axioms CubicRecipSplit.Ng
#print axioms CubicRecipSplit.Xg
#print axioms CubicRecipSplit.cubic_recip_split

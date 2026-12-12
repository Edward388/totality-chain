/-
  lang/QuartRecip — G2 (T43): quartic reciprocity for the primary-type prime J of ℤ[i] above p ≡ 1 (mod 4), at every rational prime q.

  p = 4n + 5, χ quartic character, J = Σ χ(t)χ(1 − t) (N(J) = p, QuartJacobi), φ : ℤ[i] → 𝔽_q[i] reduction. In 𝔽_q[i][C_p]:
    inert q = 4k + 3 (i^q = −i):  g^q = χ(q) ḡ,  g^{q+1} = χ(q)χ(−1) X,  g⁴ = J² X,  so
        quart_recip_inert    χ(q) χ(−1) = J^{2k+2} p^k       in 𝔽_q[i]
    split q = 4k + 5 (i^q = i):   g^q = χ̄(q) g,  g^q = (g⁴)^{k+1} g = J^{2k+2} p^{k+1} g, so
        quart_recip_split    χ̄(q) = J^{2k+2} p^{k+1}         in 𝔽_q[i]
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.QuartJacobi
import lang.CubicRecip

namespace QuartRecip

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius QuartChar QuartJacobi GroupRing GroupRingFrob
open LibRing (castZ castN)

variable (n : Nat)

section Gen
variable {R : Type} (T : CRing R)

def ph4 (z : Int × Int) : R × R := (castZ T z.1, castZ T z.2)

theorem ph4_add (x y : Int × Int) : ph4 T ((Cyclo4.cyc4 LibInt.intR).add x y) = (Cyclo4.cyc4 T).add (ph4 T x) (ph4 T y) := by
  apply Prod.ext
  · exact IntCast.castZ_add T x.1 y.1
  · exact IntCast.castZ_add T x.2 y.2

theorem ph4_mul (x y : Int × Int) : ph4 T ((Cyclo4.cyc4 LibInt.intR).mul x y) = (Cyclo4.cyc4 T).mul (ph4 T x) (ph4 T y) := by
  apply Prod.ext
  · show castZ T (x.1 * y.1 + -(x.2 * y.2)) = T.add (T.mul (castZ T x.1) (castZ T y.1)) (T.neg (T.mul (castZ T x.2) (castZ T y.2)))
    rw [IntCast.castZ_add, HasseDavenport.castZ_neg, HasseDavenport.castZ_mul, HasseDavenport.castZ_mul]
  · show castZ T (x.1 * y.2 + x.2 * y.1) = T.add (T.mul (castZ T x.1) (castZ T y.2)) (T.mul (castZ T x.2) (castZ T y.1))
    rw [IntCast.castZ_add, HasseDavenport.castZ_mul, HasseDavenport.castZ_mul]

theorem ph4_neg (x : Int × Int) : ph4 T ((Cyclo4.cyc4 LibInt.intR).neg x) = (Cyclo4.cyc4 T).neg (ph4 T x) := by
  apply Prod.ext
  · exact HasseDavenport.castZ_neg T x.1
  · exact HasseDavenport.castZ_neg T x.2

theorem ph4_one : ph4 T (Cyclo4.cyc4 LibInt.intR).one = (Cyclo4.cyc4 T).one := by
  apply Prod.ext
  · show castN T 1 = T.one
    exact add_zero' T _
  · rfl

theorem ph4_zero : ph4 T (Cyclo4.cyc4 LibInt.intR).zero = (Cyclo4.cyc4 T).zero := rfl

theorem ph4_sum {A : Type} (f : A → Int × Int) : ∀ l : List A, ph4 T (sumK (Cyclo4.cyc4 LibInt.intR) f l) = sumK (Cyclo4.cyc4 T) (fun a => ph4 T (f a)) l
  | [] => rfl
  | a :: l => by
    show ph4 T ((Cyclo4.cyc4 LibInt.intR).add (f a) (sumK _ f l)) = (Cyclo4.cyc4 T).add (ph4 T (f a)) (sumK (Cyclo4.cyc4 T) (fun a => ph4 T (f a)) l)
    rw [ph4_add, ph4_sum f l]

theorem ph4_delta {G : Type} [DecidableEq G] (x y : G) : ph4 T (delta (Cyclo4.cyc4 LibInt.intR) x y) = delta (Cyclo4.cyc4 T) x y := by
  unfold delta
  by_cases h : x = y
  · rw [ite_pos' _ _ h, ite_pos' _ _ h]; exact ph4_one T
  · rw [ite_neg' _ _ h, ite_neg' _ _ h]; exact ph4_zero T

theorem ph4_pow (z : Int × Int) : ∀ j, pw (Cyclo4.cyc4 T) (ph4 T z) j = ph4 T (pw (Cyclo4.cyc4 LibInt.intR) z j)
  | 0 => (ph4_one T).symm
  | j + 1 => by show (Cyclo4.cyc4 T).mul (pw _ (ph4 T z) j) (ph4 T z) = ph4 T ((Cyclo4.cyc4 LibInt.intR).mul (pw (Cyclo4.cyc4 LibInt.intR) z j) z); rw [ph4_pow z j, ph4_mul]

def mp4 (u : V (Int × Int) ((4 * n + 3 + 1) + 1)) : V (R × R) ((4 * n + 3 + 1) + 1) := tb (4 * n + 3 + 1) (fun a => ph4 T (gt (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) u a))

theorem mp4_mul (u v : V (Int × Int) ((4 * n + 3 + 1) + 1)) : gmul (Cyclo4.cyc4 T) (4 * n + 3 + 1) (mp4 n T u) (mp4 n T v) = mp4 n T (gmul (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) u v) :=
  ext (Cyclo4.cyc4 T) (4 * n + 3 + 1) _ _ (fun c => by
    unfold mp4
    rw [gt_tb, gt_mul, gt_mul, ph4_sum]
    exact sumK_ext (Cyclo4.cyc4 T) _ _ (fun a => by rw [gt_tb, gt_tb, ph4_mul]) _)

theorem mp4_mono (s : Int × Int) (a : Zp (4 * n + 3 + 1)) : mp4 n T (mono (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) a s) = mono (Cyclo4.cyc4 T) (4 * n + 3 + 1) a (ph4 T s) :=
  ext (Cyclo4.cyc4 T) (4 * n + 3 + 1) _ _ (fun c => by unfold mp4; rw [gt_tb, gt_mono, gt_mono, ph4_mul, ph4_delta])

theorem coef4 (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (Q : Zp (4 * n + 3 + 1)) (hQ : Q ≠ (ring (4 * n + 3 + 1)).zero) (s : Zp (4 * n + 3 + 1) → R × R) (c : Zp (4 * n + 3 + 1)) :
    sumK (Cyclo4.cyc4 T) (fun a => (Cyclo4.cyc4 T).mul (s a) (delta (Cyclo4.cyc4 T) c ((ring (4 * n + 3 + 1)).mul Q a))) (GroupRing.L (4 * n + 3 + 1)) = s ((ring (4 * n + 3 + 1)).mul (ivq n Q) c) := by
  have hQQ := ivq_mul n hpr Q hQ
  have e := reindex (Cyclo4.cyc4 T) _ (CMInert.complete_allZ (4 * n + 3 + 1) (Cyclo4.cyc4 T)) (fun a => (ring (4 * n + 3 + 1)).mul Q a) (fun b => (ring (4 * n + 3 + 1)).mul (ivq n Q) b)
    (fun x => by rw [show (ring (4 * n + 3 + 1)).mul (ivq n Q) ((ring (4 * n + 3 + 1)).mul Q x) = (ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).mul (ivq n Q) Q) x by lib_ring, hQQ]; lib_ring)
    (fun y => by rw [show (ring (4 * n + 3 + 1)).mul Q ((ring (4 * n + 3 + 1)).mul (ivq n Q) y) = (ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).mul (ivq n Q) Q) y by lib_ring, hQQ]; lib_ring)
    (fun b => (Cyclo4.cyc4 T).mul (delta (Cyclo4.cyc4 T) b c) (s ((ring (4 * n + 3 + 1)).mul (ivq n Q) b)))
  have e2 : sumK (Cyclo4.cyc4 T) (fun a => (Cyclo4.cyc4 T).mul (s a) (delta (Cyclo4.cyc4 T) c ((ring (4 * n + 3 + 1)).mul Q a))) (GroupRing.L (4 * n + 3 + 1))
      = sumK (Cyclo4.cyc4 T) (fun a => (fun b => (Cyclo4.cyc4 T).mul (delta (Cyclo4.cyc4 T) b c) (s ((ring (4 * n + 3 + 1)).mul (ivq n Q) b))) ((ring (4 * n + 3 + 1)).mul Q a)) (GroupRing.L (4 * n + 3 + 1)) :=
    sumK_ext (Cyclo4.cyc4 T) _ _ (fun a => by
      show _ = (Cyclo4.cyc4 T).mul (delta (Cyclo4.cyc4 T) ((ring (4 * n + 3 + 1)).mul Q a) c) (s ((ring (4 * n + 3 + 1)).mul (ivq n Q) ((ring (4 * n + 3 + 1)).mul Q a)))
      rw [show (ring (4 * n + 3 + 1)).mul (ivq n Q) ((ring (4 * n + 3 + 1)).mul Q a) = a by rw [show (ring (4 * n + 3 + 1)).mul (ivq n Q) ((ring (4 * n + 3 + 1)).mul Q a) = (ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).mul (ivq n Q) Q) a by lib_ring, hQQ]; lib_ring,
        delta_symm, (Cyclo4.cyc4 T).mul_comm]) _
  rw [e2]
  exact e.trans (pick (Cyclo4.cyc4 T) _ (CMInert.complete_allZ (4 * n + 3 + 1) (Cyclo4.cyc4 T)) _ c)

theorem charq4 (j : Nat) (hchar : nsm T j T.one = T.zero) : nsm (Cyclo4.cyc4 T) j (Cyclo4.cyc4 T).one = (Cyclo4.cyc4 T).zero := by
  have hn : ∀ m, nsm (Cyclo4.cyc4 T) m (Cyclo4.cyc4 T).one = (nsm T m T.one, nsm T m T.zero) := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => show (Cyclo4.cyc4 T).add (nsm (Cyclo4.cyc4 T) m (Cyclo4.cyc4 T).one) (Cyclo4.cyc4 T).one = _; rw [ih]; rfl
  rw [hn, hchar]
  apply Prod.ext
  · rfl
  · show nsm T j T.zero = T.zero
    rw [nsm_eq_mul, mul_zero]
end Gen

theorem chi4_4 (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (x : Zp (4 * n + 3 + 1)) (hx : x ≠ (ring (4 * n + 3 + 1)).zero) : pw (Cyclo4.cyc4 LibInt.intR) (chi4 n ι x) 4 = (Cyclo4.cyc4 LibInt.intR).one ∧ pw (Cyclo4.cyc4 LibInt.intR) (chi4 n ι x) 3 = chib n ι x := by
  unfold chib; rw [chi_ivq n hpr ι hi]
  match exists_j n hpr ι hi x hx with
  | ⟨j, hj, ej⟩ =>
    rw [val4 n hpr ι hi x hx j hj ej]
    match j, hj with
    | 0, _ => exact ⟨rfl, rfl⟩
    | 1, _ => exact ⟨rfl, rfl⟩
    | 2, _ => exact ⟨rfl, rfl⟩
    | 3, _ => exact ⟨rfl, rfl⟩
    | k + 4, hk => exact absurd hk (fun h => Nat.lt_irrefl 4 (Nat.lt_of_le_of_lt (Nat.le_add_left 4 k) h))

theorem pow4 {S' : Type} (G : CRing S') (z : S') (h4 : pw G z 4 = G.one) (r : Nat) : ∀ m, pw G z (4 * m + r) = pw G z r
  | 0 => by rw [show 4 * 0 + r = r by lib_nat]
  | m + 1 => by rw [show 4 * (m + 1) + r = (4 * m + r) + 4 by lib_nat, HasseCM.pw_add', pow4 G z h4 r m, h4]; lib_ring


/-- **Quartic reciprocity at an inert q = 4k + 3**: χ(q) χ̄(−1) = (J² )^{k+1} p^k in 𝔽_q[i]. -/
theorem quart_recip_inert (k : Nat) (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (hq : ∀ d, Dv d (4 * k + 1 + 1 + 1) → d = 1 ∨ d = 4 * k + 1 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (hQ : nsm (ring (4 * n + 3 + 1)) (4 * k + 1 + 1 + 1) (ring (4 * n + 3 + 1)).one ≠ (ring (4 * n + 3 + 1)).zero) :
    (Cyclo4.cyc4 (ring (4 * k + 1 + 1))).mul (ph4 (ring (4 * k + 1 + 1)) (chi4 n ι (nsm (ring (4 * n + 3 + 1)) (4 * k + 1 + 1 + 1) (ring (4 * n + 3 + 1)).one))) (ph4 (ring (4 * k + 1 + 1)) (chib n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)))
      = (Cyclo4.cyc4 (ring (4 * k + 1 + 1))).mul (pw (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) ((Cyclo4.cyc4 (ring (4 * k + 1 + 1))).mul ((Cyclo4.cyc4 (ring (4 * k + 1 + 1))).mul (ph4 (ring (4 * k + 1 + 1)) (Jq n (chi4 n ι))) (ph4 (ring (4 * k + 1 + 1)) (Jq n (chi4 n ι)))) (ph4 (ring (4 * k + 1 + 1)) (Cyclo4.cyc4 LibInt.intR).one)) (k + 1)) (pw (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (ph4 (ring (4 * k + 1 + 1)) (Ppq n)) k) := by

  have hP2 : pw (gring (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1)) (mp4 n (ring (4 * k + 1 + 1)) (Gq n (chi4 n ι))) 2 = gmul (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1) (mono (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (ph4 (ring (4 * k + 1 + 1)) (Jq n (chi4 n ι)))) (mp4 n (ring (4 * k + 1 + 1)) (Gq n (rho n ι))) := by
    show gmul (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1) (gmul (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1) (gone (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1)) (mp4 n (ring (4 * k + 1 + 1)) (Gq n (chi4 n ι)))) (mp4 n (ring (4 * k + 1 + 1)) (Gq n (chi4 n ι))) = _
    rw [gm_one, mp4_mul, E2gen n hpr _ (chi4_mul n hpr ι hi) (rho n ι) (fun c => rfl) (rho_zero n ι) (rho_sum n hpr ι hi), ← mp4_mul, mp4_mono]
  have hRR : (gring (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1)).mul (mp4 n (ring (4 * k + 1 + 1)) (Gq n (rho n ι))) (mp4 n (ring (4 * k + 1 + 1)) (Gq n (rho n ι))) = (gring (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1)).mul (mono (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (ph4 (ring (4 * k + 1 + 1)) (Cyclo4.cyc4 LibInt.intR).one)) (mp4 n (ring (4 * k + 1 + 1)) (Xq n)) := by
    show gmul (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1) _ _ = gmul (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1) _ _
    rw [mp4_mul, E4 n hpr ι hi, ← mp4_mul, mp4_mono]
  have hYY : (gring (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1)).mul (mp4 n (ring (4 * k + 1 + 1)) (Xq n)) (mp4 n (ring (4 * k + 1 + 1)) (Xq n)) = (gring (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1)).mul (mono (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (ph4 (ring (4 * k + 1 + 1)) (Ppq n))) (mp4 n (ring (4 * k + 1 + 1)) (Xq n)) := by
    show gmul (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1) _ _ = gmul (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1) _ _
    rw [mp4_mul, XXq, ← mp4_mul, mp4_mono]
  have m2 : ∀ s t, (gring (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1)).mul (mono (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero s) (mono (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero t) = mono (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero ((Cyclo4.cyc4 (ring (4 * k + 1 + 1))).mul s t) :=
    fun s t => CubicRecip.mono0_mul2 (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1) s t
  have hP4 : pw (gring (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1)) (mp4 n (ring (4 * k + 1 + 1)) (Gq n (chi4 n ι))) 4 = (gring (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1)).mul (mono (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero ((Cyclo4.cyc4 (ring (4 * k + 1 + 1))).mul ((Cyclo4.cyc4 (ring (4 * k + 1 + 1))).mul (ph4 (ring (4 * k + 1 + 1)) (Jq n (chi4 n ι))) (ph4 (ring (4 * k + 1 + 1)) (Jq n (chi4 n ι)))) (ph4 (ring (4 * k + 1 + 1)) (Cyclo4.cyc4 LibInt.intR).one))) (mp4 n (ring (4 * k + 1 + 1)) (Xq n)) := by
    rw [(CubicRecip.pw_mul_split (gring (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1)) (mp4 n (ring (4 * k + 1 + 1)) (Gq n (chi4 n ι))) 2 2 : pw (gring (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1)) (mp4 n (ring (4 * k + 1 + 1)) (Gq n (chi4 n ι))) 4 = _), hP2]
    show (gring (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1)).mul ((gring (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1)).mul (gring (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1)).one ((gring (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1)).mul (mono (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (ph4 (ring (4 * k + 1 + 1)) (Jq n (chi4 n ι)))) (mp4 n (ring (4 * k + 1 + 1)) (Gq n (rho n ι))))) ((gring (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1)).mul (mono (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (ph4 (ring (4 * k + 1 + 1)) (Jq n (chi4 n ι)))) (mp4 n (ring (4 * k + 1 + 1)) (Gq n (rho n ι)))) = _
    rw [show (gring (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1)).mul ((gring (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1)).mul (gring (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1)).one ((gring (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1)).mul (mono (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (ph4 (ring (4 * k + 1 + 1)) (Jq n (chi4 n ι)))) (mp4 n (ring (4 * k + 1 + 1)) (Gq n (rho n ι))))) ((gring (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1)).mul (mono (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (ph4 (ring (4 * k + 1 + 1)) (Jq n (chi4 n ι)))) (mp4 n (ring (4 * k + 1 + 1)) (Gq n (rho n ι))))
        = (gring (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1)).mul ((gring (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1)).mul (mono (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (ph4 (ring (4 * k + 1 + 1)) (Jq n (chi4 n ι)))) (mono (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (ph4 (ring (4 * k + 1 + 1)) (Jq n (chi4 n ι))))) ((gring (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1)).mul (mp4 n (ring (4 * k + 1 + 1)) (Gq n (rho n ι))) (mp4 n (ring (4 * k + 1 + 1)) (Gq n (rho n ι)))) by lib_ring,
      hRR, m2, show (gring (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1)).mul (mono (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero ((Cyclo4.cyc4 (ring (4 * k + 1 + 1))).mul (ph4 (ring (4 * k + 1 + 1)) (Jq n (chi4 n ι))) (ph4 (ring (4 * k + 1 + 1)) (Jq n (chi4 n ι))))) ((gring (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1)).mul (mono (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (ph4 (ring (4 * k + 1 + 1)) (Cyclo4.cyc4 LibInt.intR).one)) (mp4 n (ring (4 * k + 1 + 1)) (Xq n)))
        = (gring (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1)).mul ((gring (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1)).mul (mono (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero ((Cyclo4.cyc4 (ring (4 * k + 1 + 1))).mul (ph4 (ring (4 * k + 1 + 1)) (Jq n (chi4 n ι))) (ph4 (ring (4 * k + 1 + 1)) (Jq n (chi4 n ι))))) (mono (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (ph4 (ring (4 * k + 1 + 1)) (Cyclo4.cyc4 LibInt.intR).one))) (mp4 n (ring (4 * k + 1 + 1)) (Xq n)) by lib_ring, m2]
  have hfv : ∀ x, pw (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (ph4 (ring (4 * k + 1 + 1)) (chi4 n ι x)) (4 * k + 1 + 1 + 1) = ph4 (ring (4 * k + 1 + 1)) (chib n ι x) := fun x => by
    by_cases hx : x = (ring (4 * n + 3 + 1)).zero
    · rw [hx, chi4_zero]
      show (Cyclo4.cyc4 (ring (4 * k + 1 + 1))).mul (pw (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (ph4 (ring (4 * k + 1 + 1)) (Cyclo4.cyc4 LibInt.intR).zero) (4 * k + 1 + 1)) (ph4 (ring (4 * k + 1 + 1)) (Cyclo4.cyc4 LibInt.intR).zero) = ph4 (ring (4 * k + 1 + 1)) (chib n ι (ring (4 * n + 3 + 1)).zero)
      rw [ph4_zero, mul_zero, chib_zero]; rfl
    · rw [ph4_pow, show (4 * k + 1 + 1 + 1) = 4 * k + 3 by lib_nat, pow4 (Cyclo4.cyc4 LibInt.intR) _ (chi4_4 n hpr ι hi x hx).1 3 k]
      rw [← ph4_pow, ph4_pow]
      exact congrArg (ph4 (ring (4 * k + 1 + 1))) (chi4_4 n hpr ι hi x hx).2
  have hfrob : pw (gring (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1)) (mp4 n (ring (4 * k + 1 + 1)) (Gq n (chi4 n ι))) (4 * k + 1 + 1 + 1) = gmul (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1) (mono (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (ph4 (ring (4 * k + 1 + 1)) (chi4 n ι (nsm (ring (4 * n + 3 + 1)) (4 * k + 1 + 1 + 1) (ring (4 * n + 3 + 1)).one)))) (mp4 n (ring (4 * k + 1 + 1)) (Gq n (chib n ι))) :=
    ext (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1) _ _ (fun c => by
      have hd := decomp (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1) (mp4 n (ring (4 * k + 1 + 1)) (Gq n (chi4 n ι)))
      refine (congrArg (fun u => gt (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1) (pw (gring (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1)) u (4 * k + 1 + 1 + 1)) c) hd).trans ?_
      show gt (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1) (pw (gring (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1)) (sumK (gring (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1)) _ (GroupRing.L (4 * n + 3 + 1))) (4 * k + 1 + 1 + 1)) c = _
      rw [frob_sum (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1) (4 * k + 1) hq (charq4 (ring (4 * k + 1 + 1)) _ (char_p _)), gt_sum, JacobiNorm.mono0_mulg]
      have e2 : sumK (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (fun a => gt (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1) (pw (gring (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1)) (mono (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1) a (gt (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1) (mp4 n (ring (4 * k + 1 + 1)) (Gq n (chi4 n ι))) a)) (4 * k + 1 + 1 + 1)) c) (GroupRing.L (4 * n + 3 + 1))
          = sumK (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (fun a => (Cyclo4.cyc4 (ring (4 * k + 1 + 1))).mul (pw (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (ph4 (ring (4 * k + 1 + 1)) (chi4 n ι a)) (4 * k + 1 + 1 + 1)) (delta (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) c ((ring (4 * n + 3 + 1)).mul (nsm (ring (4 * n + 3 + 1)) (4 * k + 1 + 1 + 1) (ring (4 * n + 3 + 1)).one) a))) (GroupRing.L (4 * n + 3 + 1)) :=
        sumK_ext (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) _ _ (fun a => by
          rw [mono_pow, gt_mono, nsm_eq_mul]
          unfold mp4 Gq; rw [gt_tb, gt_tb]) _
      rw [e2, coef4 n (ring (4 * k + 1 + 1)) hpr _ hQ (fun a => pw (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (ph4 (ring (4 * k + 1 + 1)) (chi4 n ι a)) (4 * k + 1 + 1 + 1)) c, hfv]
      rw [chib_mul n hpr ι hi, show chib n ι (ivq n (nsm (ring (4 * n + 3 + 1)) (4 * k + 1 + 1 + 1) (ring (4 * n + 3 + 1)).one)) = chi4 n ι (nsm (ring (4 * n + 3 + 1)) (4 * k + 1 + 1 + 1) (ring (4 * n + 3 + 1)).one) by unfold chib; rw [ivq_iv n hpr], ph4_mul]
      unfold mp4 Gq; rw [gt_tb, gt_tb])

  have L1 : pw (gring (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1)) (mp4 n (ring (4 * k + 1 + 1)) (Gq n (chi4 n ι))) ((4 * k + 1 + 1 + 1) + 1) = gmul (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1) (mono (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero ((Cyclo4.cyc4 (ring (4 * k + 1 + 1))).mul (ph4 (ring (4 * k + 1 + 1)) (chi4 n ι (nsm (ring (4 * n + 3 + 1)) (4 * k + 1 + 1 + 1) (ring (4 * n + 3 + 1)).one))) (ph4 (ring (4 * k + 1 + 1)) (chib n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one))))) (mp4 n (ring (4 * k + 1 + 1)) (Xq n)) := by
    show gmul (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1) (pw (gring (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1)) (mp4 n (ring (4 * k + 1 + 1)) (Gq n (chi4 n ι))) (4 * k + 1 + 1 + 1)) (mp4 n (ring (4 * k + 1 + 1)) (Gq n (chi4 n ι))) = _
    rw [hfrob, gm_assoc, mp4_mul, gm_comm (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (Gq n (chib n ι)), E1 n hpr ι hi, ← mp4_mul, mp4_mono, ← gm_assoc]
    exact congrArg (fun u => gmul (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1) u (mp4 n (ring (4 * k + 1 + 1)) (Xq n))) (m2 _ _)
  have L2 : pw (gring (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1)) (mp4 n (ring (4 * k + 1 + 1)) (Gq n (chi4 n ι))) ((4 * k + 1 + 1 + 1) + 1) = gmul (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1) (mono (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero ((Cyclo4.cyc4 (ring (4 * k + 1 + 1))).mul (pw (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) ((Cyclo4.cyc4 (ring (4 * k + 1 + 1))).mul ((Cyclo4.cyc4 (ring (4 * k + 1 + 1))).mul (ph4 (ring (4 * k + 1 + 1)) (Jq n (chi4 n ι))) (ph4 (ring (4 * k + 1 + 1)) (Jq n (chi4 n ι)))) (ph4 (ring (4 * k + 1 + 1)) (Cyclo4.cyc4 LibInt.intR).one)) (k + 1)) (pw (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (ph4 (ring (4 * k + 1 + 1)) (Ppq n)) k))) (mp4 n (ring (4 * k + 1 + 1)) (Xq n)) := by
    rw [show (4 * k + 1 + 1 + 1) + 1 = 4 * (k + 1) by lib_nat, CubicRecip.pw_mul_split, hP4, CubicRecip.pow_SY (gring (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1)) _ _ _ hYY k]
    show gmul (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1) (gmul (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1) (pw (gring (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1)) (mono (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero _) (k + 1)) (pw (gring (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1)) (mono (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (ph4 (ring (4 * k + 1 + 1)) (Ppq n))) k)) (mp4 n (ring (4 * k + 1 + 1)) (Xq n)) = _
    rw [CubicRecip.mono0_pow, CubicRecip.mono0_pow, CubicRecip.mono0_mul2]
  have key := L1.symm.trans L2
  have k1 := congrArg (fun u => gt (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1) u (ring (4 * n + 3 + 1)).one) key
  have k2 := k1
  rw [JacobiNorm.mono0_mulg, JacobiNorm.mono0_mulg] at k2
  have hX1 : gt (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * n + 3 + 1) (mp4 n (ring (4 * k + 1 + 1)) (Xq n)) (ring (4 * n + 3 + 1)).one = (Cyclo4.cyc4 (ring (4 * k + 1 + 1))).neg (Cyclo4.cyc4 (ring (4 * k + 1 + 1))).one := by
    unfold mp4; rw [gt_tb, gt_Xq]; unfold delta; rw [ite_neg' _ _ (PowerSum.one_ne_zero' _)]
    rw [ph4_add, ph4_mul, ph4_zero, mul_zero, ph4_neg, ph4_one]; lib_ring
  rw [hX1] at k2
  calc _ = (Cyclo4.cyc4 (ring (4 * k + 1 + 1))).mul ((Cyclo4.cyc4 (ring (4 * k + 1 + 1))).mul ((Cyclo4.cyc4 (ring (4 * k + 1 + 1))).mul (ph4 (ring (4 * k + 1 + 1)) (chi4 n ι (nsm (ring (4 * n + 3 + 1)) (4 * k + 1 + 1 + 1) (ring (4 * n + 3 + 1)).one))) (ph4 (ring (4 * k + 1 + 1)) (chib n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)))) ((Cyclo4.cyc4 (ring (4 * k + 1 + 1))).neg (Cyclo4.cyc4 (ring (4 * k + 1 + 1))).one)) ((Cyclo4.cyc4 (ring (4 * k + 1 + 1))).neg (Cyclo4.cyc4 (ring (4 * k + 1 + 1))).one) := by lib_ring
    _ = _ := by rw [k2]; lib_ring

/-- **Quartic reciprocity at a split q = 4k + 5**: χ̄(q) = (J²)^{k+1} p^{k+1} in 𝔽_q[i]. -/
theorem quart_recip_split (k : Nat) (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (hq : ∀ d, Dv d (4 * k + 3 + 1 + 1) → d = 1 ∨ d = 4 * k + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (hQ : nsm (ring (4 * n + 3 + 1)) (4 * k + 3 + 1 + 1) (ring (4 * n + 3 + 1)).one ≠ (ring (4 * n + 3 + 1)).zero) :
    ph4 (ring (4 * k + 3 + 1)) (chib n ι (nsm (ring (4 * n + 3 + 1)) (4 * k + 3 + 1 + 1) (ring (4 * n + 3 + 1)).one))
      = (Cyclo4.cyc4 (ring (4 * k + 3 + 1))).mul (pw (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) ((Cyclo4.cyc4 (ring (4 * k + 3 + 1))).mul ((Cyclo4.cyc4 (ring (4 * k + 3 + 1))).mul (ph4 (ring (4 * k + 3 + 1)) (Jq n (chi4 n ι))) (ph4 (ring (4 * k + 3 + 1)) (Jq n (chi4 n ι)))) (ph4 (ring (4 * k + 3 + 1)) (Cyclo4.cyc4 LibInt.intR).one)) (k + 1)) (pw (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (ph4 (ring (4 * k + 3 + 1)) (Ppq n)) (k + 1)) := by

  have hP2 : pw (gring (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1)) (mp4 n (ring (4 * k + 3 + 1)) (Gq n (chi4 n ι))) 2 = gmul (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) (mono (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (ph4 (ring (4 * k + 3 + 1)) (Jq n (chi4 n ι)))) (mp4 n (ring (4 * k + 3 + 1)) (Gq n (rho n ι))) := by
    show gmul (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) (gmul (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) (gone (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1)) (mp4 n (ring (4 * k + 3 + 1)) (Gq n (chi4 n ι)))) (mp4 n (ring (4 * k + 3 + 1)) (Gq n (chi4 n ι))) = _
    rw [gm_one, mp4_mul, E2gen n hpr _ (chi4_mul n hpr ι hi) (rho n ι) (fun c => rfl) (rho_zero n ι) (rho_sum n hpr ι hi), ← mp4_mul, mp4_mono]
  have hRR : (gring (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1)).mul (mp4 n (ring (4 * k + 3 + 1)) (Gq n (rho n ι))) (mp4 n (ring (4 * k + 3 + 1)) (Gq n (rho n ι))) = (gring (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1)).mul (mono (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (ph4 (ring (4 * k + 3 + 1)) (Cyclo4.cyc4 LibInt.intR).one)) (mp4 n (ring (4 * k + 3 + 1)) (Xq n)) := by
    show gmul (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) _ _ = gmul (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) _ _
    rw [mp4_mul, E4 n hpr ι hi, ← mp4_mul, mp4_mono]
  have hYY : (gring (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1)).mul (mp4 n (ring (4 * k + 3 + 1)) (Xq n)) (mp4 n (ring (4 * k + 3 + 1)) (Xq n)) = (gring (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1)).mul (mono (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (ph4 (ring (4 * k + 3 + 1)) (Ppq n))) (mp4 n (ring (4 * k + 3 + 1)) (Xq n)) := by
    show gmul (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) _ _ = gmul (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) _ _
    rw [mp4_mul, XXq, ← mp4_mul, mp4_mono]
  have m2 : ∀ s t, (gring (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1)).mul (mono (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero s) (mono (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero t) = mono (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero ((Cyclo4.cyc4 (ring (4 * k + 3 + 1))).mul s t) :=
    fun s t => CubicRecip.mono0_mul2 (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) s t
  have hP4 : pw (gring (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1)) (mp4 n (ring (4 * k + 3 + 1)) (Gq n (chi4 n ι))) 4 = (gring (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1)).mul (mono (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero ((Cyclo4.cyc4 (ring (4 * k + 3 + 1))).mul ((Cyclo4.cyc4 (ring (4 * k + 3 + 1))).mul (ph4 (ring (4 * k + 3 + 1)) (Jq n (chi4 n ι))) (ph4 (ring (4 * k + 3 + 1)) (Jq n (chi4 n ι)))) (ph4 (ring (4 * k + 3 + 1)) (Cyclo4.cyc4 LibInt.intR).one))) (mp4 n (ring (4 * k + 3 + 1)) (Xq n)) := by
    rw [(CubicRecip.pw_mul_split (gring (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1)) (mp4 n (ring (4 * k + 3 + 1)) (Gq n (chi4 n ι))) 2 2 : pw (gring (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1)) (mp4 n (ring (4 * k + 3 + 1)) (Gq n (chi4 n ι))) 4 = _), hP2]
    show (gring (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1)).mul ((gring (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1)).mul (gring (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1)).one ((gring (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1)).mul (mono (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (ph4 (ring (4 * k + 3 + 1)) (Jq n (chi4 n ι)))) (mp4 n (ring (4 * k + 3 + 1)) (Gq n (rho n ι))))) ((gring (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1)).mul (mono (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (ph4 (ring (4 * k + 3 + 1)) (Jq n (chi4 n ι)))) (mp4 n (ring (4 * k + 3 + 1)) (Gq n (rho n ι)))) = _
    rw [show (gring (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1)).mul ((gring (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1)).mul (gring (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1)).one ((gring (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1)).mul (mono (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (ph4 (ring (4 * k + 3 + 1)) (Jq n (chi4 n ι)))) (mp4 n (ring (4 * k + 3 + 1)) (Gq n (rho n ι))))) ((gring (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1)).mul (mono (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (ph4 (ring (4 * k + 3 + 1)) (Jq n (chi4 n ι)))) (mp4 n (ring (4 * k + 3 + 1)) (Gq n (rho n ι))))
        = (gring (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1)).mul ((gring (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1)).mul (mono (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (ph4 (ring (4 * k + 3 + 1)) (Jq n (chi4 n ι)))) (mono (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (ph4 (ring (4 * k + 3 + 1)) (Jq n (chi4 n ι))))) ((gring (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1)).mul (mp4 n (ring (4 * k + 3 + 1)) (Gq n (rho n ι))) (mp4 n (ring (4 * k + 3 + 1)) (Gq n (rho n ι)))) by lib_ring,
      hRR, m2, show (gring (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1)).mul (mono (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero ((Cyclo4.cyc4 (ring (4 * k + 3 + 1))).mul (ph4 (ring (4 * k + 3 + 1)) (Jq n (chi4 n ι))) (ph4 (ring (4 * k + 3 + 1)) (Jq n (chi4 n ι))))) ((gring (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1)).mul (mono (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (ph4 (ring (4 * k + 3 + 1)) (Cyclo4.cyc4 LibInt.intR).one)) (mp4 n (ring (4 * k + 3 + 1)) (Xq n)))
        = (gring (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1)).mul ((gring (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1)).mul (mono (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero ((Cyclo4.cyc4 (ring (4 * k + 3 + 1))).mul (ph4 (ring (4 * k + 3 + 1)) (Jq n (chi4 n ι))) (ph4 (ring (4 * k + 3 + 1)) (Jq n (chi4 n ι))))) (mono (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (ph4 (ring (4 * k + 3 + 1)) (Cyclo4.cyc4 LibInt.intR).one))) (mp4 n (ring (4 * k + 3 + 1)) (Xq n)) by lib_ring, m2]
  have hfv : ∀ x, pw (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (ph4 (ring (4 * k + 3 + 1)) (chi4 n ι x)) (4 * k + 3 + 1 + 1) = ph4 (ring (4 * k + 3 + 1)) (chi4 n ι x) := fun x => by
    by_cases hx : x = (ring (4 * n + 3 + 1)).zero
    · rw [hx, chi4_zero]
      show (Cyclo4.cyc4 (ring (4 * k + 3 + 1))).mul (pw (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (ph4 (ring (4 * k + 3 + 1)) (Cyclo4.cyc4 LibInt.intR).zero) (4 * k + 3 + 1)) (ph4 (ring (4 * k + 3 + 1)) (Cyclo4.cyc4 LibInt.intR).zero) = ph4 (ring (4 * k + 3 + 1)) (Cyclo4.cyc4 LibInt.intR).zero
      rw [ph4_zero, mul_zero]
    · rw [ph4_pow, show (4 * k + 3 + 1 + 1) = 4 * (k + 1) + 1 by lib_nat, pow4 (Cyclo4.cyc4 LibInt.intR) _ (chi4_4 n hpr ι hi x hx).1 1 (k + 1)]
      exact congrArg (ph4 (ring (4 * k + 3 + 1))) (((Cyclo4.cyc4 LibInt.intR)).one_mul _)
  have hfrob : pw (gring (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1)) (mp4 n (ring (4 * k + 3 + 1)) (Gq n (chi4 n ι))) (4 * k + 3 + 1 + 1) = gmul (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) (mono (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (ph4 (ring (4 * k + 3 + 1)) (chib n ι (nsm (ring (4 * n + 3 + 1)) (4 * k + 3 + 1 + 1) (ring (4 * n + 3 + 1)).one)))) (mp4 n (ring (4 * k + 3 + 1)) (Gq n (chi4 n ι))) :=
    ext (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) _ _ (fun c => by
      have hd := decomp (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) (mp4 n (ring (4 * k + 3 + 1)) (Gq n (chi4 n ι)))
      refine (congrArg (fun u => gt (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) (pw (gring (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1)) u (4 * k + 3 + 1 + 1)) c) hd).trans ?_
      show gt (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) (pw (gring (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1)) (sumK (gring (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1)) _ (GroupRing.L (4 * n + 3 + 1))) (4 * k + 3 + 1 + 1)) c = _
      rw [frob_sum (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) (4 * k + 3) hq (charq4 (ring (4 * k + 3 + 1)) _ (char_p _)), gt_sum, JacobiNorm.mono0_mulg]
      have e2 : sumK (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (fun a => gt (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) (pw (gring (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1)) (mono (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) a (gt (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) (mp4 n (ring (4 * k + 3 + 1)) (Gq n (chi4 n ι))) a)) (4 * k + 3 + 1 + 1)) c) (GroupRing.L (4 * n + 3 + 1))
          = sumK (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (fun a => (Cyclo4.cyc4 (ring (4 * k + 3 + 1))).mul (pw (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (ph4 (ring (4 * k + 3 + 1)) (chi4 n ι a)) (4 * k + 3 + 1 + 1)) (delta (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) c ((ring (4 * n + 3 + 1)).mul (nsm (ring (4 * n + 3 + 1)) (4 * k + 3 + 1 + 1) (ring (4 * n + 3 + 1)).one) a))) (GroupRing.L (4 * n + 3 + 1)) :=
        sumK_ext (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) _ _ (fun a => by
          rw [mono_pow, gt_mono, nsm_eq_mul]
          unfold mp4 Gq; rw [gt_tb, gt_tb]) _
      rw [e2, coef4 n (ring (4 * k + 3 + 1)) hpr _ hQ (fun a => pw (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (ph4 (ring (4 * k + 3 + 1)) (chi4 n ι a)) (4 * k + 3 + 1 + 1)) c, hfv]
      rw [chi4_mul n hpr ι hi, ph4_mul]
      unfold mp4 Gq chib; rw [gt_tb, gt_tb])

  have hNg : gmul (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (Nq n) (Gq n (chi4 n ι)) = gzero (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) :=
    ext (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) _ _ (fun c => by
      rw [gt_mul]
      unfold gzero; rw [gt_tb]
      have e : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (gt (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (Nq n) a) (gt (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (Gq n (chi4 n ι)) ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg a)))) (GroupRing.L (4 * n + 3 + 1))
          = sumK (Cyclo4.cyc4 LibInt.intR) (fun a => chi4 n ι ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg a))) (GroupRing.L (4 * n + 3 + 1)) :=
        sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun a => by unfold Nq Gq; rw [gt_tb, gt_tb]; exact (Cyclo4.cyc4 LibInt.intR).one_mul _) _
      rw [e]
      exact (flip (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (chi4 n ι) c).trans (chi4_sum n hpr ι hi))
  have hXg : (gring (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1)).mul (mp4 n (ring (4 * k + 3 + 1)) (Xq n)) (mp4 n (ring (4 * k + 3 + 1)) (Gq n (chi4 n ι))) = (gring (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1)).mul (mono (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (ph4 (ring (4 * k + 3 + 1)) (Ppq n))) (mp4 n (ring (4 * k + 3 + 1)) (Gq n (chi4 n ι))) := by
    show gmul (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) _ _ = gmul (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) _ _
    have hXgE : gmul (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (Xq n) (Gq n (chi4 n ι)) = gmul (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (mono (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (Ppq n)) (Gq n (chi4 n ι)) := by
      have h' : (gring (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1)).mul (Nq n) (Gq n (chi4 n ι)) = (gring (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1)).zero := hNg
      show (gring (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1)).mul ((gring (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1)).add (mono (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (Ppq n)) ((gring (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1)).neg (Nq n))) (Gq n (chi4 n ι)) = (gring (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1)).mul (mono (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (Ppq n)) (Gq n (chi4 n ι))
      rw [show (gring (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1)).mul ((gring (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1)).add (mono (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (Ppq n)) ((gring (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1)).neg (Nq n))) (Gq n (chi4 n ι))
          = (gring (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1)).add ((gring (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1)).mul (mono (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (Ppq n)) (Gq n (chi4 n ι))) ((gring (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1)).neg ((gring (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1)).mul (Nq n) (Gq n (chi4 n ι)))) by lib_ring, h']
      lib_ring
    rw [mp4_mul, hXgE, ← mp4_mul, mp4_mono]
  have L2 : pw (gring (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1)) (mp4 n (ring (4 * k + 3 + 1)) (Gq n (chi4 n ι))) (4 * k + 3 + 1 + 1) = gmul (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) (mono (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero ((Cyclo4.cyc4 (ring (4 * k + 3 + 1))).mul (pw (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) ((Cyclo4.cyc4 (ring (4 * k + 3 + 1))).mul ((Cyclo4.cyc4 (ring (4 * k + 3 + 1))).mul (ph4 (ring (4 * k + 3 + 1)) (Jq n (chi4 n ι))) (ph4 (ring (4 * k + 3 + 1)) (Jq n (chi4 n ι)))) (ph4 (ring (4 * k + 3 + 1)) (Cyclo4.cyc4 LibInt.intR).one)) (k + 1)) (pw (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (ph4 (ring (4 * k + 3 + 1)) (Ppq n)) (k + 1)))) (mp4 n (ring (4 * k + 3 + 1)) (Gq n (chi4 n ι))) := by
    rw [show (4 * k + 3 + 1 + 1) = 4 * (k + 1) + 1 by lib_nat]
    show (gring (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1)).mul (pw (gring (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1)) (mp4 n (ring (4 * k + 3 + 1)) (Gq n (chi4 n ι))) (4 * (k + 1))) (mp4 n (ring (4 * k + 3 + 1)) (Gq n (chi4 n ι))) = _
    rw [CubicRecip.pw_mul_split, hP4, CubicRecip.pow_SY (gring (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1)) _ _ _ hYY k]
    rw [show (gring (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1)).mul ((gring (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1)).mul ((gring (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1)).mul (pw (gring (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1)) (mono (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero ((Cyclo4.cyc4 (ring (4 * k + 3 + 1))).mul ((Cyclo4.cyc4 (ring (4 * k + 3 + 1))).mul (ph4 (ring (4 * k + 3 + 1)) (Jq n (chi4 n ι))) (ph4 (ring (4 * k + 3 + 1)) (Jq n (chi4 n ι)))) (ph4 (ring (4 * k + 3 + 1)) (Cyclo4.cyc4 LibInt.intR).one))) (k + 1)) (pw (gring (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1)) (mono (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (ph4 (ring (4 * k + 3 + 1)) (Ppq n))) k)) (mp4 n (ring (4 * k + 3 + 1)) (Xq n))) (mp4 n (ring (4 * k + 3 + 1)) (Gq n (chi4 n ι)))
        = (gring (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1)).mul ((gring (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1)).mul (pw (gring (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1)) (mono (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero ((Cyclo4.cyc4 (ring (4 * k + 3 + 1))).mul ((Cyclo4.cyc4 (ring (4 * k + 3 + 1))).mul (ph4 (ring (4 * k + 3 + 1)) (Jq n (chi4 n ι))) (ph4 (ring (4 * k + 3 + 1)) (Jq n (chi4 n ι)))) (ph4 (ring (4 * k + 3 + 1)) (Cyclo4.cyc4 LibInt.intR).one))) (k + 1)) (pw (gring (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1)) (mono (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (ph4 (ring (4 * k + 3 + 1)) (Ppq n))) k)) ((gring (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1)).mul (mp4 n (ring (4 * k + 3 + 1)) (Xq n)) (mp4 n (ring (4 * k + 3 + 1)) (Gq n (chi4 n ι)))) by lib_ring, hXg]
    show gmul (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) (gmul (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) (pw (gring (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1)) (mono (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero _) (k + 1)) (pw (gring (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1)) (mono (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (ph4 (ring (4 * k + 3 + 1)) (Ppq n))) k)) (gmul (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) (mono (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (ph4 (ring (4 * k + 3 + 1)) (Ppq n))) (mp4 n (ring (4 * k + 3 + 1)) (Gq n (chi4 n ι)))) = _
    rw [CubicRecip.mono0_pow, CubicRecip.mono0_pow, CubicRecip.mono0_mul2, ← gm_assoc, CubicRecip.mono0_mul2]
    rw [show (Cyclo4.cyc4 (ring (4 * k + 3 + 1))).mul ((Cyclo4.cyc4 (ring (4 * k + 3 + 1))).mul (pw (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) ((Cyclo4.cyc4 (ring (4 * k + 3 + 1))).mul ((Cyclo4.cyc4 (ring (4 * k + 3 + 1))).mul (ph4 (ring (4 * k + 3 + 1)) (Jq n (chi4 n ι))) (ph4 (ring (4 * k + 3 + 1)) (Jq n (chi4 n ι)))) (ph4 (ring (4 * k + 3 + 1)) (Cyclo4.cyc4 LibInt.intR).one)) (k + 1)) (pw (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (ph4 (ring (4 * k + 3 + 1)) (Ppq n)) k)) (ph4 (ring (4 * k + 3 + 1)) (Ppq n))
        = (Cyclo4.cyc4 (ring (4 * k + 3 + 1))).mul (pw (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) ((Cyclo4.cyc4 (ring (4 * k + 3 + 1))).mul ((Cyclo4.cyc4 (ring (4 * k + 3 + 1))).mul (ph4 (ring (4 * k + 3 + 1)) (Jq n (chi4 n ι))) (ph4 (ring (4 * k + 3 + 1)) (Jq n (chi4 n ι)))) (ph4 (ring (4 * k + 3 + 1)) (Cyclo4.cyc4 LibInt.intR).one)) (k + 1)) ((Cyclo4.cyc4 (ring (4 * k + 3 + 1))).mul (pw (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (ph4 (ring (4 * k + 3 + 1)) (Ppq n)) k) (ph4 (ring (4 * k + 3 + 1)) (Ppq n))) by lib_ring]
    rfl
  have key := hfrob.symm.trans L2
  have k1 := congrArg (fun u => gt (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) u (ring (4 * n + 3 + 1)).one) key
  have k2 := k1
  rw [JacobiNorm.mono0_mulg, JacobiNorm.mono0_mulg] at k2
  have hg1 : gt (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (4 * n + 3 + 1) (mp4 n (ring (4 * k + 3 + 1)) (Gq n (chi4 n ι))) (ring (4 * n + 3 + 1)).one = (Cyclo4.cyc4 (ring (4 * k + 3 + 1))).one := by
    unfold mp4 Gq; rw [gt_tb, gt_tb, chi_one n hpr ι hi, ph4_one]
  rw [hg1, (Cyclo4.cyc4 (ring (4 * k + 3 + 1))).mul_comm, (Cyclo4.cyc4 (ring (4 * k + 3 + 1))).one_mul, (Cyclo4.cyc4 (ring (4 * k + 3 + 1))).mul_comm, (Cyclo4.cyc4 (ring (4 * k + 3 + 1))).one_mul] at k2
  exact k2

end QuartRecip

#print axioms QuartRecip.ph4_add
#print axioms QuartRecip.ph4_mul
#print axioms QuartRecip.ph4_neg
#print axioms QuartRecip.ph4_one
#print axioms QuartRecip.ph4_zero
#print axioms QuartRecip.ph4_sum
#print axioms QuartRecip.ph4_delta
#print axioms QuartRecip.ph4_pow
#print axioms QuartRecip.mp4_mul
#print axioms QuartRecip.mp4_mono
#print axioms QuartRecip.coef4
#print axioms QuartRecip.charq4
#print axioms QuartRecip.chi4_4
#print axioms QuartRecip.pow4
#print axioms QuartRecip.quart_recip_inert
#print axioms QuartRecip.quart_recip_split

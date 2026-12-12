/-
  ym/WilsonGapK — T45, G10: the truncated SU(2) Wilson weight itself, every dimension: for t ≤ 2^{-(4(j+1)+1)} the
  weight lies in Cone(2^{-(j+1)}) (WilsonCone.two_tn_le_gen), hence |w − 1| ≤ 2^{-(4j+1)} (ConeGap.activity), and if
  k + 7 ≤ 4j + 1 and 8d ≤ 2^k, GapConeK.gap_cone_k gives a volume-uniform gap on Z^d. Lean 4 core only, no axioms.
-/
import ym.GapConeK
import ym.WilsonGap

namespace WilsonGapK

open YMChain LinkIntegral SU2Char SU2CharExp WilsonCone MigdalCone ConeBound

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- **Wilson weights at t ≤ 2^{-(4(j+1)+1)} lie in Cone(2^{-(j+1)}).** -/
theorem wilson_cone_j (j : Nat) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h t : R) (hh : K.add h h = K.one)
    (h0 : O.le K.zero h) (ht0 : O.le K.zero t) (ht : O.le t (pwR K h (4 * (j + 1) + 1))) (Kk L : Nat) :
    Bd K O (pwR K h (j + 1)) 0 (K.one :: (wl K O F t Kk (L + 1)).tail) := by
  have hle : O.le h K.one := by
    have := O.add_le_add _ _ _ _ (O.le_refl h) h0; rw [DetChain.add_zero', hh] at this; exact this
  have th : O.le t h := O.le_trans _ _ _ ht (by
    have x := pw_anti K O h1 h h0 hle (4 * (j + 1) + 1) 1 (Nat.succ_le_succ (Nat.zero_le _))
    have e : pwR K h 1 = h := by show K.mul K.one h = h; rw [K.one_mul]
    rw [e] at x; exact x)
  have tt : O.le (K.mul t t) h := by
    have a := O.mul_le_mul_right _ _ _ th ht0
    have c := O.mul_le_mul_right _ _ _ th h0
    rw [K.mul_comm t h] at c
    have b := O.mul_le_mul_right _ _ _ hle h0
    rw [K.one_mul] at b
    exact O.le_trans _ _ _ (O.le_trans _ _ _ a c) b
  have w : Bd K O (pwR K h (j + 1)) 0 (wl K O F t Kk (L + 1)) := by
    apply bd_of_fun
    intro n
    have rb := ratio_bound K O F h1 h10 t ht0 n Kk
    refine ⟨rb.1, ?_⟩
    cases n with
    | zero =>
      have c0 := c0_ge_one K O F h1 h10 t ht0 Kk
      rw [F.mul_inv _ (MigdalStrong.ne_of_one_le K O h1 h10 _ c0)]
      show O.le K.one (K.mul (K.add K.one K.zero) K.one)
      rw [DetChain.add_zero', K.one_mul]; exact O.le_refl _
    | succ m =>
      have b1 := MigdalStrong.bS_le K O F h1 h10 t ht0 (m + 1) (Kk + 1)
      have g := MigdalStrong.gsum_le_two K O h1 h (K.mul t t) hh h0 (O.mul_nonneg _ _ ht0 ht0) tt (Kk + 1)
      have b2 := O.mul_le_mul_right _ _ _ g (AreaLower.pw_nn K O t ht0 h1 (m + 1))
      rw [K.mul_comm _ (pwR K t _), K.mul_comm (MigdalStrong.two K) (pwR K t _)] at b2
      have tw := two_tn_le_gen K O (j + 1) h1 h t hh h0 ht0 ht m
      rw [K.mul_comm (SU2Strong4D.two K)] at tw
      exact O.le_trans _ _ _ rb.2 (O.le_trans _ _ _ b1 (O.le_trans _ _ _ b2 tw))
  have c0 := c0_ge_one K O F h1 h10 t ht0 Kk
  have hd : wl K O F t Kk (L + 1) = K.one :: (wl K O F t Kk (L + 1)).tail := by
    show K.mul _ (F.inv _) :: _ = K.one :: _
    rw [F.mul_inv _ (MigdalStrong.ne_of_one_le K O h1 h10 _ c0)]
    rfl
  rw [hd] at w; exact w

open GKS LinkFactor MaskSum Closure Factor Seeds Count Indep PosRatio Expand Approx Poly Signed
  Dup DupAlg AreaG Join Reach HaarStr HaarPoly AreaH DupH DupAlgH GapG GapH InjCount ZdLinks ZdDegree ZdDist

variable {G : Type} {L : Nat} (H : Haar K O G L)

/-- **Wilson weight at t ≤ 2^{-(4(j+1)+1)}, any truncation: volume-uniform gap on Z^d whenever 8d ≤ 2^k, k + 7 ≤ 4j + 1.** -/
theorem wilson_gap_k (d k j : Nat) (hd8 : 4 * (2 * d) ≤ 2 ^ k) (hd16 : 2 * (4 * (2 * d) + 1) ≤ 2 ^ (k + 2))
    (hkj : k + 7 ≤ 4 * j + 1) (DH : DupHaar K O H) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (t : R) (ht0 : O.le K.zero t) (ht : O.le t (pwR K h (4 * (j + 1) + 1))) (Kk : Nat)
    (LL : List Lk) (hLL : nodupL LL) (hL : LL.length = L) (Pn : List Pq) (hnd : nodupL Pn)
    (hv : ∀ p, memL p Pn → valid d p) (p0 q0 : Pq)
    (hpq : disjN (vec LL p0) (vec LL q0))
    (tr : Nat → List G → R) (Up Uq : List G → R) (K1 : R) (Rr : Nat)
    (htd : ∀ i, depOn (spP L (Pn.map (vec LL)) i) (tr i)) (hUp : depOn ((vec LL p0).map nzb) Up)
    (hUq : depOn ((vec LL q0).map nzb) Uq)
    (hta : ∀ i, H.adm (tr i)) (hUpa : H.adm Up) (hUqa : H.adm Uq)
    (htr : ∀ i x, O.le (K.neg (K.add K.one K.one)) (tr i x) ∧ O.le (tr i x) (K.add K.one K.one))
    (hK1 : O.le K.zero K1) (hUpb : ∀ x, O.le (K.neg K1) (Up x) ∧ O.le (Up x) K1)
    (hUqb : ∀ x, O.le (K.neg K1) (Uq x) ∧ O.le (Uq x) K1)
    (hdist : ¬ dcl (Rr + 1) p0.1 q0.1)
    (M : List Bool) (hM : M.length = Pn.length) :
    let f0 : Nat → List G → R := fun i x => SU2Char.dot K 1 (WilsonCone.wl K O F t Kk 11).tail (ChiBound.c K (tr i x))
    let s := F.inv (K.add K.one (pwR K h (k + 7)))
    let κ := K.add K.one (pwR K h (k + 4))
    let w : Nat → List G → R := fun i x => K.add s (K.mul s (f0 i x))
    let Dd := K.add (K.mul (ZxH K O H w M (fun x => K.mul (Up x) (Uq x))) (ZxH K O H w M (fun _ => K.one)))
      (K.neg (K.mul (ZxH K O H w M Up) (ZxH K O H w M Uq)))
    let sc := cnt ((Pn.map (vec LL)).map (fun r => touch r (zadd (vec LL p0) (vec LL q0))))
    let B := K.mul (K.mul (K.mul (K.add K1 K1) (K.add K1 K1)) (pwR K (K.mul κ κ) sc))
      (K.mul (pwR K (K.add K.one (pwR K h (k + 1))) sc) (pwR K h Rr))
    O.le (K.neg (K.mul B (K.mul (ZxH K O H w M (fun _ => K.one)) (ZxH K O H w M (fun _ => K.one))))) (K.add Dd Dd) ∧
      O.le (K.add Dd Dd) (K.mul B (K.mul (ZxH K O H w M (fun _ => K.one)) (ZxH K O H w M (fun _ => K.one)))) := by
  intro f0
  have hc := wilson_cone_j K O F j h1 h10 h t hh h0 ht0 ht Kk 10
  have hl := GapInputs.hle_one K O h1 h hh h0
  have hx : K.mul (MigdalCone.four K) (pwR K (pwR K h (j + 1)) 4) = pwR K h (4 * j + 2) := by
    rw [Migdal.pw_pw, show (j + 1) * 4 = (4 * j + 2) + 2 from by lib_nat, GKS.pwR_add]
    show K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.mul (pwR K h (4 * j + 2)) (K.mul (K.mul K.one h) h)) = _
    have e : K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.mul (pwR K h (4 * j + 2)) (K.mul (K.mul K.one h) h))
        = K.mul (pwR K h (4 * j + 2)) (K.mul (K.add h h) (K.add h h)) := by lib_ring
    rw [e, hh, K.one_mul, K.mul_comm, K.one_mul]
  have x2 : K.add (pwR K h (4 * j + 2)) (pwR K h (4 * j + 2)) = pwR K h (4 * j + 1) := GapInputsK.dbl K h hh (4 * j + 1)
  have hxx : O.le (K.add (pwR K h (4 * j + 2)) (pwR K h (4 * j + 2))) K.one := by
    rw [x2]; exact ConeBound.pw_anti K O h1 h h0 hl (4 * j + 1) 0 (Nat.zero_le _)
  have epsle : O.le (pwR K h (4 * j + 1)) (pwR K h (k + 7)) := ConeBound.pw_anti K O h1 h h0 hl _ _ hkj
  have hf0 : ∀ i x, O.le (K.neg (pwR K h (k + 7))) (f0 i x) ∧ O.le (f0 i x) (pwR K h (k + 7)) := fun i x => by
    have := ConeGap.activity K O h1 (pwR K h (j + 1)) (pwR K h (4 * j + 2)) (AreaLower.pw_nn K O h h0 h1 _) hx hxx 1
      _ hc.2 (ChiBound.c K (tr i x)) (ChiBound.chi_bound K O h1 (tr i x) (htr i x))
    rw [show pwR K (pwR K h (4 * j + 2)) 1 = K.mul K.one (pwR K h (4 * j + 2)) from rfl, K.one_mul, x2] at this
    exact ⟨O.le_trans _ _ _ (ChiBound.neg_le K O _ _ epsle) this.1, O.le_trans _ _ _ this.2 epsle⟩
  have hfd : ∀ i, depOn (spP L (Pn.map (vec LL)) i) (f0 i) :=
    fun i c c' hcc => by show SU2Char.dot K 1 _ (ChiBound.c K (tr i c)) = _; rw [htd i c c' hcc]
  exact GapConeK.gap_cone_k K O F H d k hd8 hd16 DH h1 h10 h hh h0 LL hLL hL Pn hnd hv p0 q0 hpq f0 Up Uq K1 Rr hfd hUp hUq
    (fun i => GapFlow.adm_dot K O H (tr i) (hta i) 1 _) hUpa hUqa hf0 hK1 hUpb hUqb hdist M hM

end WilsonGapK

#print axioms WilsonGapK.wilson_cone_j
#print axioms WilsonGapK.wilson_gap_k

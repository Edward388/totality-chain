/-
  ym/CauchyConeJ — T45, G31: CauchyCone8.cauchy_of_cone8 for cf in Cone(2^{-(4j+8)}), the cone reached after j Migdal steps
  (MigdalDecay.mk_decay): the weight is within 2^{-(16j+29)} of 1, so the uniform infinite-volume Cauchy estimate holds
  whenever k + ad + 7 ≤ 16j + 29; cauchy_flow_j for the flowed weight. Lean 4 core only, no axioms.
-/
import ym.WilsonCauchyD
import ym.SupportVec
import ym.MigdalDecay
import ym.ActivityDecay

namespace CauchyConeJ

open YMChain LinkIntegral GKS LinkFactor MaskSum Closure Factor Seeds Count Indep PosRatio Expand Approx Poly Signed
  Dup DupAlg AreaG Join Reach HaarStr HaarPoly AreaH DupH DupAlgH GapG GapH InjCount ZdLinks ZdDegree ZdDist OField Volume
  WilsonCauchy

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O) {G : Type} {L : Nat} (H : Haar K O G L)

/-- **Cone(2^{-(4j+8)}) ⇒ uniform infinite-volume Cauchy estimate** (plaquette weight 1 + Σ_{n≥1} cf_n χ_n(tr)). -/
theorem cauchy_of_coneJ (d k ad j : Nat) (hka : k + ad + 7 ≤ 16 * j + 29) (hd8 : 4 * (2 * d) ≤ 2 ^ k) (hd16 : 2 * (4 * (2 * d) + 1) ≤ 2 ^ (k + ad + 2))
    (DH : DupHaar K O H) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (LL : List Lk) (hLL : nodupL LL) (hL : LL.length = L) (Pn : List Pq) (hnd : nodupL Pn)
    (hv : ∀ p, memL p Pn → valid d p) (p0 : Pq)
    (cf : List R) (hcf : ConeBound.Bd K O (pwR K h (4 * j + 8)) 0 (K.one :: cf))
    (tr : Nat → List G → R) (Ob : List G → R) (K1 : R)
    (htd : ∀ i, depOn (spP L (Pn.map (vec LL)) i) (tr i)) (hUp : depOn ((vec LL p0).map nzb) Ob)
    (hta : ∀ i, H.adm (tr i)) (hUpa : H.adm Ob)
    (htr : ∀ i x, O.le (K.neg (K.add K.one K.one)) (tr i x) ∧ O.le (tr i x) (K.add K.one K.one))
    (hK1 : O.le K.one K1) (hUpb : ∀ x, O.le (K.neg K1) (Ob x) ∧ O.le (Ob x) K1)
    (n : Nat) (y : Nat → Nat) (q : Nat → Pq) (sh : Nat → Nat) (Ms : Nat → List Bool)
    (hMs : ∀ i, Ms (i + 1) = upd (Ms i) (y i) true)
    (hlen : ∀ i, i < n → (Ms i).length = Pn.length) (hyl : ∀ i, i < n → y i < (Ms i).length)
    (hyM : ∀ i, i < n → nthB (Ms i) (y i) = false)
    (hpq : ∀ i, i < n → disjN (vec LL p0) (vec LL (q i)))
    (hq : ∀ i, i < n → nthL (Pn.map (vec LL)) (y i) = vec LL (q i))
    (hdist : ∀ i, i < n → ¬ dcl (sh (y i) + 1) p0.1 (q i).1)
    (Kk N : Nat) (hsh : ∀ i, i < n → Kk ≤ sh (y i) ∧ sh (y i) < N)
    (plaq : Nat → Pq) (hndy : nodupL ((ShellSum.rng n).map y))
    (hshell : ∀ kk z, memL z ((ShellSum.rng n).map y) → sh z = kk → (plaq z).1.length = p0.1.length ∧
      dcl (kk + 2) p0.1 (plaq z).1 ∧ (plaq z).2.1 < (plaq z).2.2 ∧ (plaq z).2.2 < d)
    (hinj : ∀ z z', memL z ((ShellSum.rng n).map y) → memL z' ((ShellSum.rng n).map y) → plaq z = plaq z' → z = z')
    (hr1 : O.le (K.mul (pwR K h (ad + 1)) (natR K (3 ^ p0.1.length))) K.one) :
    let f0 : Nat → List G → R := fun i x => SU2Char.dot K 1 cf (ChiBound.c K (tr i x))
    let sw := F.inv (K.add K.one (pwR K h (k + ad + 7)))
    let κ := K.add K.one (pwR K h (k + ad + 4))
    let w : Nat → List G → R := fun i x => K.add sw (K.mul sw (f0 i x))
    let a : Nat → R := fun i => E K O F (ZxH K O H w (Ms i) Ob) (ZxH K O H w (Ms i) (fun _ => K.one))
    let C := K.mul h (K.mul (K.mul (K.mul (K.add K1 K1) (K.add K1 K1)) (pwR K (K.mul κ κ) (4 * (2 * d) + 4 * (2 * d))))
      (pwR K (K.add K.one (pwR K h (k + 1))) (4 * (2 * d) + 4 * (2 * d))))
    let s := d * d * 5 ^ p0.1.length
    let r := K.mul (pwR K h (ad + 1)) (natR K (3 ^ p0.1.length))
    let T := K.mul (K.mul (K.mul κ C) (natR K s)) (Geom.tail K r Kk N)
    O.le (K.neg T) (K.add (a n) (K.neg (a 0))) ∧ O.le (K.add (a n) (K.neg (a 0))) T ∧
      O.le (K.mul (K.add K.one (K.neg r)) T) (K.mul (K.mul (K.mul κ C) (natR K s)) (pwR K r Kk)) := by
  intro f0
  have hl := GapInputs.hle_one K O h1 h hh h0
  have hx : K.mul (MigdalCone.four K) (pwR K (pwR K h (4 * j + 8)) 4) = pwR K h (16 * j + 30) := by
    have e : (4 * j + 8) * 4 = (16 * j + 30) + 2 := by lib_nat
    rw [Migdal.pw_pw, e, ActivityDecay.four_h K h hh]
  have e30 : 16 * j + 30 = (16 * j + 29) + 1 := by lib_nat
  have x2 : K.add (pwR K h (16 * j + 30)) (pwR K h (16 * j + 30)) = pwR K h (16 * j + 29) := by
    rw [e30]; exact ActivityDecay.half_add K h hh _
  have hxx : O.le (K.add (pwR K h (16 * j + 30)) (pwR K h (16 * j + 30))) K.one := by
    rw [x2]; exact ConeBound.pw_anti K O h1 h h0 hl _ 0 (Nat.zero_le _)
  have epsle : O.le (pwR K h (16 * j + 29)) (pwR K h (k + ad + 7)) := ConeBound.pw_anti K O h1 h h0 hl _ _ hka
  have hf0 : ∀ i x, O.le (K.neg (pwR K h (k + ad + 7))) (f0 i x) ∧ O.le (f0 i x) (pwR K h (k + ad + 7)) := fun i x => by
    have := ConeGap.activity K O h1 (pwR K h (4 * j + 8)) (pwR K h (16 * j + 30)) (AreaLower.pw_nn K O h h0 h1 _) hx hxx 1
      _ hcf.2 (ChiBound.c K (tr i x)) (ChiBound.chi_bound K O h1 (tr i x) (htr i x))
    rw [show pwR K (pwR K h (16 * j + 30)) 1 = K.mul K.one (pwR K h (16 * j + 30)) from rfl, K.one_mul, x2] at this
    exact ⟨O.le_trans _ _ _ (ChiBound.neg_le K O _ _ epsle) this.1, O.le_trans _ _ _ this.2 epsle⟩
  have hfd : ∀ i, depOn (spP L (Pn.map (vec LL)) i) (f0 i) :=
    fun i c c' hcc => by show SU2Char.dot K 1 _ (ChiBound.c K (tr i c)) = _; rw [htd i c c' hcc]
  have hUq' : ∀ i, i < n → depOn ((vec LL (q i)).map nzb) (fun x => K.add (F.inv (K.add K.one (pwR K h (k + ad + 7))))
      (K.mul (F.inv (K.add K.one (pwR K h (k + ad + 7)))) (f0 (y i) x))) := fun i hi c c' hcc => by
    show K.add _ (K.mul _ (SU2Char.dot K 1 _ (ChiBound.c K (tr (y i) c)))) = _
    rw [SupportVec.depOn_vec L LL hL Pn (y i) (q i) (hq i hi) (tr (y i)) (htd (y i)) c c' hcc]
  exact WilsonCauchyD.wilson_cauchy_d K O F H d k ad hd8 hd16 DH h1 h10 h hh h0 LL hLL hL Pn hnd hv p0 f0 Ob K1 hfd hUp
    (fun i => GapFlow.adm_dot K O H (tr i) (hta i) 1 _) hUpa hf0 hK1 hUpb n y q sh Ms hMs hlen hyl hyM hpq hUq' hdist
    Kk N hsh plaq hndy hshell hinj hr1

/-- **Cauchy estimate for the flowed weight after j Migdal steps.** -/
theorem cauchy_flow_j (d k ad j : Nat) (hka : k + ad + 7 ≤ 16 * j + 29) (hd8 : 4 * (2 * d) ≤ 2 ^ k) (hd16 : 2 * (4 * (2 * d) + 1) ≤ 2 ^ (k + ad + 2))
    (DH : DupHaar K O H) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (LL : List Lk) (hLL : nodupL LL) (hL : LL.length = L) (Pn : List Pq) (hnd : nodupL Pn)
    (hv : ∀ p, memL p Pn → valid d p) (p0 : Pq)
    (a0 : List R) (ha0 : ConeBound.Bd K O (pwR K h 8) 0 (K.one :: a0)) (Lm : Nat)
    (tr : Nat → List G → R) (Ob : List G → R) (K1 : R)
    (htd : ∀ i, depOn (spP L (Pn.map (vec LL)) i) (tr i)) (hUp : depOn ((vec LL p0).map nzb) Ob)
    (hta : ∀ i, H.adm (tr i)) (hUpa : H.adm Ob)
    (htr : ∀ i x, O.le (K.neg (K.add K.one K.one)) (tr i x) ∧ O.le (tr i x) (K.add K.one K.one))
    (hK1 : O.le K.one K1) (hUpb : ∀ x, O.le (K.neg K1) (Ob x) ∧ O.le (Ob x) K1)
    (n : Nat) (y : Nat → Nat) (q : Nat → Pq) (sh : Nat → Nat) (Ms : Nat → List Bool)
    (hMs : ∀ i, Ms (i + 1) = upd (Ms i) (y i) true)
    (hlen : ∀ i, i < n → (Ms i).length = Pn.length) (hyl : ∀ i, i < n → y i < (Ms i).length)
    (hyM : ∀ i, i < n → nthB (Ms i) (y i) = false)
    (hpq : ∀ i, i < n → disjN (vec LL p0) (vec LL (q i)))
    (hq : ∀ i, i < n → nthL (Pn.map (vec LL)) (y i) = vec LL (q i))
    (hdist : ∀ i, i < n → ¬ dcl (sh (y i) + 1) p0.1 (q i).1)
    (Kk N : Nat) (hsh : ∀ i, i < n → Kk ≤ sh (y i) ∧ sh (y i) < N)
    (plaq : Nat → Pq) (hndy : nodupL ((ShellSum.rng n).map y))
    (hshell : ∀ kk z, memL z ((ShellSum.rng n).map y) → sh z = kk → (plaq z).1.length = p0.1.length ∧
      dcl (kk + 2) p0.1 (plaq z).1 ∧ (plaq z).2.1 < (plaq z).2.2 ∧ (plaq z).2.2 < d)
    (hinj : ∀ z z', memL z ((ShellSum.rng n).map y) → memL z' ((ShellSum.rng n).map y) → plaq z = plaq z' → z = z')
    (hr1 : O.le (K.mul (pwR K h (ad + 1)) (natR K (3 ^ p0.1.length))) K.one) :
    let f0 : Nat → List G → R := fun i x => SU2Char.dot K 1 (MigdalCone.mkIt K O F Lm a0 j) (ChiBound.c K (tr i x))
    let sw := F.inv (K.add K.one (pwR K h (k + ad + 7)))
    let κ := K.add K.one (pwR K h (k + ad + 4))
    let w : Nat → List G → R := fun i x => K.add sw (K.mul sw (f0 i x))
    let a : Nat → R := fun i => E K O F (ZxH K O H w (Ms i) Ob) (ZxH K O H w (Ms i) (fun _ => K.one))
    let C := K.mul h (K.mul (K.mul (K.mul (K.add K1 K1) (K.add K1 K1)) (pwR K (K.mul κ κ) (4 * (2 * d) + 4 * (2 * d))))
      (pwR K (K.add K.one (pwR K h (k + 1))) (4 * (2 * d) + 4 * (2 * d))))
    let s := d * d * 5 ^ p0.1.length
    let r := K.mul (pwR K h (ad + 1)) (natR K (3 ^ p0.1.length))
    let T := K.mul (K.mul (K.mul κ C) (natR K s)) (Geom.tail K r Kk N)
    O.le (K.neg T) (K.add (a n) (K.neg (a 0))) ∧ O.le (K.add (a n) (K.neg (a 0))) T ∧
      O.le (K.mul (K.add K.one (K.neg r)) T) (K.mul (K.mul (K.mul κ C) (natR K s)) (pwR K r Kk)) :=
  cauchy_of_coneJ K O F H d k ad j hka hd8 hd16 DH h1 h10 h hh h0 LL hLL hL Pn hnd hv p0 (MigdalCone.mkIt K O F Lm a0 j)
    (MigdalDecay.mk_decay K O F h1 h10 h hh h0 a0 ha0 Lm j) tr Ob K1 htd hUp hta hUpa htr hK1 hUpb n y q sh Ms hMs hlen hyl
    hyM hpq hq hdist Kk N hsh plaq hndy hshell hinj hr1

end CauchyConeJ

#print axioms CauchyConeJ.cauchy_of_coneJ
#print axioms CauchyConeJ.cauchy_flow_j

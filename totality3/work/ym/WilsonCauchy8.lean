/-
  ym/WilsonCauchy8 — T45: the truncated SU(2) Wilson weight itself at β ≤ 2⁻³² (every truncation) lies in Cone(2⁻⁸)
  (WilsonCone.wilson_cone), so CauchyCone8.cauchy_of_cone8 applies: the uniform infinite-volume Cauchy estimate on Z^d
  with decay 2^{-(a+1)} and distance-counted shells (d = 4: k = 5, a = 6). Lean 4 core only, no axioms.
-/
import ym.CauchyCone8

namespace WilsonCauchy8

open YMChain LinkIntegral GKS LinkFactor MaskSum Closure Factor Seeds Count Indep PosRatio Expand Approx Poly Signed
  Dup DupAlg AreaG Join Reach HaarStr HaarPoly AreaH DupH DupAlgH GapG GapH InjCount ZdLinks ZdDegree ZdDist OField Volume
  WilsonCauchy SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O) {G : Type} {L : Nat} (H : Haar K O G L)

theorem wilson_cauchy8 (d k ad : Nat) (hka : k + ad + 7 ≤ 29) (hd8 : 4 * (2 * d) ≤ 2 ^ k) (hd16 : 2 * (4 * (2 * d) + 1) ≤ 2 ^ (k + ad + 2))
    (DH : DupHaar K O H) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (t : R) (ht0 : O.le K.zero t) (ht : O.le t (pwR K h 33)) (Kk' : Nat) :
    ∀ (LL : List Lk) (hLL : nodupL LL) (hL : LL.length = L) (Pn : List Pq) (hnd : nodupL Pn)
    (hv : ∀ p, memL p Pn → valid d p) (p0 : Pq)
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
    (hr1 : O.le (K.mul (pwR K h (ad + 1)) (natR K (3 ^ p0.1.length))) K.one),
    let f0 : Nat → List G → R := fun i x => SU2Char.dot K 1 (WilsonCone.wl K O F t Kk' 11).tail (ChiBound.c K (tr i x))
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
  intro LL hLL hL Pn hnd hv p0
  have hle := GapInputs.hle_one K O h1 h hh h0
  have w := WilsonCone.wilson_cone K O F h1 h10 h t hh h0 ht0 ht Kk' 11
  have c0 := SU2CharExp.c0_ge_one K O F h1 h10 t ht0 Kk'
  have hd1 : WilsonCone.wl K O F t Kk' 11 = K.one :: (WilsonCone.wl K O F t Kk' 11).tail := by
    show K.mul (SU2CharExp.cS K O F t 0 (Kk' + 1)) (F.inv (SU2CharExp.cS K O F t 0 (Kk' + 1))) :: _ = _
    rw [F.mul_inv _ (MigdalStrong.ne_of_one_le K O h1 h10 _ c0)]; rfl
  rw [hd1] at w
  exact CauchyCone8.cauchy_of_cone8 K O F H d k ad hka hd8 hd16 DH h1 h10 h hh h0 LL hLL hL Pn hnd hv p0 _ w

end WilsonCauchy8

#print axioms WilsonCauchy8.wilson_cauchy8

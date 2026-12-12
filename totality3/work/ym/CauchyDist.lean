/-
  ym/CauchyDist — T45, G19b: CauchyCone8.cauchy_of_cone8 with the shell index sh(y) := dist(p₀, y) − 2 (LinfDist):
  the shell and distance hypotheses become automatic; what remains is that every added plaquette lies at distance in
  [Kk + 2, N + 2), is a valid plaquette of Z^d, and the indexing is consistent and injective. Lean 4 core only, no axioms.
-/
import ym.CauchyCone8
import ym.LinfDist

namespace CauchyDist

open YMChain LinkIntegral GKS LinkFactor MaskSum Closure Factor Seeds Count Indep PosRatio Expand Approx Poly Signed
  Dup DupAlg AreaG Join Reach HaarStr HaarPoly AreaH DupH DupAlgH GapG GapH InjCount ZdLinks ZdDegree ZdDist OField Volume
  WilsonCauchy SU2Char CauchyCone8

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O) {G : Type} {L : Nat} (H : Haar K O G L)

/-- **Cone(2⁻⁸) ⇒ uniform infinite-volume Cauchy estimate, shells = distance.** -/
theorem cauchy_cone8_dist (d k ad : Nat) (hka : k + ad + 7 ≤ 29) (hd8 : 4 * (2 * d) ≤ 2 ^ k) (hd16 : 2 * (4 * (2 * d) + 1) ≤ 2 ^ (k + ad + 2))
    (DH : DupHaar K O H) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (LL : List Lk) (hLL : nodupL LL) (hL : LL.length = L) (Pn : List Pq) (hnd : nodupL Pn)
    (hv : ∀ p, memL p Pn → valid d p) (p0 : Pq)
    (cf : List R) (hcf : ConeBound.Bd K O (pwR K h 8) 0 (K.one :: cf))
    (tr : Nat → List G → R) (Ob : List G → R) (K1 : R)
    (htd : ∀ i, depOn (spP L (Pn.map (vec LL)) i) (tr i)) (hUp : depOn ((vec LL p0).map nzb) Ob)
    (hta : ∀ i, H.adm (tr i)) (hUpa : H.adm Ob)
    (htr : ∀ i x, O.le (K.neg (K.add K.one K.one)) (tr i x) ∧ O.le (tr i x) (K.add K.one K.one))
    (hK1 : O.le K.one K1) (hUpb : ∀ x, O.le (K.neg K1) (Ob x) ∧ O.le (Ob x) K1)
    (n : Nat) (y : Nat → Nat) (q : Nat → Pq) (Ms : Nat → List Bool)
    (hMs : ∀ i, Ms (i + 1) = upd (Ms i) (y i) true)
    (hlen : ∀ i, i < n → (Ms i).length = Pn.length) (hyl : ∀ i, i < n → y i < (Ms i).length)
    (hyM : ∀ i, i < n → nthB (Ms i) (y i) = false)
    (hpq : ∀ i, i < n → disjN (vec LL p0) (vec LL (q i)))
    (hq : ∀ i, i < n → nthL (Pn.map (vec LL)) (y i) = vec LL (q i))
    (Kk N : Nat) (hfar : ∀ i, i < n → Kk + 2 ≤ LinfDist.dist p0.1 (q i).1 ∧ LinfDist.dist p0.1 (q i).1 < N + 2)
    (plaq : Nat → Pq) (hndy : nodupL ((ShellSum.rng n).map y))
    (hplaq : ∀ i, i < n → plaq (y i) = q i)
    (hvalid : ∀ z, memL z ((ShellSum.rng n).map y) → (plaq z).1.length = p0.1.length ∧ (plaq z).2.1 < (plaq z).2.2 ∧ (plaq z).2.2 < d)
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
  let sh : Nat → Nat := fun z => LinfDist.dist p0.1 (plaq z).1 - 2
  have hD : ∀ i, i < n → LinfDist.dist p0.1 (q i).1 = sh (y i) + 2 := fun i hi => by
    show _ = LinfDist.dist p0.1 (plaq (y i)).1 - 2 + 2
    rw [hplaq i hi, LibNatSub.sub_add (Nat.le_trans (Nat.le_add_left 2 Kk) (hfar i hi).1)]
  have hdist : ∀ i, i < n → ¬ dcl (sh (y i) + 1) p0.1 (q i).1 := fun i hi =>
    (LinfDist.shell_of_dist p0.1 (q i).1 (sh (y i)) (hD i hi)).2
  have hsh : ∀ i, i < n → Kk ≤ sh (y i) ∧ sh (y i) < N := fun i hi => by
    have e := hD i hi
    have f := hfar i hi
    rw [e] at f
    exact ⟨LinfDist.le_cancel_r _ _ 2 f.1, Nat.lt_of_add_lt_add_right f.2⟩
  have hshell : ∀ kk z, memL z ((ShellSum.rng n).map y) → sh z = kk → (plaq z).1.length = p0.1.length ∧
      dcl (kk + 2) p0.1 (plaq z).1 ∧ (plaq z).2.1 < (plaq z).2.2 ∧ (plaq z).2.2 < d := fun kk z hz e => by
    obtain ⟨l1, v1, v2⟩ := hvalid z hz
    refine ⟨l1, ?_, v1, v2⟩
    have hz2 : 2 ≤ LinfDist.dist p0.1 (plaq z).1 := by
      obtain ⟨i, hi, ei⟩ := HaarFin.memL_map' y z (ShellSum.rng n) hz
      have := (hfar i (ShellSum.mem_rng n i hi)).1
      rw [← hplaq i (ShellSum.mem_rng n i hi), ← ei] at this
      exact Nat.le_trans (Nat.le_add_left 2 Kk) this
    have : LinfDist.dist p0.1 (plaq z).1 = kk + 2 := by
      rw [← e]; show _ = LinfDist.dist p0.1 (plaq z).1 - 2 + 2; rw [LibNatSub.sub_add hz2]
    rw [← this]; exact LinfDist.dcl_dist _ _
  exact cauchy_of_cone8 K O F H d k ad hka hd8 hd16 DH h1 h10 h hh h0 LL hLL hL Pn hnd hv p0 cf hcf tr Ob K1 htd hUp hta hUpa htr
    hK1 hUpb n y q sh Ms hMs hlen hyl hyM hpq hq hdist Kk N hsh plaq hndy hshell hinj hr1

end CauchyDist

#print axioms CauchyDist.cauchy_cone8_dist

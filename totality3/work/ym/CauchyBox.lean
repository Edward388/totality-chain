/-
  ym/CauchyBox — T45, G19c: CauchyDist.cauchy_cone8_dist with the volumes and indexing built from VolOrder: plaquettes
  nthP Pn z, volumes Ms M0 y (switch on y 0, y 1, …). Remaining hypotheses: the start mask M0 has the added indices
  switched off, y is injective on [0, n) and in range, the added plaquettes are at distance in [K + 2, N + 2) from p₀
  (link-disjointness from p₀ follows: FarDisj). Lean 4 core only, no axioms.
-/
import ym.CauchyDist
import ym.VolOrder
import ym.FarDisj

namespace CauchyBox

open YMChain LinkIntegral GKS LinkFactor MaskSum Closure Factor Seeds Count Indep PosRatio Expand Approx Poly Signed
  Dup DupAlg AreaG Join Reach HaarStr HaarPoly AreaH DupH DupAlgH GapG GapH InjCount ZdLinks ZdDegree ZdDist OField Volume
  WilsonCauchy SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O) {G : Type} {L : Nat} (H : Haar K O G L)

/-- **Cone(2⁻⁸) ⇒ uniform infinite-volume Cauchy estimate along any injective filling order of the far plaquettes.** -/
theorem cauchy_box (d k ad : Nat) (hka : k + ad + 7 ≤ 29) (hd8 : 4 * (2 * d) ≤ 2 ^ k) (hd16 : 2 * (4 * (2 * d) + 1) ≤ 2 ^ (k + ad + 2))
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
    (hp0 : p0.1.length = d)
    (n : Nat) (y : Nat → Nat) (M0 : List Bool) (hM0 : M0.length = Pn.length)
    (hyl : ∀ j, y j < Pn.length) (hoff : ∀ i, i < n → nthB M0 (y i) = false)
    (hyinj : ∀ i j, i < n → j < n → y i = y j → i = j)
    (Kk N : Nat) (hfar : ∀ i, i < n → Kk + 2 ≤ LinfDist.dist p0.1 (VolOrder.nthP Pn (y i)).1 ∧
      LinfDist.dist p0.1 (VolOrder.nthP Pn (y i)).1 < N + 2)
    (hr1 : O.le (K.mul (pwR K h (ad + 1)) (natR K (3 ^ p0.1.length))) K.one) :
    let f0 : Nat → List G → R := fun i x => SU2Char.dot K 1 cf (ChiBound.c K (tr i x))
    let sw := F.inv (K.add K.one (pwR K h (k + ad + 7)))
    let κ := K.add K.one (pwR K h (k + ad + 4))
    let w : Nat → List G → R := fun i x => K.add sw (K.mul sw (f0 i x))
    let a : Nat → R := fun i => E K O F (ZxH K O H w (VolOrder.Ms M0 y i) Ob) (ZxH K O H w (VolOrder.Ms M0 y i) (fun _ => K.one))
    let C := K.mul h (K.mul (K.mul (K.mul (K.add K1 K1) (K.add K1 K1)) (pwR K (K.mul κ κ) (4 * (2 * d) + 4 * (2 * d))))
      (pwR K (K.add K.one (pwR K h (k + 1))) (4 * (2 * d) + 4 * (2 * d))))
    let s := d * d * 5 ^ p0.1.length
    let r := K.mul (pwR K h (ad + 1)) (natR K (3 ^ p0.1.length))
    let T := K.mul (K.mul (K.mul κ C) (natR K s)) (Geom.tail K r Kk N)
    O.le (K.neg T) (K.add (a n) (K.neg (a 0))) ∧ O.le (K.add (a n) (K.neg (a 0))) T ∧
      O.le (K.mul (K.add K.one (K.neg r)) T) (K.mul (K.mul (K.mul κ C) (natR K s)) (pwR K r Kk)) := by
  intro f0
  have hy : ∀ j, y j < M0.length := fun j => by rw [hM0]; exact hyl j
  have hvalid : ∀ z, memL z ((ShellSum.rng n).map y) → (VolOrder.nthP Pn z).1.length = p0.1.length ∧
      (VolOrder.nthP Pn z).2.1 < (VolOrder.nthP Pn z).2.2 ∧ (VolOrder.nthP Pn z).2.2 < d := fun z hz => by
    obtain ⟨i, _, e⟩ := VolOrder.mem_map_rng y n z hz
    rw [e]
    obtain ⟨v1, v2, v3⟩ := hv _ (VolOrder.nthP_mem Pn (y i) (hyl i))
    exact ⟨by rw [v1, hp0], v2, v3⟩
  have hinj : ∀ z z', memL z ((ShellSum.rng n).map y) → memL z' ((ShellSum.rng n).map y) →
      VolOrder.nthP Pn z = VolOrder.nthP Pn z' → z = z' := fun z z' hz hz' e => by
    obtain ⟨i, _, ei⟩ := VolOrder.mem_map_rng y n z hz
    obtain ⟨j, _, ej⟩ := VolOrder.mem_map_rng y n z' hz'
    rw [ei, ej] at e ⊢
    exact VolOrder.nthP_inj Pn hnd (y i) (y j) (hyl i) (hyl j) e
  exact CauchyDist.cauchy_cone8_dist K O F H d k ad hka hd8 hd16 DH h1 h10 h hh h0 LL hLL hL Pn hnd hv p0 cf hcf tr Ob K1
    htd hUp hta hUpa htr hK1 hUpb n y (fun i => VolOrder.nthP Pn (y i)) (VolOrder.Ms M0 y) (fun _ => rfl)
    (fun i _ => by rw [VolOrder.Ms_len, hM0]) (fun i _ => by rw [VolOrder.Ms_len]; exact hy i)
    (VolOrder.Ms_off M0 y hy n hoff hyinj)
    (fun i hi => FarDisj.far_disj LL p0 _ (Nat.le_trans (Nat.le_add_left 2 Kk) (hfar i hi).1)) (fun i _ => VolOrder.nthL_vec LL Pn (y i) (hyl i)) Kk N hfar
    (VolOrder.nthP Pn) (VolOrder.nodup_map_rng y n hyinj) (fun _ _ => rfl) hvalid hinj hr1

end CauchyBox

#print axioms CauchyBox.cauchy_box

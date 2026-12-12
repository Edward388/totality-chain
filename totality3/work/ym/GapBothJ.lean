/-
  ym/GapBothJ — T45, G32: Cauchy estimate and clustering for the SAME weight after j Migdal steps (Both), from
  Cone(2^{-(4j+8)}) (both_of_coneJ), and on Z⁴ for the flow started in Cone(2⁻⁸) with k = 5 and clustering exponent
  ad = 6 + 16j (both_flow_d4_j): every numeric side condition discharged, the decay rate 2^{-(7+16j)} improving with j.
  Lean 4 core only, no axioms.
-/
import ym.GapConeJ
import ym.CauchyConeJ

set_option linter.unusedVariables false

namespace GapBothJ

open YMChain LinkIntegral GKS LinkFactor MaskSum Closure Factor Seeds Count Indep PosRatio Expand Approx Poly Signed
  Dup DupAlg AreaG Join Reach HaarStr HaarPoly AreaH DupH DupAlgH GapG GapH InjCount ZdLinks ZdDegree ZdDist OField Volume
  WilsonCauchy SU2Char

theorem pow2_le_add (a : Nat) : ∀ b, 2 ^ a ≤ 2 ^ (a + b)
  | 0 => Nat.le_refl _
  | b + 1 => by
    have e : 2 ^ (a + (b + 1)) = 2 ^ (a + b) + 2 ^ (a + b) := by
      show 2 ^ (a + b) * 2 = 2 ^ (a + b) + 2 ^ (a + b); lib_nat
    exact Nat.le_trans (pow2_le_add a b) (LibNatLe.le_of_eq_add e)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O) {G : Type} {L : Nat} (H : Haar K O G L)

/-- Cauchy estimate (abstract volume order) and finite-volume clustering for the weight built from cf. -/
@[reducible] def Both (d k ad : Nat) (h : R) (cf : List R) : Prop :=
    (∀ (LL : List Lk) (hLL : nodupL LL) (hL : LL.length = L) (Pn : List Pq) (hnd : nodupL Pn)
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
      O.le (K.mul (K.add K.one (K.neg r)) T) (K.mul (K.mul (K.mul κ C) (natR K s)) (pwR K r Kk)))
    ∧ (∀ (LL : List Lk) (hLL : nodupL LL) (hL : LL.length = L) (Pn : List Pq) (hnd : nodupL Pn)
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
    (M : List Bool) (hM : M.length = Pn.length),
    let f0 : Nat → List G → R := fun i x => SU2Char.dot K 1 cf (ChiBound.c K (tr i x))
    let s := F.inv (K.add K.one (pwR K h (k + ad + 7)))
    let κ := K.add K.one (pwR K h (k + ad + 4))
    let w : Nat → List G → R := fun i x => K.add s (K.mul s (f0 i x))
    let Dd := K.add (K.mul (ZxH K O H w M (fun x => K.mul (Up x) (Uq x))) (ZxH K O H w M (fun _ => K.one)))
      (K.neg (K.mul (ZxH K O H w M Up) (ZxH K O H w M Uq)))
    let sc := cnt ((Pn.map (vec LL)).map (fun r => touch r (zadd (vec LL p0) (vec LL q0))))
    let B := K.mul (K.mul (K.mul (K.add K1 K1) (K.add K1 K1)) (pwR K (K.mul κ κ) sc))
      (K.mul (pwR K (K.add K.one (pwR K h (k + ad + 1))) sc) (pwR K h Rr))
    O.le (K.neg (K.mul B (K.mul (ZxH K O H w M (fun _ => K.one)) (ZxH K O H w M (fun _ => K.one))))) (K.add Dd Dd) ∧
      O.le (K.add Dd Dd) (K.mul B (K.mul (ZxH K O H w M (fun _ => K.one)) (ZxH K O H w M (fun _ => K.one))))) 

/-- Cone(2^{-(4j+8)}) coefficients ⇒ Cauchy estimate and clustering, for k + ad + 7 ≤ 16j + 29. -/
theorem both_of_coneJ (d k ad j : Nat) (hka : k + ad + 7 ≤ 16 * j + 29) (hd8 : 4 * (2 * d) ≤ 2 ^ k)
    (hd8' : 4 * (2 * d) ≤ 2 ^ (k + ad)) (hd16 : 2 * (4 * (2 * d) + 1) ≤ 2 ^ (k + ad + 2))
    (DH : DupHaar K O H) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (cf : List R) (hcf : ConeBound.Bd K O (pwR K h (4 * j + 8)) 0 (K.one :: cf)) :
    Both K O F H d k ad h cf := by
  refine ⟨fun LL hLL hL Pn hnd hv p0 => CauchyConeJ.cauchy_of_coneJ K O F H d k ad j hka hd8 hd16 DH h1 h10 h hh h0
    LL hLL hL Pn hnd hv p0 _ hcf, ?_⟩
  intro LL hLL hL Pn hnd hv p0 q0 hpq
  exact GapConeJ.gap_of_coneJ K O F H d k ad j hka hd8' hd16 DH h1 h10 h hh h0 LL hLL hL Pn hnd hv p0 q0 hpq cf hcf

/-- **Z⁴, after j Migdal steps from Cone(2⁻⁸): Cauchy estimate and clustering with exponent ad = 6 + 16j.** -/
theorem both_flow_d4_j (DH : DupHaar K O H) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (a0 : List R) (ha0 : ConeBound.Bd K O (pwR K h 8) 0 (K.one :: a0)) (Lm j : Nat) :
    Both K O F H 4 5 (6 + 16 * j) h (MigdalCone.mkIt K O F Lm a0 j) := by
  have hka : 5 + (6 + 16 * j) + 7 ≤ 16 * j + 29 := by lib_nat_le
  have hd8' : 4 * (2 * 4) ≤ 2 ^ (5 + (6 + 16 * j)) :=
    Nat.le_trans (by decide) (pow2_le_add 5 (6 + 16 * j))
  have e : 5 + (6 + 16 * j) + 2 = 7 + (6 + 16 * j) := by lib_nat
  have hd16 : 2 * (4 * (2 * 4) + 1) ≤ 2 ^ (5 + (6 + 16 * j) + 2) := by
    rw [e]; exact Nat.le_trans (by decide) (pow2_le_add 7 (6 + 16 * j))
  exact both_of_coneJ K O F H 4 5 (6 + 16 * j) j hka (by decide) hd8' hd16 DH h1 h10 h hh h0 _
    (MigdalDecay.mk_decay K O F h1 h10 h hh h0 a0 ha0 Lm j)

end GapBothJ

#print axioms GapBothJ.pow2_le_add
#print axioms GapBothJ.both_of_coneJ
#print axioms GapBothJ.both_flow_d4_j

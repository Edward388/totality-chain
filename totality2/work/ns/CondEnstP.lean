/-
  ns/CondEnstP.lean — T37 (goal G859c2-s6d, piece b): the conditional enstrophy bound of the Galerkin scheme with a
  projected force (Σ|N_t|² ≤ Σ|Nl(u_t, u_t)|², as in ns/TriProj), uniform in the truncation, over an ordered field.
  With c = 4ν³ (written (ν²+ν²)(1+1)ν), K₀ = 4ν³Z₀ + 2hν⁴A₀ and b_t = 2h·C·Z_t² (C = TriClose.Cf ι):
    hyp_sum      c·Z_n ≤ K₀ + Σ_{t<n} b_t Z_t                       (TriProj.tri_zP, dropping the dissipation sum)
    cond_enstP   2·Σ_{t<n} 2hC·Z_t² ≤ c  ⇒  c·Z_n ≤ 2·K₀             (SumGronwall.cond_half)
  i.e. a time-integrated budget Σ h·Z_t² ≤ ν³/(4C) bounds the enstrophy by twice its initial size, with constants
  independent of the truncation: the conditional (L²_t H¹) form of the window-start bound.

  Lean 4 core plus ns/TriProj, ns/SumGronwall.
-/
import ns.TriProj
import ns.SumGronwall

namespace CondEnstP
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ModeCount CubeCount
  ForceUniform NormCompare EnstGalerkin LatticeSum AsumCubic EnstStep EnstGlobal BadCount

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

/-- c = (ν² + ν²)(1 + 1)ν = 4ν³ -/
def cE (ν : R) : R := K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) ν
/-- K₀ = (ν² + ν²)(1 + 1)·νZ₀ + (h + h)ν⁴A₀ -/
def K0E (ν h Z0 A0 : R) : R :=
  K.add (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) (K.mul ν Z0))
    (K.mul (K.add h h) (K.mul (K.mul (K.mul ν ν) (K.mul ν ν)) A0))
/-- b_t = (h + h)·C·Z_t² -/
def bE (h C : R) (Z : Nat → R) (t : Nat) : R := K.mul (K.add h h) (K.mul C (K.mul (Z t) (Z t)))

theorem smul (a : R) (f : Nat → R) : ∀ n, K.mul a (sumN K f n) = sumN K (fun t => K.mul a (f t)) n
  | 0 => by show K.mul a K.zero = K.zero; lib_ring
  | n + 1 => by
    show K.mul a (K.add (sumN K f n) (f n)) = K.add (sumN K (fun t => K.mul a (f t)) n) (K.mul a (f n))
    rw [← smul a f n]; lib_ring

theorem sum_b (h C : R) (Z : Nat → R) : ∀ n,
    K.mul (K.add h h) (K.mul C (sumN K (fun t => K.mul (Z t) (K.mul (Z t) (Z t))) n))
      = sumN K (fun t => K.mul (bE K h C Z t) (Z t)) n
  | 0 => by show K.mul (K.add h h) (K.mul C K.zero) = K.zero; lib_ring
  | n + 1 => by
    show K.mul (K.add h h) (K.mul C (K.add (sumN K (fun t => K.mul (Z t) (K.mul (Z t) (Z t))) n)
        (K.mul (Z n) (K.mul (Z n) (Z n)))))
      = K.add (sumN K (fun t => K.mul (bE K h C Z t) (Z t)) n)
        (K.mul (K.mul (K.add h h) (K.mul C (K.mul (Z n) (Z n)))) (Z n))
    rw [← sum_b h C Z n]; lib_ring

include mul_inv h10 in
/-- **c·Z_n ≤ K₀ + Σ_{t<n} b_t Z_t** for the Galerkin run (from TriProj.tri_zP). -/
theorem hyp_sum (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι : R) (u N : Nat → I → V3 R) (M : Nat) (hM1 : 1 ≤ M)
    (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (h ν : R) (hh : O.nn h) (hν : O.nn ν)
    (hs : ∀ t r, Step K h ν (wt K kz r) (u (t + 1) r) (u t r) (N t r))
    (hP : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)) l)) (n : Nat) :
    Le K O.toCone (K.mul (cE K ν) (TriSum.Zf K l (wt K kz) u n))
      (SumGronwall.Rs K (K0E K ν h (TriSum.Zf K l (wt K kz) u 0) (TriSum.Af K l (wt K kz) u 0))
        (bE K h (TriClose.Cf K ι) (TriSum.Zf K l (wt K kz) u)) (TriSum.Zf K l (wt K kz) u) n) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hA : ∀ s, O.nn (TriSum.Af K l (wt K kz) u s) := fun s =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_mul _ _ (hw r) (hw r)) (dot3_nn K O.toCone (u s r))) l
  have z := TriProj.tri_zP K O inv mul_inv h10 l kz hd h1 ι u N M hM1 hM h ν hh hν hs hP n
  have hS : O.nn (K.mul (K.add h h) (K.mul (K.mul (K.mul ν ν) (K.mul ν ν))
      (sumN K (fun t => TriSum.Af K l (wt K kz) u (t + 1)) n))) :=
    O.nn_mul _ _ (O.nn_add _ _ hh hh) (O.nn_mul _ _ (O.nn_sq _) (AsumZb.sum_nn K O _ (fun s => hA (s + 1)) n))
  have d : Le K O.toCone (K.mul (cE K ν) (TriSum.Zf K l (wt K kz) u n))
      (K.add (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) (K.mul ν (TriSum.Zf K l (wt K kz) u n)))
        (K.mul (K.add h h) (K.mul (K.mul (K.mul ν ν) (K.mul ν ν))
          (sumN K (fun t => TriSum.Af K l (wt K kz) u (t + 1)) n)))) :=
    ⟨_, hS, by show K.add (K.mul (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) ν) _) _ = _; lib_ring⟩
  exact le_trans' K O.toCone _ _ _ d (le_trans' K O.toCone _ _ _ z (SumGronwall.le_eq K O _ _
    (congrArg (K.add (K0E K ν h (TriSum.Zf K l (wt K kz) u 0) (TriSum.Af K l (wt K kz) u 0)))
      (sum_b K h (TriClose.Cf K ι) (TriSum.Zf K l (wt K kz) u) n))))

include mul_inv h10 in
/-- **Conditional enstrophy bound**: 2·Σ_{t<n} (h + h)C·Z_t² ≤ 4ν³ ⇒ 4ν³·Z_n ≤ 2·K₀, uniform in the truncation. -/
theorem cond_enstP (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι : R) (u N : Nat → I → V3 R) (M : Nat) (hM1 : 1 ≤ M)
    (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (h ν : R) (hh : O.nn h) (hν : O.nn ν)
    (hs : ∀ t r, Step K h ν (wt K kz r) (u (t + 1) r) (u t r) (N t r))
    (hP : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)) l))
    (hc0 : cE K ν ≠ K.zero) (n : Nat)
    (hB : Le K O.toCone
      (K.add (sumN K (bE K h (TriClose.Cf K ι) (TriSum.Zf K l (wt K kz) u)) n)
        (sumN K (bE K h (TriClose.Cf K ι) (TriSum.Zf K l (wt K kz) u)) n))
      (cE K ν)) :
    Le K O.toCone (K.mul (cE K ν) (TriSum.Zf K l (wt K kz) u n))
      (K.add (K0E K ν h (TriSum.Zf K l (wt K kz) u 0) (TriSum.Af K l (wt K kz) u 0))
        (K0E K ν h (TriSum.Zf K l (wt K kz) u 0) (TriSum.Af K l (wt K kz) u 0))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hZ : ∀ s, O.nn (TriSum.Zf K l (wt K kz) u s) := fun s =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone (u s r))) l
  have hA : ∀ s, O.nn (TriSum.Af K l (wt K kz) u s) := fun s =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_mul _ _ (hw r) (hw r)) (dot3_nn K O.toCone (u s r))) l
  have h2 : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have hm : O.nn (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) :=
    O.nn_mul _ _ (O.nn_add _ _ (O.nn_sq ν) (O.nn_sq ν)) h2
  have hc : O.nn (cE K ν) := O.nn_mul _ _ hm hν
  have hK : O.nn (K0E K ν h (TriSum.Zf K l (wt K kz) u 0) (TriSum.Af K l (wt K kz) u 0)) :=
    O.nn_add _ _ (O.nn_mul _ _ hm (O.nn_mul _ _ hν (hZ 0)))
      (O.nn_mul _ _ (O.nn_add _ _ hh hh) (O.nn_mul _ _ (O.nn_sq _) (hA 0)))
  have hb : ∀ t, O.nn (bE K h (TriClose.Cf K ι) (TriSum.Zf K l (wt K kz) u) t) := fun t =>
    O.nn_mul _ _ (O.nn_add _ _ hh hh) (O.nn_mul _ _ (TriClose.cf_nn K O ι) (O.nn_sq _))
  exact SumGronwall.cond_half K O (cE K ν) _ _ _ hc hc0 h10 hK hb
    (hyp_sum K O inv mul_inv h10 l kz hd h1 ι u N M hM1 hM h ν hh hν hs hP) n (hZ n) hB

end Gen
end CondEnstP

#print axioms CondEnstP.smul
#print axioms CondEnstP.sum_b
#print axioms CondEnstP.hyp_sum
#print axioms CondEnstP.cond_enstP

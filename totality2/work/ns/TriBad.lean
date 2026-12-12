/-
  ns/TriBad.lean — T37 (goals G859c2-s4d, s4e): two exact consequences of the enstrophy sum of one projected run
  (ns/TriJoint.zsum_of_global, B = E_0 + β·Z_0), uniform in the truncation, over an ordered field:
    sum_cmul     Σ c·f_t = c·Σ f_t
    sum_congr    Σ f = Σ g from f t = g t (by hand, no funext)
    step_bound   hν·Z_{t+1} ≤ B for every t (one term of the sum; h-dependent)
    bad_count    for weights χ_t ≥ 0 with χ_t·Y ≤ Z_{t+1} (e.g. χ the indicator of the times with Z_{t+1} ≥ Y):
                 hν·Y·Σ_{t<n} χ_t ≤ B — the number of bad times is at most B/(hνY) (Chebyshev).
  Lean 4 core plus ns/TriJoint.
-/
import ns.TriJoint

namespace TriBad
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ModeCount CubeCount
  ForceUniform NormCompare EnstGalerkin LatticeSum AsumCubic EnstStep EnstGlobal BadCount

section Ring
variable {R : Type} (K : CRing R)

/-- **Σ c·f_t = c·Σ f_t.** -/
theorem sum_cmul (c : R) (f : Nat → R) : ∀ n, sumN K (fun t => K.mul c (f t)) n = K.mul c (sumN K f n)
  | 0 => by show K.zero = K.mul c K.zero; lib_ring
  | n + 1 => by
    show K.add (sumN K (fun t => K.mul c (f t)) n) (K.mul c (f n)) = K.mul c (K.add (sumN K f n) (f n))
    rw [sum_cmul c f n]; lib_ring

/-- **Σ f = Σ g when f t = g t for every t (by hand, no funext).** -/
theorem sum_congr (f g : Nat → R) (h : ∀ t, f t = g t) : ∀ n, sumN K f n = sumN K g n
  | 0 => rfl
  | n + 1 => by
    show K.add (sumN K f n) (f n) = K.add (sumN K g n) (g n)
    rw [sum_congr f g h n, h n]

end Ring

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **One step: hν·Z_{t+1} ≤ E_0 + β·Z_0.** -/
theorem step_bound (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν Es : R) (hh : O.nn h) (hν : O.nn ν) (hEs : O.nn Es) (a N : Nat → I → V3 R)
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (N t r))
    (hneut : ∀ t, lsum K (fun r => dot3 K (N t r) (a t r)) l = K.zero)
    (hP : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)) l))
    (hcfl : Le K O.toCone (CFLGlobal.beta K M ι h ν Es) (K.mul h ν))
    (h0 : Le K O.toCone (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
      (K.mul (CFLGlobal.beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l))) Es)
    (t : Nat) :
    Le K O.toCone (K.mul (K.mul h ν) (TriSum.Zf K l (wt K kz) a (t + 1))) (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
        (K.mul (CFLGlobal.beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l))) := by
  have g := TriJoint.zsum_of_global K O inv mul_inv h10 l kz hd h1 M hM ι h ν Es hh hν hEs a N hs hneut hP hcfl h0 (t + 1)
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hS : O.nn (sumN K (fun s => TriSum.Zf K l (wt K kz) a (s + 1)) t) :=
    AsumZb.sum_nn K O _ (fun s => lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone _)) l) t
  exact le_trans' K O.toCone _ _ _
    ⟨K.mul (K.mul h ν) (sumN K (fun s => TriSum.Zf K l (wt K kz) a (s + 1)) t), O.nn_mul _ _ (O.nn_mul _ _ hh hν) hS,
     by show K.add (K.mul (K.mul h ν) (TriSum.Zf K l (wt K kz) a (t + 1))) (K.mul (K.mul h ν) (sumN K (fun s => TriSum.Zf K l (wt K kz) a (s + 1)) t)) =
          K.mul (K.mul h ν) (K.add (sumN K (fun s => TriSum.Zf K l (wt K kz) a (s + 1)) t) (TriSum.Zf K l (wt K kz) a (t + 1)))
        lib_ring⟩ g

include mul_inv h10 in
/-- **Bad times (Chebyshev): hν·Y·Σ χ_t ≤ E_0 + β·Z_0 when χ_t ≥ 0 and χ_t·Y ≤ Z_{t+1}.** -/
theorem bad_count (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν Es : R) (hh : O.nn h) (hν : O.nn ν) (hEs : O.nn Es) (a N : Nat → I → V3 R)
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (N t r))
    (hneut : ∀ t, lsum K (fun r => dot3 K (N t r) (a t r)) l = K.zero)
    (hP : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)) l))
    (hcfl : Le K O.toCone (CFLGlobal.beta K M ι h ν Es) (K.mul h ν))
    (h0 : Le K O.toCone (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
      (K.mul (CFLGlobal.beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l))) Es)
    (Y : R) (χ : Nat → R) (hχ : ∀ t, Le K O.toCone (K.mul (χ t) Y) (TriSum.Zf K l (wt K kz) a (t + 1))) (n : Nat) :
    Le K O.toCone (K.mul (K.mul (K.mul h ν) Y) (sumN K χ n)) (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
        (K.mul (CFLGlobal.beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l))) := by
  have g := TriJoint.zsum_of_global K O inv mul_inv h10 l kz hd h1 M hM ι h ν Es hh hν hEs a N hs hneut hP hcfl h0 n
  have hm := DyadicLarge.sum_le K O.toCone (fun t => K.mul (K.mul h ν) (K.mul (χ t) Y))
    (fun t => K.mul (K.mul h ν) (TriSum.Zf K l (wt K kz) a (t + 1)))
    (fun t => le_mul_nn K O.toCone _ _ _ (O.nn_mul _ _ hh hν) (hχ t)) n
  rw [sum_cmul K (K.mul h ν) (fun t => K.mul (χ t) Y) n, sum_cmul K (K.mul h ν) (fun t => TriSum.Zf K l (wt K kz) a (t + 1)) n] at hm
  have e : sumN K (fun t => K.mul (χ t) Y) n = K.mul Y (sumN K χ n) := by
    rw [← sum_cmul K Y χ n]
    exact sum_congr K _ _ (fun t => by show K.mul (χ t) Y = K.mul Y (χ t); lib_ring) n
  rw [e] at hm
  exact le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ (by lib_ring)) (le_trans' K O.toCone _ _ _ hm g)

end Gen

end TriBad

#print axioms TriBad.sum_cmul
#print axioms TriBad.sum_congr
#print axioms TriBad.step_bound
#print axioms TriBad.bad_count

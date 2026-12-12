/-
  ns/TruncCauchyP.lean — T37 (goal G859c2-s3z-4): ns/TruncCauchy for the projected scheme. The force at mode r is
  Pm r applied to the triad force, with Pm r additive, compatible with differences and nonexpansive
  (|Pm r x|² ≤ |x|²; the Leray projection on each Fourier mode). A runs on l, B on l_N = l.filter (|k|_∞ ≤ R); then
    trunc_cauchy_P   ν^T · Q_d(T) ≤ (ν + hα)^T · (Q_d(0) + T·h·S),   d = A|_N − B,
  with the same coefficients as trunc_cauchy (ns/RestrStepP for the restricted step).
  Lean 4 core plus ns/TruncCauchy, ns/RestrStepP.
-/
import ns.TruncCauchy
import ns.RestrStepP

namespace TruncCauchyP
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff TruncError TruncBound RestrStep GronwallSource EnstGronwall WeightSplit LatticeSum TruncCauchy

section Main
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

set_option maxRecDepth 200000 in
include mul_inv h10 in
/-- **Truncation Cauchy estimate for the projected scheme.** -/
theorem trunc_cauchy_P (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc R' t0 : Nat) (hRM : R' ≤ M)
    (ι h ν α S : R) (hh : O.nn h) (hν : O.nn ν) (hα0 : O.nn α) (hS0 : O.nn S) (A B : Nat → I → V3 R)
    (Pm : I → V3 R → V3 R) (hadd : ∀ r x y, Pm r (add3 K x y) = add3 K (Pm r x) (Pm r y))
    (hsub : ∀ r x y, Pm r (sub3 K x y) = sub3 K (Pm r x) (Pm r y))
    (hne : ∀ r x, Le K O.toCone (dot3 K (Pm r x) (Pm r x)) (dot3 K x x))
    (hA : ∀ t r, Step K h ν (wt K kz r) (A (t + 1) r) (A t r) (Pm r (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (A t) (A t) r)))
    (hB : ∀ t r, r ∈ l.filter (lowB Rc kz) → Step K h ν (wt K kz r) (B (t + 1) r) (B t r)
      (Pm r (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (B t) (B t) r)))
    (hα : ∀ t, Le K O.toCone (alph K inv kz (l.filter (lowB Rc kz)) R' ι (restr K (lowB Rc kz) (A t)) (B t)) α)
    (hβ : ∀ t, Le K O.toCone (bet K inv kz (l.filter (lowB Rc kz)) R' t0 ι (restr K (lowB Rc kz) (A t))) (K.mul ν ν))
    (hS : ∀ t, Le K O.toCone (K.mul (two' K) (EB K inv kz l Rc R' t0 ι (A t))) S) (T : Nat) :
    Le K O.toCone (K.mul (pwr K ν T)
        (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t)))
          (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t))) T))
      (K.mul (pwr K (K.add ν (K.mul h α)) T)
        (K.add (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t)))
          (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t))) 0)
          (K.mul (castN K T) (K.mul h S)))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hZn : ∀ (L : List I) (u : I → V3 R), O.nn (Zl K kz L u) := fun L u =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone _)) L
  have hAn : ∀ (L : List I) (u : I → V3 R), O.nn (Al K kz L u) := fun L u =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) L
  have n2 : O.nn (two' K) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have hiv : O.nn (iv K inv (R' + 1)) := iv_nn K O inv mul_inv h10 R'
  have nC1 : O.nn (C1' K inv R') := O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (RatModel.nn_one' K O.toCone))
    (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) hiv)
  have nC2 : O.nn (C2' K inv R' t0) := O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (O.nn_sq _))
    (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) hiv)
  have hdN := pw_filter kz (lowB Rc kz) l hd
  have hMN : ∀ p, p ∈ l.filter (lowB Rc kz) → nrm (kz p) ≤ M + 1 := fun p hp => hM p (mem_of_mem_filter (lowB Rc kz) p l hp)
  have hSn : ∀ t, O.nn (K.mul (two' K) (EB K inv kz l Rc R' t0 ι (A t))) := fun t =>
    O.nn_mul _ _ n2 (O.nn_add _ _
      (O.nn_mul _ _ n2 (O.nn_add _ _
        (O.nn_mul _ _ n2 (O.nn_mul _ _ (O.nn_sq ι) (O.nn_mul _ _ (hZn _ _) (O.nn_mul _ _ nC1 (hZn _ _)))))
        (O.nn_mul _ _ n2 (O.nn_mul _ _ (O.nn_sq ι) (O.nn_mul _ _ (hAn _ _) (O.nn_mul _ _ nC2 (hZn _ _)))))))
      (O.nn_mul _ _ n2 (O.nn_mul _ _ (O.nn_sq ι) (O.nn_mul _ _ (hAn _ _) (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 135) (hZn _ _))))))
  refine gronwall_src K O ν h α S _ _ (fun t => alph K inv kz (l.filter (lowB Rc kz)) R' ι (restr K (lowB Rc kz) (A t)) (B t))
    (fun t => bet K inv kz (l.filter (lowB Rc kz)) R' t0 ι (restr K (lowB Rc kz) (A t)))
    (fun t => K.mul (two' K) (EB K inv kz l Rc R' t0 ι (A t))) hν hh hα0 hS0 (fun t => hAn _ _)
    (fun t => O.nn_add _ _ (O.nn_mul _ _ (O.nn_mul _ _ n2 (O.nn_mul _ _ n2 n2)) (O.nn_mul _ _ (O.nn_sq ι) (O.nn_mul _ _ nC1 (hZn _ _))))
      (O.nn_mul _ _ (O.nn_mul _ _ n2 n2) (O.nn_mul _ _ (O.nn_sq ι) (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 135) (hAn _ _)))))
    hα hSn
    hS hβ (fun t => hZn _ _) ?_ T
  intro s
  have hsd : ∀ r, r ∈ l.filter (lowB Rc kz) → Step K h ν (wt K kz r)
      (dF K (restr K (lowB Rc kz) (A (s + 1))) (B (s + 1)) r) (dF K (restr K (lowB Rc kz) (A s)) (B s) r)
      (sub3 K (add3 K (Pm r (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (restr K (lowB Rc kz) (A s)) (restr K (lowB Rc kz) (A s)) r))
          (Pm r (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (A s) (A s) r)
            (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (A s) (A s) r))))
        (Pm r (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (B s) (B s) r))) := fun r hr =>
    step_sub K h ν (wt K kz r) _ _ _ _ _ _
      (RestrStepP.restr_step_P K l (lowB Rc kz) (TriadSparse.delta K kz) ι h ν (wt K kz) (kv K kz) Pm hadd A hA s r
        (mem_filter_true (lowB Rc kz) r l hr)) (hB s r hr)
  have es := enst_step_on K O.toCone (l.filter (lowB Rc kz)) h ν hh hν (wt K kz) hw _ _ _ hsd
  -- |G|² ≤ 2|X|² + 2|E|²
  have hG := lsum_le_on K O.toCone (l.filter (lowB Rc kz)) (fun r _ => le_trans' K O.toCone _ _ _
    (sq2' K O
      (sub3 K (add3 K (Pm r (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (restr K (lowB Rc kz) (A s)) (restr K (lowB Rc kz) (A s)) r)) (Pm r (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (A s) (A s) r)
            (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (A s) (A s) r))))
        (Pm r (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (B s) (B s) r)))
      (sub3 K (Pm r (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (restr K (lowB Rc kz) (A s)) (restr K (lowB Rc kz) (A s)) r)) (Pm r (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (B s) (B s) r)))
      (Pm r (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (A s) (A s) r)
            (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (A s) (A s) r)))
      (by show K.add (K.add _ _) (K.neg _) = K.add (K.add _ (K.neg _)) _; lib_ring)
      (by show K.add (K.add _ _) (K.neg _) = K.add (K.add _ (K.neg _)) _; lib_ring)
      (by show K.add (K.add _ _) (K.neg _) = K.add (K.add _ (K.neg _)) _; lib_ring))
    (le_add' K O.toCone _ _ _ _
      (le_mul_nn K O.toCone (two' K) _ _ n2 (show Le K O.toCone
        (dot3 K (sub3 K (Pm r (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (restr K (lowB Rc kz) (A s)) (restr K (lowB Rc kz) (A s)) r)) (Pm r (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (B s) (B s) r))) (sub3 K (Pm r (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (restr K (lowB Rc kz) (A s)) (restr K (lowB Rc kz) (A s)) r)) (Pm r (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (B s) (B s) r))))
        (dot3 K (sub3 K (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (restr K (lowB Rc kz) (A s)) (restr K (lowB Rc kz) (A s)) r) (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (B s) (B s) r)) (sub3 K (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (restr K (lowB Rc kz) (A s)) (restr K (lowB Rc kz) (A s)) r) (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (B s) (B s) r))) by
          rw [← hsub r]; exact hne r _))
      (le_mul_nn K O.toCone (two' K) _ _ n2 (hne r (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (A s) (A s) r)
            (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (A s) (A s) r))))))
  rw [lsum_add, lsum_mul_left, lsum_mul_left] at hG
  have fd := force_diff K O inv mul_inv h10 (l.filter (lowB Rc kz)) kz hdN h1 M hMN R' t0 hRM ι (restr K (lowB Rc kz) (A s)) (B s)
  have eb0 := lsum_filter_le K O.toCone (lowB Rc kz)
    (fun r => dot3 K (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (A s) (A s) r)
        (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (A s) (A s) r))
      (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (A s) (A s) r)
        (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (A s) (A s) r))) (fun _ => dot3_nn K O.toCone _) l
  have eb := le_trans' K O.toCone _ _ _ eb0 (err_bound K O inv mul_inv h10 l kz hd h1 M hM Rc R' t0 hRM ι (A s))
  have sum := le_add' K O.toCone _ _ _ _ (le_mul_nn K O.toCone (two' K) _ _ n2 fd) (le_mul_nn K O.toCone (two' K) _ _ n2 eb)
  have hb := le_mul_nn K O.toCone h _ _ hh (le_trans' K O.toCone _ _ _ hG sum)
  have st := le_trans' K O.toCone _ _ _ es (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) hb)
  refine le_trans' K O.toCone _ _ _ st ⟨K.zero, O.nn_zero, ?_⟩
  unfold alph bet EB two' Zl Al C1' C2'
  generalize castN K 135 = c135
  generalize castN K (cube R') = cb
  generalize iv K inv (R' + 1) = ivR
  generalize inv (castN K (t0 + 1)) = it
  generalize lsum K (fun p => K.mul (wt K kz p) (dot3 K (dF K (restr K (lowB Rc kz) (A s)) (B s) p)
    (dF K (restr K (lowB Rc kz) (A s)) (B s) p))) (List.filter (lowB Rc kz) l) = Zd
  generalize lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (dF K (restr K (lowB Rc kz) (A s)) (B s) p)
    (dF K (restr K (lowB Rc kz) (A s)) (B s) p))) (List.filter (lowB Rc kz) l) = Ad
  generalize lsum K (fun q => K.mul (wt K kz q) (dot3 K (restr K (lowB Rc kz) (A s) q) (restr K (lowB Rc kz) (A s) q)))
    (List.filter (lowB Rc kz) l) = Za
  generalize lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (B s p) (B s p))) (List.filter (lowB Rc kz) l) = AB
  generalize lsum K (fun p => K.mul (wt K kz p) (dot3 K (hiF K (lowB Rc kz) (A s) p) (hiF K (lowB Rc kz) (A s) p))) l = Zh
  generalize lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (hiF K (lowB Rc kz) (A s) p) (hiF K (lowB Rc kz) (A s) p))) l = Ah
  generalize lsum K (fun q => K.mul (wt K kz q) (dot3 K (A s q) (A s q))) l = ZA
  generalize lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (A s p) (A s p))) l = AA
  lib_ring

end Main

end TruncCauchyP

#print axioms TruncCauchyP.trunc_cauchy_P

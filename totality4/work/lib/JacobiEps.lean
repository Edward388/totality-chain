/-
  lib/JacobiEps.lean — T46 shared library (G1678): Jacobi sums of ℤ[ζ_ℓ]-valued characters are ≡ −1 modulo 1 − ζ
  (p = k m + 1 prime, ℓ = n + 2 prime ∣ p − 1, n ≥ 1; χ, λ vanish at 0 and take values ζ^e elsewhere).

    eps_tpow      ε(ζ^e) = 1
    eps_pt        ε(χ(x))·ε(λ(1 − x)) = 1 − [x = 0] − [x = 1]
    eps_J         ε(J(χ,λ)) = −1
    jacobi_eps    J(χ,λ) = −1 + (1 − ζ)·B
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.JacobiPhi
import lib.PiPrime
import lib.Frob

namespace LibJacobiEps
open DetChain LibRing LibSum LibSemi LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibMod LibEulerCrit LibLegSum LibGaussJacobi

variable (n : Nat) (hn : 1 ≤ n) {T : Type} (G : LibKumTower.FFData T) (hpG : G.p1 + 1 = n + 2)

include hn hpG in
theorem eps_tpow (e : Nat) : LibEpsHom.eps G.K n (pw (phiR n) (tt LibInt.intR n) e) = G.K.one := by
  have hh := LibEpsHom.eps_hom G.K n (hpG ▸ G.hch)
  rw [LibFrobCyc.hom_pw (phiR n) G.K _ hh]
  show pw G.K (LibQuotEval.evq LibInt.intR G.K (castZ G.K) G.K.one n (tt LibInt.intR n)) e = _
  rw [LibVandEval.evq_t LibInt.intR G.K (castZ G.K) (LibHeckeHom.castZ_hom G.K) n hn]; exact LibFermat.pw_one G.K e

variable (m : Nat) (χ l : ZN (k m) → TP Int n) (e f : ZN (k m) → Nat)
  (hχ0 : χ (znR (k m)).zero = (phiR n).zero) (hl0 : l (znR (k m)).zero = (phiR n).zero)
  (hχ : ∀ x, x ≠ (znR (k m)).zero → χ x = pw (phiR n) (tt LibInt.intR n) (e x))
  (hl : ∀ x, x ≠ (znR (k m)).zero → l x = pw (phiR n) (tt LibInt.intR n) (f x))

include hn hpG hχ0 hl0 hχ hl in
theorem eps_pt (x : ZN (k m)) :
    G.K.mul (LibEpsHom.eps G.K n (χ x)) (LibEpsHom.eps G.K n (l ((znR (k m)).add (znR (k m)).one ((znR (k m)).neg x))))
      = G.K.add G.K.one (G.K.neg (G.K.add (indK (toSemi G.K) (decide (x = (znR (k m)).zero)))
          (indK (toSemi G.K) (decide (x = (znR (k m)).one))))) := by
  have hh := LibEpsHom.eps_hom G.K n (hpG ▸ G.hch)
  let F := znR (k m)
  have h10 : F.one ≠ F.zero := LibFpData.one_ne m
  cases decZN (k m) x F.zero with
  | isTrue hx =>
    rw [hx, hχ0, hh.1, decide_eq_true rfl, decide_eq_false (fun h => h10 h.symm)]
    show _ = G.K.add G.K.one (G.K.neg (G.K.add G.K.one G.K.zero)); lib_ring
  | isFalse hx =>
    rw [hχ x hx, eps_tpow n hn G hpG, decide_eq_false hx]
    cases decZN (k m) x F.one with
    | isTrue h1 =>
      rw [h1, show F.add F.one (F.neg F.one) = F.zero by lib_ring, hl0, hh.1, decide_eq_true rfl]
      show _ = G.K.add G.K.one (G.K.neg (G.K.add G.K.zero G.K.one)); lib_ring
    | isFalse h1 =>
      have hne : F.add F.one (F.neg x) ≠ F.zero := fun h => h1 (by
        have : x = F.neg (F.add (F.add F.one (F.neg x)) (F.neg F.one)) := by lib_ring
        rw [this, h]; show F.neg (F.add F.zero (F.neg F.one)) = F.one; lib_ring)
      rw [hl _ hne, eps_tpow n hn G hpG, decide_eq_false h1]
      show _ = G.K.add G.K.one (G.K.neg (G.K.add G.K.zero G.K.zero)); lib_ring

include hn hpG hχ0 hl0 hχ hl in
/-- **ε(J) = −1.** -/
theorem eps_J (M : Nat) (hM : k m = (n + 2) * M) :
    LibEpsHom.eps G.K n (J (znR (k m)) (phiR n) (allZN m) χ l) = G.K.neg G.K.one := by
  have hh := LibEpsHom.eps_hom G.K n (hpG ▸ G.hch)
  unfold J
  rw [LibNormHom.hom_sum (phiR n) G.K _ hh]
  refine (sum_ext (toSemi G.K) _ _ (fun x => (hh.2.2.2 _ _).trans (eps_pt n hn G hpG m χ l e f hχ0 hl0 hχ hl x)) _).trans ?_
  refine (sum_add (toSemi G.K) (fun _ => G.K.one) (fun x => G.K.neg (G.K.add (indK (toSemi G.K) (decide (x = (znR (k m)).zero)))
    (indK (toSemi G.K) (decide (x = (znR (k m)).one))))) (allZN m)).trans ?_
  have s2 := (LibSum.sum_neg G.K (fun x => G.K.add (indK (toSemi G.K) (decide (x = (znR (k m)).zero)))
    (indK (toSemi G.K) (decide (x = (znR (k m)).one)))) (allZN m)).trans
    (congrArg G.K.neg ((sum_add (toSemi G.K) (fun x => indK (toSemi G.K) (decide (x = (znR (k m)).zero)))
      (fun x => indK (toSemi G.K) (decide (x = (znR (k m)).one))) (allZN m)).trans
      (congr (congrArg G.K.add (onehot_allZN m (toSemi G.K) (znR (k m)).zero)) (onehot_allZN m (toSemi G.K) (znR (k m)).one))))
  show G.K.add (sum (toSemi G.K) (fun _ => G.K.one) (allZN m)) (sum (toSemi G.K) _ (allZN m)) = _
  rw [s2, LibJacobiPhi.sum_one_len, LibJac.len_allZN]
  have hc : castN G.K (k m) = G.K.zero := by
    rw [hM, LibFrob.castN_mul, ← hpG, G.hch]; lib_ring
  show G.K.add (G.K.add G.K.one (castN G.K (k m))) _ = _
  rw [hc]
  show G.K.add (G.K.add G.K.one G.K.zero) (G.K.neg (G.K.add G.K.one G.K.one)) = _
  lib_ring

include hn hpG hχ0 hl0 hχ hl in
/-- **J ≡ −1 (mod 1 − ζ).** -/
theorem jacobi_eps (M : Nat) (hM : k m = (n + 2) * M) :
    ∃ B : TP Int n, J (znR (k m)) (phiR n) (allZN m) χ l
      = (phiR n).add ((phiR n).neg (phiR n).one) ((phiR n).mul (LibNormOneMinus.oneSubT n) B) := by
  have hh := LibEpsHom.eps_hom G.K n (hpG ▸ G.hch)
  obtain ⟨B, hB⟩ := LibEpsHom.eps_ker n hn G hpG ((phiR n).add (J (znR (k m)) (phiR n) (allZN m) χ l) (phiR n).one) (by
    rw [hh.2.2.1, eps_J n hn G hpG m χ l e f hχ0 hl0 hχ hl M hM, hh.2.1]; lib_ring)
  refine ⟨B, ?_⟩
  rw [← hB]; generalize J (znR (k m)) (phiR n) (allZN m) χ l = u; lib_ring

end LibJacobiEps

#print axioms LibJacobiEps.eps_tpow
#print axioms LibJacobiEps.eps_pt
#print axioms LibJacobiEps.eps_J
#print axioms LibJacobiEps.jacobi_eps

/-
  lang/InnerBox — T51 / G4 (b1) at all n, (sw1b′) step 3: **the inner divisor sum of lang/ConvBox picks one term**:
  for z ∈ ℤ[θ],
    ind_eq      z primary of norm d ⇒ [N z = x, z primary] = δ(x, d)
    inner_pd    z primary of norm d, d e = n, d ≥ 1, n ≥ 1 ⇒ Σ_{(x₁, x₂) ∈ dp n} [x₁x₂ = n][N z = x₁, z primary] C(x₂) = C(e)
    inner_none  z of no norm d with z primary ⇒ the inner sum is 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.RingTac
import lang.ConvBox

namespace InnerBox

open FTAChain DetChain YMChain FiniteRecChain HeckeMult11 ZMod

local notation "Z" => LibInt.intR

theorem ind_eq (z : Int × Int) (d : Nat) (hz : PD11 d z) (x : Nat) : RgBox.ind11 x z = delta Z x d := by
  unfold RgBox.ind11 delta
  by_cases h : x = d
  · rw [ite_pos' _ _ h, ite_pos' _ _ (show PD11 x z by rw [h]; exact hz)]
    rfl
  · rw [ite_neg' _ _ h, ite_neg' _ _ (fun hp : PD11 x z => h (Int.ofNat.inj (hp.1.symm.trans hz.1)))]
    rfl

theorem term (n d e : Nat) (hde : d * e = n) (hd : 1 ≤ d) (z : Int × Int) (hz : PD11 d z) (x : Nat × Nat) :
    (Z).mul (delta Z (x.1 * x.2) n) ((Z).mul (RgBox.ind11 x.1 z) (SigRC.Cn x.2))
      = (Z).mul (delta Z x (d, e)) (SigRC.Cn x.2) := by
  obtain ⟨a, b⟩ := x
  show (Z).mul (delta Z (a * b) n) ((Z).mul (RgBox.ind11 a z) (SigRC.Cn b)) = (Z).mul (delta Z (a, b) (d, e)) (SigRC.Cn b)
  rw [ind_eq z d hz a]
  by_cases ha : a = d
  · subst ha
    by_cases hb : b = e
    · subst hb
      have h1 : delta Z (a * b) n = (Z).one := ite_pos' _ _ hde
      have h2 : delta Z a a = (Z).one := ite_pos' _ _ rfl
      have h3 : delta Z (a, b) (a, b) = (Z).one := ite_pos' _ _ rfl
      rw [h1, h2, h3, (Z).one_mul, (Z).one_mul]
    · have h1 : delta Z (a * b) n = (Z).zero :=
        ite_neg' _ _ (fun h => hb (Nat.eq_of_mul_eq_mul_left hd (h.trans hde.symm)))
      have h3 : delta Z (a, b) (a, e) = (Z).zero := ite_neg' _ _ (fun h => hb (congrArg Prod.snd h))
      rw [h1, h3, DetChain.zero_mul' Z, DetChain.zero_mul' Z]
  · have h2 : delta Z a d = (Z).zero := ite_neg' _ _ ha
    have h3 : delta Z (a, b) (d, e) = (Z).zero := ite_neg' _ _ (fun h => ha (congrArg Prod.fst h))
    rw [h2, h3]
    lib_ring

theorem inner_pd (n d e : Nat) (hde : d * e = n) (hd : 1 ≤ d) (he : 1 ≤ e) (z : Int × Int) (hz : PD11 d z) :
    sumK Z (fun x => (Z).mul (delta Z (x.1 * x.2) n) ((Z).mul (RgBox.ind11 x.1 z) (SigRC.Cn x.2))) (ConvMult.dp n)
      = SigRC.Cn e := by
  have hdn : d ≤ n := by
    rw [← hde]
    exact Nat.le_trans (MultExt.le_mul e d he) (Nat.le_of_eq (nmul_comm e d))
  have hen : e ≤ n := by
    rw [← hde]
    exact MultExt.le_mul d e hd
  exact (sumK_ext Z _ _ (term n d e hde hd z hz) _).trans (ConvMult.pick_dp (fun x => SigRC.Cn x.2) (d, e) n hdn hen)

theorem inner_none (n : Nat) (z : Int × Int) (hz : ∀ d, ¬ PD11 d z) :
    sumK Z (fun x => (Z).mul (delta Z (x.1 * x.2) n) ((Z).mul (RgBox.ind11 x.1 z) (SigRC.Cn x.2))) (ConvMult.dp n)
      = (Z).zero := by
  refine Eq.trans (sumK_ext Z _ (fun _ => (Z).zero) (fun x => ?_) _) (ConvBox.sum_zero _)
  have hi : RgBox.ind11 x.1 z = (Z).zero := ite_neg' _ _ (hz x.1)
  show (Z).mul (delta Z (x.1 * x.2) n) ((Z).mul (RgBox.ind11 x.1 z) (SigRC.Cn x.2)) = (Z).zero
  rw [hi, DetChain.zero_mul' Z, DetChain.mul_zero Z]

end InnerBox

#print axioms InnerBox.ind_eq
#print axioms InnerBox.term
#print axioms InnerBox.inner_pd
#print axioms InnerBox.inner_none

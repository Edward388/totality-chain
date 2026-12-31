/-
  lib/HeckeSplit.lean — T46 shared library, cycle 828 (G806–G808): split Hecke recursion and Eisenstein form.

    hs a b k        Σ_{j≤k} a^j b^{k−j}  (= (a^·) ∗ (b^·))
    hs_rec          hs(k+2) = (a + b)·hs(k+1) − ab·hs(k)
    hecke_split     f₀ = 1, f₁ = a + b, f_{k+2} = (a + b)f_{k+1} − ab f_k ⇒ f_k = hs a b k
    split_global    f multiplicative, α, β completely multiplicative, f(p) = α(p) + β(p) for each prime P, recursion ⇒ f = α ⋆ β at n with prime factors in P
  Lean 4 core only, no axioms.
-/
import lib.HeckeSigma

namespace LibHeckeSplit
open DetChain LibRing LibSum LibNewton LibCvAlg LibPrimePow LibDirConv

variable {R : Type} (K : CRing R)

def hs (a b : R) (k : Nat) : R := cv K (pw K a) (pw K b) k

/-- One step of (a^·) ∗ (b^·): hs(k+1) = b^{k+1} + a·hs(k). -/
theorem hs_succ (a b : R) (k : Nat) : hs K a b (k + 1) = K.add (pw K b (k + 1)) (K.mul a (hs K a b k)) := by
  show K.add (K.mul K.one (pw K b (k + 1))) (cv K (fun j => pw K a (j + 1)) (pw K b) k) = _
  rw [cv_ext K k (fun j => pw K a (j + 1)) (fun j => K.mul a (pw K a j)) _ _ (fun j => by
      show K.mul (pw K a j) a = K.mul a (pw K a j); exact K.mul_comm _ _) (fun _ => rfl), cv_smul_l]
  show _ = K.add (pw K b (k + 1)) (K.mul a (cv K (pw K a) (pw K b) k))
  generalize K.mul a (cv K (pw K a) (pw K b) k) = v; generalize pw K b (k + 1) = w; lib_ring

theorem hs_rec (a b : R) (k : Nat) :
    hs K a b (k + 2) = K.add (K.mul (K.add a b) (hs K a b (k + 1))) (K.neg (K.mul (K.mul a b) (hs K a b k))) := by
  rw [hs_succ K a b (k + 1), hs_succ K a b k]
  rw [show pw K b (k + 1 + 1) = K.mul (K.mul (pw K b k) b) b from rfl, show pw K b (k + 1) = K.mul (pw K b k) b from rfl]
  generalize pw K b k = q; generalize hs K a b k = h; lib_ring

/-- **Solution of the split Hecke recursion.** -/
theorem hecke_split (a b : R) (f : Nat → R) (h0 : f 0 = K.one) (h1 : f 1 = K.add a b)
    (hr : ∀ k, f (k + 2) = K.add (K.mul (K.add a b) (f (k + 1))) (K.neg (K.mul (K.mul a b) (f k)))) :
    ∀ k, f k = hs K a b k ∧ f (k + 1) = hs K a b (k + 1)
  | 0 => ⟨h0.trans (by show K.one = K.mul K.one K.one; lib_ring), by
      rw [h1, hs_succ]; show _ = K.add (K.mul K.one b) (K.mul a (K.mul K.one K.one)); lib_ring⟩
  | k + 1 => by
    have ⟨ih0, ih1⟩ := hecke_split a b f h0 h1 hr k
    exact ⟨ih1, by rw [hr k, ih0, ih1, hs_rec]⟩

/-- **Global: f = α ⋆ β (n with prime factors in P).** -/
theorem split_global (P : Nat → Prop) (f α β : Nat → R) (hf : Mult K f) (hf1 : f 1 = K.one)
    (hα : LibDirTwist.CMult K α) (hβ : LibDirTwist.CMult K β)
    (hrec : ∀ p, Prime p → P p → f (p ^ 1) = K.add (α p) (β p) ∧
      ∀ k, f (p ^ (k + 2)) = K.add (K.mul (K.add (α p) (β p)) (f (p ^ (k + 1)))) (K.neg (K.mul (K.mul (α p) (β p)) (f (p ^ k))))) :
    ∀ n, 0 < n → (∀ q, Prime q → q ∣ n → P q) → f n = dconv K α β n := fun n hn hP =>
  LibHeckeSigma.mult_unique_P K P f _ hf (dconv_mult K α β (LibDirTwist.cmult_mult K α hα) (LibDirTwist.cmult_mult K β hβ))
    (by rw [hf1]; show K.one = sum (toSemi K) (fun d => K.mul (α d) (β (LibDivSum.cof 1 d))) (LibDivs.divs 1)
        rw [show LibDivs.divs 1 = [1] from by decide]
        show K.one = K.add (K.mul (α 1) (β (LibDivSum.cof 1 1))) K.zero
        rw [show LibDivSum.cof 1 1 = 1 from by decide, hα.1, hβ.1]; lib_ring)
    (fun p k hp hPp => by
      have ⟨hp1, hpr⟩ := hrec p hp hPp
      rw [LibDirConvPow.dconv_pow K hp,
        cv_ext K k _ (pw K (α p)) _ (pw K (β p)) (fun j => LibDirTwist.cmult_pow K α hα p j) (fun j => LibDirTwist.cmult_pow K β hβ p j)]
      exact (hecke_split K (α p) (β p) (fun j => f (p ^ j)) hf1 hp1 hpr k).1)
    n n (Nat.le_refl n) hn hP

end LibHeckeSplit

#print axioms LibHeckeSplit.hecke_split
#print axioms LibHeckeSplit.split_global

#print axioms LibHeckeSplit.hs_succ
#print axioms LibHeckeSplit.hs_rec

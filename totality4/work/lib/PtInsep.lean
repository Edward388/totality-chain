/-
  lib/PtInsep.lean — T46 shared library: in characteristic p without zero divisors (1 ≠ 0), a polynomial with
  zero derivative is a polynomial in x^p.
    gl h n          [h 0, …, h (n − 1)]
    cf_gl           coefficients of gl
    insep_of_off    a_j = 0 off multiples of p ⇒ f = g(x^p),  g = Σ a_(p i) x^i
    insep           f' = 0 ⇒ ∃ g, f = g(x^p)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtDerZero

namespace LibPtInsep
open DetChain LibRing LibPoly LibSylvRes LibResCoprime LibPolyCRing LibPolyEv LibPtComp LibPtSpread LibMod

variable {R : Type} [DecidableEq R] (K : CRing R)

/-- [h 0, …, h (n − 1)]. -/
def gl : (Nat → R) → Nat → List R
  | _, 0 => []
  | h, n + 1 => h 0 :: gl (fun i => h (i + 1)) n

omit [DecidableEq R] in
theorem cf_gl_lt : ∀ (n : Nat) (h : Nat → R) (i : Nat), i < n → cf K (gl h n) i = h i
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ + 1, _, 0, _ => rfl
  | n + 1, h, i + 1, hi => cf_gl_lt n (fun i => h (i + 1)) i (Nat.lt_of_succ_lt_succ hi)

omit [DecidableEq R] in
theorem len_gl : ∀ (n : Nat) (h : Nat → R), (gl h n).length = n
  | 0, _ => rfl
  | n + 1, h => congrArg Nat.succ (len_gl n (fun i => h (i + 1)))

theorem le_mul_succ (k q : Nat) : q ≤ (k + 1) * q :=
  Nat.le.intro (show q + k * q = (k + 1) * q by lib_nat)

/-- **Coefficients only at multiples of p ⇒ f = g(x^p).** -/
theorem insep_of_off (k : Nat) (f : Pt K)
    (hoff : ∀ i r, r < k → cf K f.1 ((k + 1) * i + r + 1) = K.zero) :
    f = compT K (pw (polyR K) (Xp K) (k + 1)) (emb K (gl (fun i => cf K f.1 ((k + 1) * i)) f.1.length)) := by
  rw [compT_pwX]
  refine (LibPtDomain.emb_self K f).symm.trans (emb_ext K _ _ (fun j => ?_))
  have hs := spec (k + 1) j
  generalize dv (k + 1) j = q at hs
  have hlt := md_lt (LibMod.pos k) j
  generalize md (k + 1) j = r at hs hlt
  rw [hs]
  cases r with
  | zero =>
    rw [show (k + 1) * q + 0 = (k + 1) * q from rfl, cf_sprd_mul]
    cases Nat.lt_or_ge q f.1.length with
    | inl hq => rw [cf_gl_lt K _ _ q hq]
    | inr hq =>
      rw [LibPtDeg.cf_ge K _ q (by rw [len_gl]; exact hq),
        LibPtDeg.cf_ge K f.1 _ (Nat.le_trans hq (le_mul_succ k q))]
  | succ r =>
    rw [show (k + 1) * q + (r + 1) = (k + 1) * q + r + 1 from rfl,
      hoff q r (Nat.lt_of_succ_lt_succ hlt), cf_sprd_off K k _ q r (Nat.lt_of_succ_lt_succ hlt)]

/-- **Inseparability:** f' = 0 ⇒ f = g(x^p) in characteristic p. -/
theorem insep (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero) (hK : NoZD K)
    (h10 : K.one ≠ K.zero) (f : Pt K) (h : LibPtDer.derT K f = (polyR K).zero) :
    ∃ g : Pt K, f = compT K (pw (polyR K) (Xp K) (k + 1)) g :=
  ⟨_, insep_of_off K k f (LibPtDerZero.der_zero_off K k hp hc hK h10 f h)⟩

end LibPtInsep

#print axioms LibPtInsep.cf_gl_lt
#print axioms LibPtInsep.len_gl
#print axioms LibPtInsep.le_mul_succ
#print axioms LibPtInsep.insep_of_off
#print axioms LibPtInsep.insep

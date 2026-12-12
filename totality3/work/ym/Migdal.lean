/-
  ym/Migdal — T45, S7: one block-spin step in character form (Migdal–Kadanoff), exact in two dimensions.

  For a polynomial class weight p (in y = tr U) the character coefficients are c_n(p) = I(p χ_n) (S2/S4, coeff_chi) and
  the normalised coefficients a_n(p) = c_n(p) / ((n+1) c_0(p)). The Migdal recursion with scale factor b in d dimensions:
      bond moving   p ↦ p^{b^{d−2}}          (product of class polynomials, powL)
      decimation    a_n ↦ a_n^{b²}
    migdal b d p n := a_n(p^{b^{d−2}})^{b²}
    migdal_2d      in d = 2 bond moving is trivial: migdal b 2 p n = a_n(p)^{b²}
    total_mul      the trivial representation: μ(w₁ ⋆ w₂) = μ(w₁) μ(w₂)
    block_exact    for the real 2 × 2 blocking of the 2D lattice (Block2D.conv glued four times), every irreducible ρ
                   with Schur value λ (μ(w ρ) = λ I) and z = μ(w) ≠ 0: after k blockings the normalised coefficient is
                   λ^{4^k} / z^{4^k} = (λ/z)^{4^k} — the Migdal recursion with b = 2 iterated k times, exactly.
  In d = 3, 4 the bond-moving step is an approximation; its coefficient inequalities are the next target (b1q).

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.InfVol4D
import ym.SU2Wilson2D

namespace Migdal

open YMChain LinkIntegral Strip2D Block2D Flow2D SU2Haar SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- powers of a class polynomial -/
def powL (p : List R) : Nat → List R
  | 0 => [K.one]
  | 1 => p
  | k + 2 => mulL K (powL p (k + 1)) p

/-- character coefficient c_n(p) = I(p χ_n) -/
def coef (p : List R) (n : Nat) : R := I K (mulL K p (chiC K n))

/-- normalised coefficient a_n = c_n / ((n+1) c_0) -/
def anorm (p : List R) (n : Nat) : R := K.mul (coef K p n) (F.inv (K.mul (cN K (n + 1)) (coef K p 0)))

/-- **The Migdal recursion** (bond moving by b^{d−2}, decimation by b²). -/
def migdal (b d : Nat) (p : List R) (n : Nat) : R := pwR K (anorm K O F (powL K p (b ^ (d - 2))) n) (b ^ 2)

/-- **In two dimensions bond moving is trivial.** -/
theorem migdal_2d (b : Nat) (p : List R) (n : Nat) : migdal K O F b 2 p n = pwR K (anorm K O F p n) (b ^ 2) := rfl

/-- iterating the 2D decimation a ↦ a⁴ -/
def iter4 (a : R) : Nat → R
  | 0 => a
  | k + 1 => pwR K (iter4 a k) 4

theorem pw_pw (a : R) (m : Nat) : ∀ n, pwR K (pwR K a m) n = pwR K a (m * n)
  | 0 => rfl
  | n + 1 => by
    show K.mul (pwR K (pwR K a m) n) (pwR K a m) = pwR K a (m * n + m)
    rw [pw_pw a m n, GKS.pwR_add]

theorem iter4_eq (a : R) : ∀ k, iter4 K a k = pwR K a (4 ^ k)
  | 0 => by show a = K.mul K.one a; rw [K.one_mul]
  | k + 1 => by show pwR K (iter4 K a k) 4 = pwR K a (4 ^ k * 4); rw [iter4_eq a k, pw_pw]

section Group
variable {G : Type} (Gp : Grp G)

/-- the trivial representation -/
def triv : G → Unit → Unit → R := fun _ _ _ => K.one

/-- **Total integrals multiply under convolution.** -/
theorem total_blockIt (μ : (G → R) → R) (hμ : Lin K μ) (hl : ∀ (f : G → R) (x : G), μ (fun g => f (Gp.mul x g)) = μ f)
    (hfub : ∀ F' : G → G → R, μ (fun g => μ (fun h => F' g h)) = μ (fun h => μ (fun g => F' g h)))
    (w : G → R) (k : Nat) : μ (blockIt K Gp μ w k) = pwR K (μ w) (4 ^ k) := by
  have hom : ∀ (g h : G) (i j : Unit), triv K g i j = sumK K (fun k => K.mul (triv K g i k) (triv K h k j)) [()] := by
    intro g h i j
    show K.one = K.add (K.mul K.one K.one) K.zero
    rw [DetChain.add_zero', K.one_mul]
  have hsel : ∀ (i : Unit) (x : Unit → R), sumK K (fun k => K.mul (delta K i k) (x k)) [()] = x i := by
    intro i x
    cases i
    show K.add (K.mul (delta K () ()) (x ())) K.zero = x ()
    rw [DetChain.add_zero']
    show K.mul (if () = () then K.one else K.zero) (x ()) = x ()
    rw [MaskSum.ip rfl, K.one_mul]
  have hw : ∀ (i j : Unit), μ (fun g => K.mul (w g) (triv K g i j)) = K.mul (μ w) (delta K i j) := by
    intro i j
    cases i; cases j
    show μ (fun g => K.mul (w g) K.one) = K.mul (μ w) (if () = () then K.one else K.zero)
    rw [MaskSum.ip rfl, K.mul_comm (μ w), K.one_mul]
    exact hμ.ext _ _ (fun g => by rw [K.mul_comm, K.one_mul])
  have b := blockIt_schur K Gp μ hμ hl hfub (triv K) [()] hom hsel w (μ w) hw k () ()
  rw [show delta K () () = K.one from MaskSum.ip rfl, K.mul_comm _ K.one, K.one_mul] at b
  rw [← b]
  exact hμ.ext _ _ (fun g => by show _ = K.mul _ K.one; rw [K.mul_comm, K.one_mul])

/-- **Exactness of the Migdal decimation in 2D.** For an irreducible ρ with Schur value λ and total weight z = μ(w):
  after k real 2 × 2 blockings the Schur value is λ^{4^k}, the total weight z^{4^k}, and the normalised coefficient
  λ^{4^k}/z^{4^k} equals the k-th Migdal iterate (a ↦ a⁴) of a = λ/z. -/
theorem block_exact {ι : Type} [DecidableEq ι] (h1 : O.le K.zero K.one)
    (μ : (G → R) → R) (hμ : Lin K μ) (hl : ∀ (f : G → R) (x : G), μ (fun g => f (Gp.mul x g)) = μ f)
    (hfub : ∀ F' : G → G → R, μ (fun g => μ (fun h => F' g h)) = μ (fun h => μ (fun g => F' g h)))
    (ρ : G → ι → ι → R) (idx : List ι)
    (hom : ∀ g h i j, ρ (Gp.mul g h) i j = sumK K (fun k => K.mul (ρ g i k) (ρ h k j)) idx)
    (hsel1 : ∀ (i : ι) (x : ι → R), sumK K (fun k => K.mul (delta K i k) (x k)) idx = x i)
    (w : G → R) (lam : R) (hw : ∀ i k, μ (fun g => K.mul (w g) (ρ g i k)) = K.mul lam (delta K i k))
    (hz0 : O.le K.zero (μ w)) (hz : μ w ≠ K.zero) (k : Nat) :
    (∀ i j, μ (fun g => K.mul (blockIt K Gp μ w k g) (ρ g i j)) = K.mul (pwR K lam (4 ^ k)) (delta K i j)) ∧
      μ (blockIt K Gp μ w k) = pwR K (μ w) (4 ^ k) ∧
      K.mul (pwR K lam (4 ^ k)) (F.inv (pwR K (μ w) (4 ^ k))) = iter4 K (K.mul lam (F.inv (μ w))) k := by
  refine ⟨fun i j => blockIt_schur K Gp μ hμ hl hfub ρ idx hom hsel1 w lam hw k i j,
    total_blockIt K Gp μ hμ hl hfub w k, ?_⟩
  have pne := SpecGap.pw_ne K O h1 (μ w) hz0 hz (4 ^ k)
  have hinv : F.inv (pwR K (μ w) (4 ^ k)) = pwR K (F.inv (μ w)) (4 ^ k) := by
    refine (SU2CharExp.inv_uniq K O F _ _ pne ?_).symm
    rw [← GKS2.pwR_mul, F.mul_inv _ hz, SU2Strong4D.pw_one]
  rw [hinv, ← GKS2.pwR_mul, iter4_eq]

end Group

end Migdal

#print axioms Migdal.migdal_2d
#print axioms Migdal.total_blockIt
#print axioms Migdal.block_exact

/-
  lib/Sym3Frob.lean — T46 shared library (G891–G894): permutation traces of the triple tensor T⊗³(g) and Sym³·Λ³ characters (commutative ring).

  the six traces tr(P_σ T⊗³(g)) = Σ_{a,b,c} ρ_{σ(a,b,c)₁ a} ρ_{σ₂ b} ρ_{σ₃ c}:
    t_id = χ³,  t12 = t13 = t23 = χ(g²)χ,  t123 = t132 = χ(g³)
    cyc3            Σ ρ_ab ρ_bc ρ_ca = χ(g³)          tr2         Σ ρ_ab ρ_ba ρ_cc = χ(g²)χ(g)
    frob_sym3       Σ_σ tr(P_σ T⊗³) = χ³ + 3χ(g²)χ + 2χ(g³)        (= 6χ_{Sym³}; agent1 Sym³)
    frob_alt3       Σ_σ sgn σ tr(P_σ T⊗³) = χ³ − 3χ(g²)χ + 2χ(g³)  (= 6χ_{Λ³})
  Lean 4 core only, proofs by hand (lib_ring per term), no axioms.
-/
import lib.AltSqRep

namespace LibSym3Frob
open LibSum LibSemi LibGS LibSchur

variable {R : Type} (K : DetChain.CRing R) {ι : Type} {G : Type} (Gp : Grp G) (l : List ι) (ρ : G → ι → ι → R)

/-- Triple sum. -/
def S3 (F : ι → ι → ι → R) : R :=
  sum (toSemi K) (fun a => sum (toSemi K) (fun b => sum (toSemi K) (fun c => F a b c) l) l) l

theorem S3_ext (F F' : ι → ι → ι → R) (h : ∀ a b c, F a b c = F' a b c) : S3 K l F = S3 K l F' :=
  sum_ext (toSemi K) _ _ (fun a => sum_ext (toSemi K) _ _ (fun b => sum_ext (toSemi K) _ _ (fun c => h a b c) l) l) l

/-- Swapping the inner two sums: S3 F = S3 (a, c, b ↦ F a c b). -/
theorem S3_swap23 (F : ι → ι → ι → R) : S3 K l F = S3 K l (fun a b c => F a c b) :=
  sum_ext (toSemi K) _ _ (fun _ => sum_swap (toSemi K) _ l l) l

/-- Swapping the outer two sums. -/
theorem S3_swap12 (F : ι → ι → ι → R) : S3 K l F = S3 K l (fun a b c => F b a c) :=
  sum_swap (toSemi K) _ l l

variable (hρ : ∀ g h i j, ρ (Gp.mul g h) i j = mm (toSemi K) l (ρ g) (ρ h) i j)

include hρ in
/-- **Cyclic trace.** Σ ρ_ab ρ_bc ρ_ca = χ(g³). -/
theorem cyc3 (g : G) :
    S3 K l (fun a b c => K.mul (K.mul (ρ g a b) (ρ g b c)) (ρ g c a)) = chr (toSemi K) l (ρ (Gp.mul (Gp.mul g g) g)) := by
  rw [S3_swap23]
  refine sum_ext (toSemi K) _ _ (fun a => ?_) l
  rw [hρ]
  show sum (toSemi K) (fun c => sum (toSemi K) (fun b => K.mul (K.mul (ρ g a b) (ρ g b c)) (ρ g c a)) l) l
    = sum (toSemi K) (fun c => K.mul (ρ (Gp.mul g g) a c) (ρ g c a)) l
  refine sum_ext (toSemi K) _ _ (fun c => ?_) l
  rw [hρ]
  exact (sum_mul (toSemi K) (ρ g c a) _ l).symm

include hρ in
/-- **Transposition trace.** Σ ρ_ab ρ_ba ρ_cc = χ(g²)χ(g). -/
theorem tr2 (g : G) :
    S3 K l (fun a b c => K.mul (K.mul (ρ g a b) (ρ g b a)) (ρ g c c))
      = K.mul (chr (toSemi K) l (ρ (Gp.mul g g))) (chr (toSemi K) l (ρ g)) := by
  have e : ∀ a, sum (toSemi K) (fun b => sum (toSemi K) (fun c => K.mul (K.mul (ρ g a b) (ρ g b a)) (ρ g c c)) l) l
      = (toSemi K).mul (ρ (Gp.mul g g) a a) (chr (toSemi K) l (ρ g)) := fun a => by
    rw [hρ]
    exact (sum_mul_sum (toSemi K) (fun b => K.mul (ρ g a b) (ρ g b a)) (fun c => ρ g c c) l l).symm
  exact (sum_ext (toSemi K) _ _ e l).trans (sum_mul (toSemi K) _ _ l).symm

/-- The six permutation traces. -/
def tId (g : G) := S3 K l (fun a b c => K.mul (K.mul (ρ g a a) (ρ g b b)) (ρ g c c))
def t12 (g : G) := S3 K l (fun a b c => K.mul (K.mul (ρ g b a) (ρ g a b)) (ρ g c c))
def t13 (g : G) := S3 K l (fun a b c => K.mul (K.mul (ρ g c a) (ρ g b b)) (ρ g a c))
def t23 (g : G) := S3 K l (fun a b c => K.mul (K.mul (ρ g a a) (ρ g c b)) (ρ g b c))
def t123 (g : G) := S3 K l (fun a b c => K.mul (K.mul (ρ g b a) (ρ g c b)) (ρ g a c))
def t132 (g : G) := S3 K l (fun a b c => K.mul (K.mul (ρ g c a) (ρ g a b)) (ρ g b c))

theorem tId_eq (g : G) : tId K l ρ g = K.mul (K.mul (chr (toSemi K) l (ρ g)) (chr (toSemi K) l (ρ g))) (chr (toSemi K) l (ρ g)) := by
  have e : ∀ a, sum (toSemi K) (fun b => sum (toSemi K) (fun c => K.mul (K.mul (ρ g a a) (ρ g b b)) (ρ g c c)) l) l
      = (toSemi K).mul ((toSemi K).mul (ρ g a a) (chr (toSemi K) l (ρ g))) (chr (toSemi K) l (ρ g)) := fun a =>
    (sum_mul_sum (toSemi K) (fun b => K.mul (ρ g a a) (ρ g b b)) (fun c => ρ g c c) l l).symm.trans
      (congrArg (fun z => (toSemi K).mul z (chr (toSemi K) l (ρ g))) (mul_sum (toSemi K) (ρ g a a) (fun b => ρ g b b) l).symm)
  refine (sum_ext (toSemi K) _ _ e l).trans ((sum_mul (toSemi K) _ _ l).symm.trans ?_)
  exact congrArg (fun z => (toSemi K).mul z (chr (toSemi K) l (ρ g))) (sum_mul (toSemi K) _ _ l).symm

include hρ in
theorem t12_eq (g : G) : t12 K l ρ g = K.mul (chr (toSemi K) l (ρ (Gp.mul g g))) (chr (toSemi K) l (ρ g)) := by
  rw [← tr2 K Gp l ρ hρ g]
  exact S3_ext K l _ _ (fun a b c => by lib_ring)

include hρ in
theorem t13_eq (g : G) : t13 K l ρ g = K.mul (chr (toSemi K) l (ρ (Gp.mul g g))) (chr (toSemi K) l (ρ g)) := by
  rw [← tr2 K Gp l ρ hρ g]
  unfold t13
  rw [S3_swap23]
  exact S3_ext K l _ _ (fun a b c => by lib_ring)

include hρ in
theorem t23_eq (g : G) : t23 K l ρ g = K.mul (chr (toSemi K) l (ρ (Gp.mul g g))) (chr (toSemi K) l (ρ g)) := by
  rw [← tr2 K Gp l ρ hρ g]
  unfold t23
  rw [S3_swap12, S3_swap23, S3_swap12]
  exact S3_ext K l _ _ (fun a b c => by lib_ring)

include hρ in
theorem t123_eq (g : G) : t123 K l ρ g = chr (toSemi K) l (ρ (Gp.mul (Gp.mul g g) g)) := by
  rw [← cyc3 K Gp l ρ hρ g]
  unfold t123
  rw [S3_swap23]
  exact S3_ext K l _ _ (fun a b c => by lib_ring)

include hρ in
theorem t132_eq (g : G) : t132 K l ρ g = chr (toSemi K) l (ρ (Gp.mul (Gp.mul g g) g)) := by
  rw [← cyc3 K Gp l ρ hρ g]
  exact S3_ext K l _ _ (fun a b c => by lib_ring)

include hρ in
/-- **Frobenius formula for Sym³.** Σ_σ tr(P_σ T⊗³) = χ³ + 3χ(g²)χ + 2χ(g³). -/
theorem frob_sym3 (g : G) :
    K.add (K.add (K.add (K.add (K.add (tId K l ρ g) (t12 K l ρ g)) (t13 K l ρ g)) (t23 K l ρ g)) (t123 K l ρ g)) (t132 K l ρ g)
      = let χ := chr (toSemi K) l (ρ g); let χ2 := chr (toSemi K) l (ρ (Gp.mul g g))
        let χ3 := chr (toSemi K) l (ρ (Gp.mul (Gp.mul g g) g))
        K.add (K.add (K.mul (K.mul χ χ) χ) (K.add (K.add (K.mul χ2 χ) (K.mul χ2 χ)) (K.mul χ2 χ))) (K.add χ3 χ3) := by
  rw [tId_eq, t12_eq K Gp l ρ hρ, t13_eq K Gp l ρ hρ, t23_eq K Gp l ρ hρ, t123_eq K Gp l ρ hρ, t132_eq K Gp l ρ hρ]
  show _ = K.add (K.add _ (K.add (K.add _ _) _)) (K.add _ _)
  lib_ring

include hρ in
/-- **Λ³ version.** Σ_σ sgn σ tr(P_σ T⊗³) = χ³ − 3χ(g²)χ + 2χ(g³). -/
theorem frob_alt3 (g : G) :
    K.add (K.add (K.add (K.add (K.add (tId K l ρ g) (K.neg (t12 K l ρ g))) (K.neg (t13 K l ρ g))) (K.neg (t23 K l ρ g)))
        (t123 K l ρ g)) (t132 K l ρ g)
      = let χ := chr (toSemi K) l (ρ g); let χ2 := chr (toSemi K) l (ρ (Gp.mul g g))
        let χ3 := chr (toSemi K) l (ρ (Gp.mul (Gp.mul g g) g))
        K.add (K.add (K.mul (K.mul χ χ) χ) (K.neg (K.add (K.add (K.mul χ2 χ) (K.mul χ2 χ)) (K.mul χ2 χ)))) (K.add χ3 χ3) := by
  rw [tId_eq, t12_eq K Gp l ρ hρ, t13_eq K Gp l ρ hρ, t23_eq K Gp l ρ hρ, t123_eq K Gp l ρ hρ, t132_eq K Gp l ρ hρ]
  show _ = K.add (K.add _ (K.neg (K.add (K.add _ _) _))) (K.add _ _)
  lib_ring

end LibSym3Frob

#print axioms LibSym3Frob.cyc3
#print axioms LibSym3Frob.tr2
#print axioms LibSym3Frob.tId_eq
#print axioms LibSym3Frob.t12_eq
#print axioms LibSym3Frob.t13_eq
#print axioms LibSym3Frob.t23_eq
#print axioms LibSym3Frob.t123_eq
#print axioms LibSym3Frob.t132_eq
#print axioms LibSym3Frob.frob_sym3
#print axioms LibSym3Frob.frob_alt3

#print axioms LibSym3Frob.S3_ext
#print axioms LibSym3Frob.S3_swap23
#print axioms LibSym3Frob.S3_swap12

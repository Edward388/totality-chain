/-
  ym/LinkFactor — T45, cycle 42 (Lad2, finite gauge group G, any dimension): link integrals factorize, and a link
  carrying a single nontrivial representation kills the integral.

  G finite, listed by els (complete list, each element once: FiniteRecChain.Complete). A gauge field on L links is
  a list c ∈ cfgs els L (all L-tuples of elements). Haar measure = counting measure.
    sumK_join          Σ over a concatenation of lists
    cfg_factor         Σ_c Π_l f_l(c_l) = Π_l Σ_g f_l(g)                       (Fubini for the product of link measures)
    cfg_vanish         if one f_l has Σ_g f_l(g) = 0, the whole integral is 0
    rep_vanish         if ρ has no invariant vector (e.g. a nontrivial irreducible representation), then every
                       monomial with one matrix entry ρ(c_l)_{ij} on link l and arbitrary functions on the other
                       links integrates to 0                                   (GroupAverage.average_zero)
  This is S2b for every finite gauge group (ℤ_N was ym/LinkIntegralZN), including 2I ⊂ SU(2): in the character
  expansion, a polymer with a link covered once by a nontrivial irrep has zero weight.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.GroupAverage

namespace LinkFactor

open YMChain FiniteRecChain

variable {R : Type} (K : DetChain.CRing R) {G : Type}

def joinL {A : Type} : List (List A) → List A
  | [] => []
  | l :: ls => l ++ joinL ls

def cfgs (els : List G) : Nat → List (List G)
  | 0 => [[]]
  | L + 1 => joinL (els.map (fun g => (cfgs els L).map (List.cons g)))

def prodG : List (G → R) → List G → R
  | [], _ => K.one
  | _ :: _, [] => K.one
  | f :: fs, g :: c => K.mul (f g) (prodG fs c)

def prodSums (els : List G) : List (G → R) → R
  | [] => K.one
  | f :: fs => K.mul (sumK K f els) (prodSums els fs)

theorem sumK_app {A : Type} (f : A → R) : ∀ l m : List A, sumK K f (l ++ m) = K.add (sumK K f l) (sumK K f m)
  | [], m => (K.zero_add _).symm
  | a :: l, m => by
    show K.add (f a) (sumK K f (l ++ m)) = K.add (K.add (f a) (sumK K f l)) (sumK K f m)
    rw [sumK_app f l m, K.add_assoc]

theorem sumK_join {A : Type} (f : A → R) : ∀ ls : List (List A), sumK K f (joinL ls) = sumK K (fun l => sumK K f l) ls
  | [] => rfl
  | l :: ls => by
    show sumK K f (l ++ joinL ls) = K.add (sumK K f l) (sumK K (fun l => sumK K f l) ls)
    rw [sumK_app, sumK_join f ls]

theorem sumK_map {A B : Type} (f : B → R) (g : A → B) : ∀ l : List A, sumK K f (l.map g) = sumK K (fun a => f (g a)) l
  | [] => rfl
  | a :: l => by
    show K.add (f (g a)) (sumK K f (l.map g)) = K.add (f (g a)) (sumK K (fun a => f (g a)) l)
    rw [sumK_map f g l]

/-- **Fubini for link integrals.** -/
theorem cfg_factor (els : List G) : ∀ fs : List (G → R),
    sumK K (prodG K fs) (cfgs els fs.length) = prodSums K els fs
  | [] => by
    show K.add K.one K.zero = K.one
    exact DetChain.add_zero' K _
  | f :: fs => by
    show sumK K (prodG K (f :: fs)) (joinL (els.map (fun g => (cfgs els fs.length).map (List.cons g))))
      = K.mul (sumK K f els) (prodSums K els fs)
    rw [sumK_join, sumK_map, sumK_mul]
    refine sumK_ext K _ _ (fun g => ?_) els
    show sumK K (prodG K (f :: fs)) ((cfgs els fs.length).map (List.cons g)) = _
    rw [sumK_map]
    show sumK K (fun c => K.mul (f g) (prodG K fs c)) (cfgs els fs.length) = _
    rw [← mul_sumK, cfg_factor els fs]

theorem prodSums_zero (els : List G) : ∀ (pre post : List (G → R)) (f : G → R), sumK K f els = K.zero →
    prodSums K els (pre ++ f :: post) = K.zero
  | [], post, f, h => by
    show K.mul (sumK K f els) (prodSums K els post) = K.zero
    rw [h, DetChain.zero_mul']
  | p :: pre, post, f, h => by
    show K.mul (sumK K p els) (prodSums K els (pre ++ f :: post)) = K.zero
    rw [prodSums_zero els pre post f h, DetChain.mul_zero]

/-- **One vanishing link kills the integral.** -/
theorem cfg_vanish (els : List G) (pre post : List (G → R)) (f : G → R) (h : sumK K f els = K.zero) :
    sumK K (prodG K (pre ++ f :: post)) (cfgs els (pre ++ f :: post).length) = K.zero := by
  rw [cfg_factor, prodSums_zero K els pre post f h]

/-- **A link carrying a representation without invariant vectors integrates to zero.** -/
theorem rep_vanish [DecidableEq G] (Kg : Grp G) (els : List G) (hc : Complete K els) {ι : Type} (idx : List ι)
    (ρ : G → ι → ι → R)
    (hom : ∀ g h i j, ρ (Kg.mul g h) i j = sumK K (fun k => K.mul (ρ g i k) (ρ h k j)) idx)
    (noinv : ∀ c : ι → R, (∀ h i, sumK K (fun k => K.mul (ρ h i k) (c k)) idx = c i) → ∀ i, c i = K.zero)
    (i j : ι) (pre post : List (G → R)) :
    sumK K (prodG K (pre ++ (fun g => ρ g i j) :: post)) (cfgs els (pre ++ (fun g => ρ g i j) :: post).length) = K.zero :=
  cfg_vanish K els pre post _ (GroupAverage.average_zero K Kg els hc idx ρ hom noinv i j)

end LinkFactor

#print axioms LinkFactor.sumK_join
#print axioms LinkFactor.cfg_factor
#print axioms LinkFactor.prodSums_zero
#print axioms LinkFactor.cfg_vanish
#print axioms LinkFactor.rep_vanish

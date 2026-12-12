/-
  ym/SiteRP — T45C-g7c step 6a: reflection positivity through a plane of shared links, by full integrals only.
  Links split into three disjoint sets: P (the plane, fixed by the reflection θ), L (the lower half) and R (the upper
  half).  If F = Σ_j a_j b_j and θF = Σ_j a_j θb_j with a_j on P, b_j on L, θb_j on R and ∫ θb_j = ∫ b_j, then
      ∫ F · θF = Σ_{i,j} β_i β_j ∫ a_i a_j = ∫ (Σ_i β_i a_i)² ≥ 0        (β_j = ∫ b_j)
  (HaarGenI.integN_indep twice, HaarGenS.integN_sq).  No partial integration and no crossing kernel are needed.
    sumP, ev_sumP, integN_sumP   sums of polynomials over a list
    dep_mul, dep_mono            dependence of products, and on larger sets of links
    site_rp                      ∫ F · θF ≥ 0
  Lean 4 core only, no axioms.
-/
import ym.HaarGenE

namespace SiteRP

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP HaarGenI HaarGenS Indep
  Open.YangMillsC.RatORing

/-! ## sums of polynomials -/

def sumP {A : Type} (f : A → MP) : List A → MP
  | [] => []
  | a :: l => mpAdd (f a) (sumP f l)

theorem ev_sumP {A : Type} (ρ : Nat → Q) (f : A → MP) : ∀ l : List A,
    evP ρ (sumP f l) = YMChain.sumK ratR (fun a => evP ρ (f a)) l
  | [] => rfl
  | a :: l => by
    show evP ρ (mpAdd (f a) (sumP f l)) = ratR.add (evP ρ (f a)) (YMChain.sumK ratR (fun a => evP ρ (f a)) l)
    rw [evP_add, ev_sumP ρ f l]
    rfl

theorem sumK_mem {A : Type} (f g : A → Q) : ∀ l : List A, (∀ a, a ∈ l → f a = g a) →
    YMChain.sumK ratR f l = YMChain.sumK ratR g l
  | [], _ => rfl
  | a :: l, e => by
    show ratR.add (f a) (YMChain.sumK ratR f l) = ratR.add (g a) (YMChain.sumK ratR g l)
    rw [e a (List.Mem.head _), sumK_mem f g l (fun b hb => e b (List.Mem.tail _ hb))]

section
variable (G : GG) (h : MP → Q)

theorem integN_sumP {A : Type} (n : Nat) (f : A → MP) : ∀ l : List A,
    integN G h n (sumP f l) = YMChain.sumK ratR (fun a => integN G h n (f a)) l
  | [] => rfl
  | a :: l => by
    show integN G h n (mpAdd (f a) (sumP f l)) = ratR.add (integN G h n (f a)) (YMChain.sumK ratR (fun a => integN G h n (f a)) l)
    rw [integN_app, integN_sumP n f l]
    rfl

theorem dep_mul (n : Nat) (S : List Bool) (F H : MP) (hF : depOnN n S (evC G.N F)) (hH : depOnN n S (evC G.N H)) :
    depOnN n S (evC G.N (mpMul F H)) := fun c c' hc hc' a => by
  rw [evC_mul, evC_mul, hF c c' hc hc' a, hH c c' hc hc' a]

theorem dep_mono (n : Nat) (S S' : List Bool) (hsub : ∀ l, Seeds.nthB S l = true → Seeds.nthB S' l = true)
    (f : List (Nat → Q) → Q) (hf : depOnN n S f) : depOnN n S' f :=
  fun c c' hc hc' a => hf c c' hc hc' (fun l hl => a l (hsub l hl))

end

/-! ## the reflection positivity -/

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

/-- the double sum Σ_i Σ_j (a_i a_j)(b_i θb_j) -/
def dbl (D : List (MP × MP × MP)) : MP :=
  sumP (fun i => sumP (fun j => mpMul (mpMul i.1 j.1) (mpMul i.2.1 j.2.2)) D) D

/-- the square of Σ_i β_i a_i, expanded -/
def sqE (D : List (MP × MP × MP)) (β : MP → Q) : MP :=
  sumP (fun i => sumP (fun j => mpScale (ratR.mul (β i.2.1) (β j.2.1)) [] (mpMul i.1 j.1)) D) D

def lin (D : List (MP × MP × MP)) (β : MP → Q) : MP := sumP (fun i => mpScale (β i.2.1) [] i.1) D

theorem peq_dbl (F Fθ : MP) (D : List (MP × MP × MP))
    (hF : PEq F (sumP (fun d => mpMul d.1 d.2.1) D)) (hFθ : PEq Fθ (sumP (fun d => mpMul d.1 d.2.2) D)) :
    PEq (mpMul F Fθ) (dbl D) := fun ρ => by
  rw [evP_mul, hF ρ, hFθ ρ, ev_sumP, ev_sumP]
  show ratR.mul _ _ = evP ρ (dbl D)
  unfold dbl
  rw [ev_sumP, YMChain.sumK_mul]
  refine YMChain.sumK_ext ratR _ _ (fun i => ?_) D
  rw [ev_sumP, YMChain.mul_sumK]
  refine YMChain.sumK_ext ratR _ _ (fun j => ?_) D
  show ratR.mul (evP ρ (mpMul i.1 i.2.1)) (evP ρ (mpMul j.1 j.2.2)) = evP ρ (mpMul (mpMul i.1 j.1) (mpMul i.2.1 j.2.2))
  rw [evP_mul, evP_mul, evP_mul, evP_mul, evP_mul]
  generalize evP ρ i.1 = a1
  generalize evP ρ i.2.1 = b1
  generalize evP ρ j.1 = a2
  generalize evP ρ j.2.2 = b2
  show ratR.mul (ratR.mul a1 b1) (ratR.mul a2 b2) = ratR.mul (ratR.mul a1 a2) (ratR.mul b1 b2)
  lib_ring

theorem peq_sq (D : List (MP × MP × MP)) (β : MP → Q) : PEq (mpMul (lin D β) (lin D β)) (sqE D β) := fun ρ => by
  unfold lin sqE
  rw [evP_mul, ev_sumP, ev_sumP]
  show ratR.mul _ _ = _
  rw [YMChain.sumK_mul]
  refine YMChain.sumK_ext ratR _ _ (fun i => ?_) D
  rw [ev_sumP, YMChain.mul_sumK]
  refine YMChain.sumK_ext ratR _ _ (fun j => ?_) D
  show ratR.mul (evP ρ (mpScale (β i.2.1) [] i.1)) (evP ρ (mpScale (β j.2.1) [] j.1)) =
    evP ρ (mpScale (ratR.mul (β i.2.1) (β j.2.1)) [] (mpMul i.1 j.1))
  rw [evP_scale, evP_scale, evP_scale, evP_mul]
  generalize evP ρ i.1 = a1
  generalize evP ρ j.1 = a2
  show ratR.mul (ratR.mul (ratR.mul (β i.2.1) ratR.one) a1) (ratR.mul (ratR.mul (β j.2.1) ratR.one) a2) =
    ratR.mul (ratR.mul (ratR.mul (β i.2.1) (β j.2.1)) ratR.one) (ratR.mul a1 a2)
  generalize β i.2.1 = x
  generalize β j.2.1 = y
  lib_ring

include hh in
/-- **reflection positivity through a plane of shared links** -/
theorem site_rp (n : Nat) (SP SL SR SLR : List Bool) (hP : SP.length = n) (hL : SL.length = n) (hR : SR.length = n)
    (hLR : SLR.length = n) (dPLR : Factor.disjM SP SLR) (dLR : Factor.disjM SL SR)
    (cL : ∀ l, Seeds.nthB SL l = true → Seeds.nthB SLR l = true) (cR : ∀ l, Seeds.nthB SR l = true → Seeds.nthB SLR l = true)
    (F Fθ : MP) (D : List (MP × MP × MP))
    (hF : PEq F (sumP (fun d => mpMul d.1 d.2.1) D)) (hFθ : PEq Fθ (sumP (fun d => mpMul d.1 d.2.2) D))
    (hA : ∀ d, d ∈ D → depOnN n SP (evC G.N d.1)) (hB : ∀ d, d ∈ D → depOnN n SL (evC G.N d.2.1))
    (hB' : ∀ d, d ∈ D → depOnN n SR (evC G.N d.2.2)) (hI : ∀ d, d ∈ D → integN G h n d.2.2 = integN G h n d.2.1) :
    ratO.le ratR.zero (integN G h n (mpMul F Fθ)) := by
  have e1 : integN G h n (mpMul F Fθ) = integN G h n (dbl D) := integN_peq G h hh n _ _ (peq_dbl F Fθ D hF hFθ)
  have e2 : integN G h n (mpMul (lin D (integN G h n)) (lin D (integN G h n))) = integN G h n (sqE D (integN G h n)) :=
    integN_peq G h hh n _ _ (peq_sq D (integN G h n))
  have e3 : integN G h n (dbl D) = integN G h n (sqE D (integN G h n)) := by
    unfold dbl sqE
    rw [integN_sumP, integN_sumP]
    refine sumK_mem _ _ D (fun i hi => ?_)
    rw [integN_sumP, integN_sumP]
    refine sumK_mem _ _ D (fun j hj => ?_)
    show integN G h n (mpMul (mpMul i.1 j.1) (mpMul i.2.1 j.2.2)) =
      integN G h n (mpScale (ratR.mul (integN G h n i.2.1) (integN G h n j.2.1)) [] (mpMul i.1 j.1))
    rw [integN_scale,
      integN_indep G h hh n SP SLR _ _ hP hLR dPLR (dep_mul G n SP _ _ (hA i hi) (hA j hj))
        (dep_mul G n SLR _ _ (dep_mono n SL SLR cL _ (hB i hi)) (dep_mono n SR SLR cR _ (hB' j hj))),
      integN_indep G h hh n SL SR _ _ hL hR dLR (hB i hi) (hB' j hj), hI j hj]
    generalize integN G h n (mpMul i.1 j.1) = x
    generalize integN G h n i.2.1 = y
    generalize integN G h n j.2.1 = z
    show ratR.mul x (ratR.mul y z) = ratR.mul (ratR.mul y z) x
    lib_ring
  rw [e1, e3, ← e2]
  exact integN_sq G h hh n _

end

end SiteRP

#print axioms SiteRP.ev_sumP
#print axioms SiteRP.integN_sumP
#print axioms SiteRP.dep_mul
#print axioms SiteRP.peq_dbl
#print axioms SiteRP.peq_sq
#print axioms SiteRP.site_rp

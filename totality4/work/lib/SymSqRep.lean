/-
  lib/SymSqRep.lean — T46 shared library (G886–G888): symmetric part of ρ⊗ρ (division-free Sym²).

  T(g) = (ρ⊗ρ)(g) (LibRepOps.tens, index-pair list pl l l), q̄ = (q.2, q.1).
    sum_pl_swap      Σ_{r} f(r) = Σ_{r} f(r̄)
    tens_swap        T(g)_{p̄ q̄} = T(g)_{pq}
    Q g p q          T(g)_{pq} + T(g)_{p q̄}     (= T(g)(1 + S), S commutes)
    symsq_hom        Q(g)Q(h) = 2·Q(gh)          (Q/2 is the Sym² representation)
    symsq_trace      tr Q(g) = χ(g)² + χ(g²)      (= 2χ_{Sym²}(g); agent1 Sym² character)
  Any commutative semiring. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CharPlanch

namespace LibSymSqRep
open LibSum LibSemi LibGS LibSchur LibRepOps LibCharPlanch

variable {R : Type} (K : CSemi R) {ι : Type}

theorem sum_pl_swap (l : List ι) (f : ι × ι → R) : sum K f (pl l l) = sum K (fun r => f (r.2, r.1)) (pl l l) := by
  rw [sum_pl, sum_pl, sum_swap]

variable {G : Type} (Gp : Grp G) (l : List ι) (ρ : G → ι → ι → R)

theorem tens_swap (g : G) (p q : ι × ι) : tens K ρ ρ g (p.2, p.1) (q.2, q.1) = tens K ρ ρ g p q :=
  K.mul_comm _ _

def Q (g : G) (p q : ι × ι) : R := K.add (tens K ρ ρ g p q) (tens K ρ ρ g p (q.2, q.1))

theorem add4 (X Y : R) : K.add (K.add X Y) (K.add Y X) = K.add (K.add X Y) (K.add X Y) := by
  rw [K.add_comm Y X]

theorem mul_add_add (a b c d : R) :
    K.mul (K.add a b) (K.add c d) = K.add (K.add (K.mul a c) (K.mul a d)) (K.add (K.mul b c) (K.mul b d)) := by
  rw [K.mul_comm, K.distrib, K.mul_comm (K.add c d) a, K.mul_comm (K.add c d) b, K.distrib, K.distrib]

variable (hρ : ∀ g h i j, ρ (Gp.mul g h) i j = mm K l (ρ g) (ρ h) i j)

include hρ in
/-- **The symmetric part is twice a representation.** Q(g)Q(h) = Q(gh) + Q(gh). -/
theorem symsq_hom (g h : G) (p q : ι × ι) :
    mm K (pl l l) (Q K ρ g) (Q K ρ h) p q = K.add (Q K ρ (Gp.mul g h) p q) (Q K ρ (Gp.mul g h) p q) := by
  let T := tens K ρ ρ g
  let T' := tens K ρ ρ h
  show sum K (fun r => K.mul (K.add (T p r) (T p (r.2, r.1))) (K.add (T' r q) (T' r (q.2, q.1)))) (pl l l) = _
  rw [sum_ext K _ _ (fun r => mul_add_add K _ _ _ _) _, sum_add, sum_add, sum_add]
  -- Σ T_{p r̄} T'_{r q} = Σ T_{pr} T'_{r q̄},  Σ T_{p r̄} T'_{r q̄} = Σ T_{pr} T'_{rq}
  have eBC : sum K (fun r => K.mul (T p (r.2, r.1)) (T' r q)) (pl l l)
      = sum K (fun r => K.mul (T p r) (T' r (q.2, q.1))) (pl l l) := by
    rw [sum_pl_swap K l]
    exact sum_ext K _ _ (fun r => congrArg (K.mul (T p r)) (tens_swap K ρ h r (q.2, q.1))) _
  have eBD : sum K (fun r => K.mul (T p (r.2, r.1)) (T' r (q.2, q.1))) (pl l l)
      = sum K (fun r => K.mul (T p r) (T' r q)) (pl l l) := by
    rw [sum_pl_swap K l]
    exact sum_ext K _ _ (fun r => congrArg (K.mul (T p r)) (tens_swap K ρ h r q)) _
  rw [eBC, eBD]
  have hX : sum K (fun r => K.mul (T p r) (T' r q)) (pl l l) = tens K ρ ρ (Gp.mul g h) p q :=
    (tens_hom K Gp l l ρ ρ hρ hρ g h p q).symm
  have hY : sum K (fun r => K.mul (T p r) (T' r (q.2, q.1))) (pl l l) = tens K ρ ρ (Gp.mul g h) p (q.2, q.1) :=
    (tens_hom K Gp l l ρ ρ hρ hρ g h p (q.2, q.1)).symm
  rw [hX, hY]
  exact add4 K _ _

include hρ in
/-- **Trace of the symmetric part.** tr Q(g) = χ(g)² + χ(g²). -/
theorem symsq_trace (g : G) :
    chr K (pl l l) (Q K ρ g) = K.add (K.mul (chr K l (ρ g)) (chr K l (ρ g))) (chr K l (ρ (Gp.mul g g))) := by
  show sum K (fun p => K.add (tens K ρ ρ g p p) (tens K ρ ρ g p (p.2, p.1))) (pl l l) = _
  rw [sum_add, ← chr_tens K l l ρ ρ g]
  refine congrArg (K.add _) ?_
  rw [← swap_trace K Gp l ρ hρ g, sum_pl_swap K l]

end LibSymSqRep

#print axioms LibSymSqRep.sum_pl_swap
#print axioms LibSymSqRep.tens_swap
#print axioms LibSymSqRep.mul_add_add
#print axioms LibSymSqRep.symsq_hom
#print axioms LibSymSqRep.symsq_trace

#print axioms LibSymSqRep.add4

/-
  lib/AltSqRep.lean — T46 shared library (G889): the alternating part of ρ⊗ρ (division-free Λ²), commutative ring.

    Qm g p q        T(g)_{pq} − T(g)_{p q̄}     (= T(g)(1 − S))
    altsq_hom       Qm(g)Qm(h) = 2·Qm(gh)
    altsq_trace     tr Qm(g) = χ(g)² − χ(g²)    (= 2χ_{Λ²}(g))
  (The symmetric part is LibSymSqRep.) Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SymSqRep

namespace LibAltSqRep
open LibSum LibSemi LibGS LibSchur LibRepOps LibCharPlanch LibSymSqRep

variable {R : Type} (K : DetChain.CRing R) {ι : Type} {G : Type} (Gp : Grp G) (l : List ι) (ρ : G → ι → ι → R)

def Qm (g : G) (p q : ι × ι) : R :=
  K.add (tens (toSemi K) ρ ρ g p q) (K.neg (tens (toSemi K) ρ ρ g p (q.2, q.1)))

theorem expand4 (a b c d : R) :
    K.mul (K.add a (K.neg b)) (K.add c (K.neg d))
      = K.add (K.add (K.mul a c) (K.neg (K.mul a d))) (K.add (K.neg (K.mul b c)) (K.mul b d)) := by
  lib_ring

theorem final4 (X Y : R) :
    K.add (K.add X (K.neg Y)) (K.add (K.neg Y) X) = K.add (K.add X (K.neg Y)) (K.add X (K.neg Y)) := by
  lib_ring

variable (hρ : ∀ g h i j, ρ (Gp.mul g h) i j = mm (toSemi K) l (ρ g) (ρ h) i j)

include hρ in
/-- **The alternating part is twice a representation.** -/
theorem altsq_hom (g h : G) (p q : ι × ι) :
    mm (toSemi K) (pl l l) (Qm K ρ g) (Qm K ρ h) p q = K.add (Qm K ρ (Gp.mul g h) p q) (Qm K ρ (Gp.mul g h) p q) := by
  let T := tens (toSemi K) ρ ρ g
  let T' := tens (toSemi K) ρ ρ h
  show sum (toSemi K) (fun r => K.mul (K.add (T p r) (K.neg (T p (r.2, r.1)))) (K.add (T' r q) (K.neg (T' r (q.2, q.1))))) (pl l l) = _
  have e1 := sum_ext (toSemi K) _ _ (fun r => expand4 K (T p r) (T p (r.2, r.1)) (T' r q) (T' r (q.2, q.1))) (pl l l)
  rw [e1]
  show sum (toSemi K) (fun r => (toSemi K).add ((toSemi K).add (K.mul (T p r) (T' r q)) (K.neg (K.mul (T p r) (T' r (q.2, q.1)))))
      ((toSemi K).add (K.neg (K.mul (T p (r.2, r.1)) (T' r q))) (K.mul (T p (r.2, r.1)) (T' r (q.2, q.1))))) (pl l l) = _
  rw [sum_add, sum_add, sum_add, sum_neg, sum_neg]
  have eBC : sum (toSemi K) (fun r => K.mul (T p (r.2, r.1)) (T' r q)) (pl l l) = sum (toSemi K) (fun r => K.mul (T p r) (T' r (q.2, q.1))) (pl l l) := by
    show sum (toSemi K) _ _ = _
    rw [sum_pl_swap (toSemi K) l]
    exact sum_ext (toSemi K) _ _ (fun r => congrArg (K.mul (T p r)) (tens_swap (toSemi K) ρ h r (q.2, q.1))) _
  have eBD : sum (toSemi K) (fun r => K.mul (T p (r.2, r.1)) (T' r (q.2, q.1))) (pl l l) = sum (toSemi K) (fun r => K.mul (T p r) (T' r q)) (pl l l) := by
    show sum (toSemi K) _ _ = _
    rw [sum_pl_swap (toSemi K) l]
    exact sum_ext (toSemi K) _ _ (fun r => congrArg (K.mul (T p r)) (tens_swap (toSemi K) ρ h r q)) _
  have hX : sum (toSemi K) (fun r => K.mul (T p r) (T' r q)) (pl l l) = tens (toSemi K) ρ ρ (Gp.mul g h) p q :=
    (tens_hom (toSemi K) Gp l l ρ ρ hρ hρ g h p q).symm
  have hY : sum (toSemi K) (fun r => K.mul (T p r) (T' r (q.2, q.1))) (pl l l) = tens (toSemi K) ρ ρ (Gp.mul g h) p (q.2, q.1) :=
    (tens_hom (toSemi K) Gp l l ρ ρ hρ hρ g h p (q.2, q.1)).symm
  show K.add (K.add (sum (toSemi K) _ _) (K.neg (sum (toSemi K) _ _))) (K.add (K.neg (sum (toSemi K) _ _)) (sum (toSemi K) _ _)) = _
  rw [eBC, eBD, hX, hY]
  exact final4 K _ _

include hρ in
/-- **Trace of the alternating part.** tr Qm(g) = χ(g)² − χ(g²). -/
theorem altsq_trace (g : G) :
    chr (toSemi K) (pl l l) (Qm K ρ g)
      = K.add (K.mul (chr (toSemi K) l (ρ g)) (chr (toSemi K) l (ρ g))) (K.neg (chr (toSemi K) l (ρ (Gp.mul g g)))) := by
  have h1 := chr_tens (toSemi K) l l ρ ρ g
  have h2 : sum (toSemi K) (fun p => tens (toSemi K) ρ ρ g p (p.2, p.1)) (pl l l) = chr (toSemi K) l (ρ (Gp.mul g g)) := by
    rw [← swap_trace (toSemi K) Gp l ρ hρ g, sum_pl_swap (toSemi K) l]
  show sum (toSemi K) (fun p => (toSemi K).add (tens (toSemi K) ρ ρ g p p) (K.neg (tens (toSemi K) ρ ρ g p (p.2, p.1)))) (pl l l) = _
  rw [sum_add, sum_neg]
  show K.add (chr (toSemi K) (pl l l) (tens (toSemi K) ρ ρ g)) (K.neg (sum (toSemi K) (fun p => tens (toSemi K) ρ ρ g p (p.2, p.1)) (pl l l))) = _
  rw [h1, h2]
  rfl

end LibAltSqRep

#print axioms LibAltSqRep.expand4
#print axioms LibAltSqRep.altsq_hom
#print axioms LibAltSqRep.altsq_trace

#print axioms LibAltSqRep.final4

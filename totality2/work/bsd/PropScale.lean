/-
  bsd/PropScale.lean — BSD goal T39F-E1c-4 (proportionality and scaling): over K = ℚ[t]/(g) the relation PropK
  (stmt/bsdf/Sha) is symmetric and survives multiplying every entry of either vector by one element t. With
  bsd/HomScale2 (values of a bihomogeneous tuple at scaled representatives are t^d₁ u^d₂ times the values) this
  carries a proportionality checked at one pair of representatives to every pair.
    nil_kmul        [] · t = []
    nth_mapK        entry i of v·t is (entry i of v)·t
    mul_swap        (a t) b = (a b) t
    prop_symm       PropK v w ⇒ PropK w v
    prop_scale_l    PropK v w ⇒ PropK (v·t) w
    prop_scale_r    PropK v w ⇒ PropK v (w·t)
  Lean 4 core plus bsd/KRing. Proofs by hand.
-/
import bsd.KRing

namespace PropScale
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

include hg hg1 in
theorem nil_kmul (t : QP) : kmul g [] t = [] := pmod_nil g n hg hg1

include hg hg1 in
theorem nth_mapK (t : QP) : ∀ (v : List QP) (i : Nat),
    nthD (v.map (fun a => kmul g a t)) i [] = kmul g (nthD v i []) t
  | [], _ => (nil_kmul g n hg hg1 t).symm
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => nth_mapK t l i

include hg hg1 in
theorem mul_swap (a t b : QP) : kmul g (kmul g a t) b = kmul g (kmul g a b) t := by
  rw [kmul_assoc g n hg hg1 a t b, kmul_comm g n hg hg1 t b, ← kmul_assoc g n hg hg1 a b t]

include hg hg1 in
/-- **PropK is symmetric.** -/
theorem prop_symm (v w : List QP) (h : PropK g v w) : PropK g w v := by
  intro i j
  rw [kmul_comm g n hg hg1 (nthD w i []), kmul_comm g n hg hg1 (nthD w j [])]
  exact h j i

include hg hg1 in
/-- **Scaling the first vector keeps PropK.** -/
theorem prop_scale_l (t : QP) (v w : List QP) (h : PropK g v w) : PropK g (v.map (fun a => kmul g a t)) w := by
  intro i j
  rw [nth_mapK g n hg hg1 t v i, nth_mapK g n hg hg1 t v j, mul_swap g n hg hg1 (nthD v i []) t (nthD w j []),
    mul_swap g n hg hg1 (nthD v j []) t (nthD w i []), h i j]

include hg hg1 in
/-- **Scaling the second vector keeps PropK.** -/
theorem prop_scale_r (t : QP) (v w : List QP) (h : PropK g v w) : PropK g v (w.map (fun a => kmul g a t)) := by
  intro i j
  rw [nth_mapK g n hg hg1 t w j, nth_mapK g n hg hg1 t w i, ← kmul_assoc g n hg hg1 (nthD v i []) (nthD w j []) t,
    ← kmul_assoc g n hg hg1 (nthD v j []) (nthD w i []) t, h i j]

end

end PropScale

#print axioms PropScale.nil_kmul
#print axioms PropScale.nth_mapK
#print axioms PropScale.mul_swap
#print axioms PropScale.prop_symm
#print axioms PropScale.prop_scale_l
#print axioms PropScale.prop_scale_r

/-
  stmt/clay/ProdList — T45C-b5: products of exponentials over lists (GaugeGrp.rmProdExp) as real 2 x 2 matrices.
  rmOne is a unit (one_mul, mul_one, exact at every index); if every factor exp(r X) of the lists has Cauchy entries then
  the product has Cauchy entries (prod_cauchy) and the product over l1 ++ l2 is the product of the two products
  (prod_app).  Hence a list repeated twice gives the square (prod_twice).  Lean 4 core only, no axioms.
-/
import stmt.clay.ExpPt

namespace Open.YangMillsC.ProdList

open LibRat Open.YangMills Open.YangMillsC DetChain LibRing LibCS LibGron LibCauchy Open.YangMillsC.CSBound
  Open.YangMillsC.TanSU2 Open.YangMillsC.Normalize Open.YangMillsC.RMAlg Open.YangMillsC.ExpPt

/-- every factor has Cauchy entries -/
def FacC (l : List (RS × LM)) : Prop := ∀ rX, rX ∈ l → RCm (rmExp 2 rX.1 rX.2)

theorem one_cauchy : RCm rmOne := fun i j _ _ => ⟨cK _, cK _⟩

theorem one_mul_n (A : RM) (i j : Nat) (hi : i < 2) (n : Nat) :
    (rmMul 2 rmOne A i j).1 n = (A i j).1 n ∧ (rmMul 2 rmOne A i j).2 n = (A i j).2 n := by
  rw [mul_re, mul_im]
  rcases lt2 hi with h | h <;> subst h
  · show ratR.add (sub ratR (ratR.mul ratR.one ((A 0 j).1 n)) (ratR.mul ratR.zero ((A 0 j).2 n)))
        (sub ratR (ratR.mul ratR.zero ((A 1 j).1 n)) (ratR.mul ratR.zero ((A 1 j).2 n))) = (A 0 j).1 n ∧
      ratR.add (ratR.add (ratR.mul ratR.one ((A 0 j).2 n)) (ratR.mul ratR.zero ((A 0 j).1 n)))
        (ratR.add (ratR.mul ratR.zero ((A 1 j).2 n)) (ratR.mul ratR.zero ((A 1 j).1 n))) = (A 0 j).2 n
    constructor <;> ((try unfold sub); lib_ring)
  · show ratR.add (sub ratR (ratR.mul ratR.zero ((A 0 j).1 n)) (ratR.mul ratR.zero ((A 0 j).2 n)))
        (sub ratR (ratR.mul ratR.one ((A 1 j).1 n)) (ratR.mul ratR.zero ((A 1 j).2 n))) = (A 1 j).1 n ∧
      ratR.add (ratR.add (ratR.mul ratR.zero ((A 0 j).2 n)) (ratR.mul ratR.zero ((A 0 j).1 n)))
        (ratR.add (ratR.mul ratR.one ((A 1 j).2 n)) (ratR.mul ratR.zero ((A 1 j).1 n))) = (A 1 j).2 n
    constructor <;> ((try unfold sub); lib_ring)

theorem one_mul (A : RM) : rmEq 2 (rmMul 2 rmOne A) A := fun i j hi _ =>
  ⟨eqv_ev ⟨0, fun n _ => (one_mul_n A i j hi n).1⟩, eqv_ev ⟨0, fun n _ => (one_mul_n A i j hi n).2⟩⟩

theorem mul_one_n (A : RM) (i j : Nat) (hj : j < 2) (n : Nat) :
    (rmMul 2 A rmOne i j).1 n = (A i j).1 n ∧ (rmMul 2 A rmOne i j).2 n = (A i j).2 n := by
  rw [mul_re, mul_im]
  rcases lt2 hj with h | h <;> subst h
  · show ratR.add (sub ratR (ratR.mul ((A i 0).1 n) ratR.one) (ratR.mul ((A i 0).2 n) ratR.zero))
        (sub ratR (ratR.mul ((A i 1).1 n) ratR.zero) (ratR.mul ((A i 1).2 n) ratR.zero)) = (A i 0).1 n ∧
      ratR.add (ratR.add (ratR.mul ((A i 0).1 n) ratR.zero) (ratR.mul ((A i 0).2 n) ratR.one))
        (ratR.add (ratR.mul ((A i 1).1 n) ratR.zero) (ratR.mul ((A i 1).2 n) ratR.zero)) = (A i 0).2 n
    constructor <;> ((try unfold sub); lib_ring)
  · show ratR.add (sub ratR (ratR.mul ((A i 0).1 n) ratR.zero) (ratR.mul ((A i 0).2 n) ratR.zero))
        (sub ratR (ratR.mul ((A i 1).1 n) ratR.one) (ratR.mul ((A i 1).2 n) ratR.zero)) = (A i 1).1 n ∧
      ratR.add (ratR.add (ratR.mul ((A i 0).1 n) ratR.zero) (ratR.mul ((A i 0).2 n) ratR.zero))
        (ratR.add (ratR.mul ((A i 1).1 n) ratR.zero) (ratR.mul ((A i 1).2 n) ratR.one)) = (A i 1).2 n
    constructor <;> ((try unfold sub); lib_ring)

theorem mul_one (A : RM) : rmEq 2 (rmMul 2 A rmOne) A := fun i j _ hj =>
  ⟨eqv_ev ⟨0, fun n _ => (mul_one_n A i j hj n).1⟩, eqv_ev ⟨0, fun n _ => (mul_one_n A i j hj n).2⟩⟩

theorem fac_tail {a : RS × LM} {l : List (RS × LM)} (h : FacC (a :: l)) : FacC l :=
  fun rX hm => h rX (List.Mem.tail a hm)

theorem fac_head {r : RS} {X : LM} {l : List (RS × LM)} (h : FacC ((r, X) :: l)) : RCm (rmExp 2 r X) :=
  h (r, X) (List.Mem.head l)

/-- **the product has Cauchy entries** -/
theorem prod_cauchy : ∀ (l : List (RS × LM)), FacC l → RCm (rmProdExp 2 l)
  | [], _ => one_cauchy
  | (r, X) :: l, h => by
    show RCm (rmMul 2 (rmExp 2 r X) (rmProdExp 2 l))
    exact rmMul_cauchy (A := rmExp 2 r X) (B := rmProdExp 2 l) (fac_head h) (prod_cauchy l (fac_tail h))

theorem mem_app {l2 : List (RS × LM)} : ∀ {l1 : List (RS × LM)} {a : RS × LM}, a ∈ l1 ++ l2 → a ∈ l1 ∨ a ∈ l2
  | [], _, h => Or.inr h
  | b :: l, a, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h' => exact (mem_app h').elim (fun x => Or.inl (List.Mem.tail _ x)) Or.inr

theorem fac_app {l1 l2 : List (RS × LM)} (h1 : FacC l1) (h2 : FacC l2) : FacC (l1 ++ l2) := fun rX hm => by
  cases mem_app hm with
  | inl h => exact h1 rX h
  | inr h => exact h2 rX h

/-- **the product over l1 ++ l2** -/
theorem prod_app (l2 : List (RS × LM)) (h2 : FacC l2) : ∀ (l1 : List (RS × LM)), FacC l1 →
    rmEq 2 (rmProdExp 2 (l1 ++ l2)) (rmMul 2 (rmProdExp 2 l1) (rmProdExp 2 l2))
  | [], _ => rmEq_symm (one_mul _)
  | (r, X) :: l, h => by
    have ih := prod_app l2 h2 l (fac_tail h)
    show rmEq 2 (rmMul 2 (rmExp 2 r X) (rmProdExp 2 (l ++ l2))) (rmMul 2 (rmMul 2 (rmExp 2 r X) (rmProdExp 2 l)) (rmProdExp 2 l2))
    exact rmEq_trans (rmMul_congr (fac_head h) (rmMul_cauchy (prod_cauchy l (fac_tail h)) (prod_cauchy l2 h2))
      (rmEq_refl _) ih) (rmEq_symm (rmMul_assoc _ _ _))

/-- **a list twice gives the square** -/
theorem prod_twice (l : List (RS × LM)) (h : FacC l) :
    rmEq 2 (rmProdExp 2 (l ++ l)) (rmMul 2 (rmProdExp 2 l) (rmProdExp 2 l)) := prod_app l h l h

end Open.YangMillsC.ProdList

#print axioms Open.YangMillsC.ProdList.one_cauchy
#print axioms Open.YangMillsC.ProdList.one_mul_n
#print axioms Open.YangMillsC.ProdList.one_mul
#print axioms Open.YangMillsC.ProdList.mul_one_n
#print axioms Open.YangMillsC.ProdList.mul_one
#print axioms Open.YangMillsC.ProdList.fac_tail
#print axioms Open.YangMillsC.ProdList.fac_head
#print axioms Open.YangMillsC.ProdList.prod_cauchy
#print axioms Open.YangMillsC.ProdList.mem_app
#print axioms Open.YangMillsC.ProdList.fac_app
#print axioms Open.YangMillsC.ProdList.prod_app
#print axioms Open.YangMillsC.ProdList.prod_twice

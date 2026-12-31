/-
  ym/BumpTail — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, part 14): the sum of the bump over a large part of the grid
  against the sum over a small part.
    sp_1     Σ over N steps ≤ Σ over the n steps after t, plus N ε, when the other terms are at most ε
    tl_3     **the same in three coordinates, with 3 N³ ε, when a term with any index outside is at most ε**
    co_3     the sum over the grid is at least k³ β when the terms of a cube of k steps are at least β
    rt_3     **so Σ large ≤ (1 + δ) Σ small when 3 N³ ε ≤ δ k³ β**
  For the bump ε is (1 − ρ²)^M and β is (1 − 3 ρ₀²)^M, and N/k does not depend on the step of the grid.  So M can be chosen first.
  The numbers are not chosen here.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.GridCount

namespace BumpTail

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open SU2Char (cN)
open BlockSum GridCmp GridBump BumpIn GridCount

/-- a sum of terms at most ε -/
theorem sN_e (f : Nat → Q) (ε : Q) : ∀ n, (∀ i, i < n → ratO.le (f i) ε) → ratO.le (sN ratR f n) (ratR.mul (cN ratR n) ε)
  | 0, _ => by
    have e : ratR.mul (cN ratR 0) ε = ratR.zero := by
      show ratR.mul ratR.zero ε = ratR.zero
      lib_ring
    rw [e]
    exact ratO.le_refl _
  | n + 1, h => by
    have a := to_sub ratR ratO _ _ (sN_e f ε n (fun i hi => h i (Nat.lt_succ_of_lt hi)))
    have b := to_sub ratR ratO _ _ (h n (Nat.lt_succ_self n))
    show ratO.le (ratR.add (sN ratR f n) (f n)) (ratR.mul (ratR.add ratR.one (cN ratR n)) ε)
    exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ a b) (by lib_ring)

/-- a sum of terms at least β -/
theorem sN_g (f : Nat → Q) (β : Q) : ∀ n, (∀ i, i < n → ratO.le β (f i)) → ratO.le (ratR.mul (cN ratR n) β) (sN ratR f n)
  | 0, _ => by
    have e : ratR.mul (cN ratR 0) β = ratR.zero := by
      show ratR.mul ratR.zero β = ratR.zero
      lib_ring
    rw [e]
    exact ratO.le_refl _
  | n + 1, h => by
    have a := to_sub ratR ratO _ _ (sN_g f β n (fun i hi => h i (Nat.lt_succ_of_lt hi)))
    have b := to_sub ratR ratO _ _ (h n (Nat.lt_succ_self n))
    show ratO.le (ratR.mul (ratR.add ratR.one (cN ratR n)) β) (ratR.add (sN ratR f n) (f n))
    exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ a b) (by lib_ring)

/-- **one coordinate** -/
theorem sp_1 (f : Nat → Q) (ε : Q) (e0 : ratO.le ratR.zero ε) (t n r : Nat) (h1 : ∀ i, i < t → ratO.le (f i) ε) (h2 : ∀ i, i < r → ratO.le (f (t + n + i)) ε) :
    ratO.le (sN ratR f (t + n + r)) (ratR.add (sN ratR (fun i => f (t + i)) n) (ratR.mul (cN ratR (t + n + r)) ε)) := by
  rw [sN_ad, sN_ad, SU2Char.cN_add, SU2Char.cN_add]
  have a := to_sub ratR ratO _ _ (sN_e f ε t h1)
  have b := to_sub ratR ratO _ _ (sN_e (fun i => f (t + n + i)) ε r h2)
  have c := ratO.mul_nonneg _ _ (cn_nn n) e0
  exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ a b) c) (by lib_ring)

section
variable (F : Nat → Nat → Nat → Q) (ε : Q) (e0 : ratO.le ratR.zero ε) (t n r : Nat)

/-- the index i is outside the n steps after t -/
def Ot (i : Nat) : Prop := i < t ∨ ∃ k, k < r ∧ i = t + n + k

variable (h1 : ∀ a b c, Ot t n r a → b < t + n + r → c < t + n + r → ratO.le (F a b c) ε) (h2 : ∀ a b c, a < t + n + r → Ot t n r b → c < t + n + r → ratO.le (F a b c) ε)
  (h3 : ∀ a b c, a < t + n + r → b < t + n + r → Ot t n r c → ratO.le (F a b c) ε)

theorem in_r (i : Nat) (h : i < n) : t + i < t + n + r := Nat.lt_of_lt_of_le (Nat.add_lt_add_left h t) (Nat.le_add_right _ r)

theorem sp_o (f : Nat → Q) (δ : Q) (d0 : ratO.le ratR.zero δ) (h : ∀ i, Ot t n r i → ratO.le (f i) δ) :
    ratO.le (sN ratR f (t + n + r)) (ratR.add (sN ratR (fun i => f (t + i)) n) (ratR.mul (cN ratR (t + n + r)) δ)) :=
  sp_1 f δ d0 t n r (fun i hi => h i (Or.inl hi)) (fun i hi => h _ (Or.inr ⟨i, hi, rfl⟩))

include e0 h1 h2 h3 in
/-- **three coordinates** -/
theorem tl_3 : ratO.le (GridCmp.s3 ratR F (t + n + r)) (ratR.add (GridCmp.s3 ratR (fun a b c => F (t + a) (t + b) (t + c)) n)
    (ratR.add (cu (t + n + r) ε) (ratR.add (cu (t + n + r) ε) (cu (t + n + r) ε)))) := by
  have nN : ratO.le (cN ratR n) (cN ratR (t + n + r)) := cn_le (Nat.le_trans (Nat.le_add_left n t) (Nat.le_add_right _ r))
  have N0 := cn_nn (t + n + r)
  have E1 := ratO.mul_nonneg _ _ N0 e0
  have E2 := ratO.mul_nonneg _ _ N0 E1
  -- the last coordinate
  have k3 : ∀ a b, a < t + n + r → b < t + n + r → ratO.le (sN ratR (fun c => F a b c) (t + n + r)) (ratR.add (sN ratR (fun c => F a b (t + c)) n) (ratR.mul (cN ratR (t + n + r)) ε)) := fun a b ha hb =>
    sp_o t n r (fun c => F a b c) ε e0 (fun c hc => h3 a b c ha hb hc)
  -- the last two
  have k2 : ∀ a, a < t + n + r → ratO.le (sN ratR (fun b => sN ratR (fun c => F a b c) (t + n + r)) (t + n + r))
      (ratR.add (sN ratR (fun b => sN ratR (fun c => F a (t + b) (t + c)) n) n)
        (ratR.add (ratR.mul (cN ratR (t + n + r)) (ratR.mul (cN ratR (t + n + r)) ε)) (ratR.mul (cN ratR (t + n + r)) (ratR.mul (cN ratR (t + n + r)) ε)))) := fun a ha => by
    have u := sp_o t n r (fun b => sN ratR (fun c => F a b c) (t + n + r)) _ E1 (fun b hb => sN_e _ ε _ (fun c hc => h2 a b c ha hb hc))
    have v := sN_mo ratR ratO _ (fun b => ratR.add (sN ratR (fun c => F a (t + b) (t + c)) n) (ratR.mul (cN ratR (t + n + r)) ε)) n (fun b hb => k3 a (t + b) ha (in_r t n r b hb))
    rw [sN_ac] at v
    have w := ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ nN) E1
    exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ u) (to_sub ratR ratO _ _ v)) w) (by lib_ring)
  have u := sp_o t n r (fun a => sN ratR (fun b => sN ratR (fun c => F a b c) (t + n + r)) (t + n + r)) _ E2
    (fun a ha => sN_e _ _ _ (fun b hb => sN_e _ ε _ (fun c hc => h1 a b c ha hb hc)))
  have v := sN_mo ratR ratO _ (fun a => ratR.add (sN ratR (fun b => sN ratR (fun c => F (t + a) (t + b) (t + c)) n) n)
    (ratR.add (ratR.mul (cN ratR (t + n + r)) (ratR.mul (cN ratR (t + n + r)) ε)) (ratR.mul (cN ratR (t + n + r)) (ratR.mul (cN ratR (t + n + r)) ε)))) n (fun a ha => k2 (t + a) (in_r t n r a ha))
  rw [sN_ac] at v
  have w := ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ nN) (nn_add ratR ratO _ _ E2 E2)
  have u' := to_sub ratR ratO _ _ u
  have v' := to_sub ratR ratO _ _ v
  unfold cu
  change ratO.le (sN ratR (fun a => sN ratR (fun b => sN ratR (fun c => F a b c) (t + n + r)) (t + n + r)) (t + n + r))
    (ratR.add (sN ratR (fun a => sN ratR (fun b => sN ratR (fun c => F (t + a) (t + b) (t + c)) n) n) n) _)
  generalize sN ratR (fun a => sN ratR (fun b => sN ratR (fun c => F a b c) (t + n + r)) (t + n + r)) (t + n + r) = A at u' ⊢
  generalize sN ratR (fun a => sN ratR (fun b => sN ratR (fun c => F (t + a) b c) (t + n + r)) (t + n + r)) n = B at u' v'
  generalize sN ratR (fun a => sN ratR (fun b => sN ratR (fun c => F (t + a) (t + b) (t + c)) n) n) n = C at v' ⊢
  exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ u' v') w) (by lib_ring)
end

/-- **the points near the centre** -/
theorem co_3 (F : Nat → Nat → Nat → Q) (F0 : ∀ a b c, ratO.le ratR.zero (F a b c)) (β : Q) (t k r : Nat)
    (h : ∀ a b c, a < k → b < k → c < k → ratO.le β (F (t + a) (t + b) (t + c))) : ratO.le (cu k β) (GridCmp.s3 ratR F (t + k + r)) := by
  refine ratO.le_trans _ _ _ ?_ (s3_in F F0 t t t k r r r _ rfl rfl rfl)
  exact sN_g _ _ k (fun a ha => sN_g _ _ k (fun b hb => sN_g _ _ k (fun c hc => h a b c ha hb hc)))

/-- **the two sums differ by the factor 1 + δ** -/
theorem rt_3 (F : Nat → Nat → Nat → Q) (F0 : ∀ a b c, ratO.le ratR.zero (F a b c)) (ε β δ : Q) (e0 : ratO.le ratR.zero ε) (d0 : ratO.le ratR.zero δ) (t n r t' k r' : Nat)
    (e : t' + k + r' = n)
    (h1 : ∀ a b c, Ot t n r a → b < t + n + r → c < t + n + r → ratO.le (F a b c) ε) (h2 : ∀ a b c, a < t + n + r → Ot t n r b → c < t + n + r → ratO.le (F a b c) ε)
    (h3 : ∀ a b c, a < t + n + r → b < t + n + r → Ot t n r c → ratO.le (F a b c) ε)
    (h : ∀ a b c, a < k → b < k → c < k → ratO.le β (F (t + (t' + a)) (t + (t' + b)) (t + (t' + c))))
    (hs : ratO.le (ratR.add (cu (t + n + r) ε) (ratR.add (cu (t + n + r) ε) (cu (t + n + r) ε))) (ratR.mul δ (cu k β))) :
    ratO.le (GridCmp.s3 ratR F (t + n + r)) (ratR.mul (ratR.add ratR.one δ) (GridCmp.s3 ratR (fun a b c => F (t + a) (t + b) (t + c)) n)) := by
  have a := to_sub ratR ratO _ _ (tl_3 F ε e0 t n r h1 h2 h3)
  have b := co_3 (fun a b c => F (t + a) (t + b) (t + c)) (fun _ _ _ => F0 _ _ _) β t' k r' h
  rw [e] at b
  have c := ratO.mul_nonneg _ _ d0 (to_sub ratR ratO _ _ b)
  exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ a (to_sub ratR ratO _ _ hs)) c) (by lib_ring)

end BumpTail
#print axioms BumpTail.sN_e
#print axioms BumpTail.sN_g
#print axioms BumpTail.sp_1
#print axioms BumpTail.sp_o
#print axioms BumpTail.tl_3
#print axioms BumpTail.co_3
#print axioms BumpTail.rt_3
#print axioms BumpTail.in_r

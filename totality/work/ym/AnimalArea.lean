/-
  ym/AnimalArea — T27, cycle 49 (area law for ℤ₂, lattice-animal count, final): an explicit strong-coupling area-law bound.
  For t ≥ 0, a loop n, plaquettes P with every link in ≤ D plaquettes and every plaquette on ≤ w links, and A_min a lower
  bound for the size of every surface C ⊆ P with ∂C = n (hmin), the Wilson correlator satisfies
      G_W(P) ≤ ( Σ_{A = 0}^{|P|} 2^(D(|supp n| + wA) + 1) · [A ≥ A_min] t^A ) · G_0(P).
  With StrongZ2.wilson_le_surfaces this gives ⟨W⟩ ≤ 2^(D|supp n|+1) Σ_{A ≥ A_min} (2^(Dw) t)^A, volume-independent:
  for 2^(Dw) t < 1 the loop expectation decays exponentially in the minimal area.
    gA, GM_le_gA      a surface term is ≤ [A ≥ A_min] t^A
    sum_mono          pointwise ≤ on a list ⇒ ≤ of sums
    animal_sum_g      the injection with the weight gA
    nsm, sum_map_pair, sum_bindL     evaluation of the code-set sum
    len_masks2, upTo_le             |upTo M| ≤ 2^(M+1)
    nsm_mono, area_bound            the bound
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.AnimalSum

namespace AnimalArea

open YMChain LinkIntegral GKS StrongZ2 S2cMask S2cComp S2cIter S2cSplit S2cDec S2cIdem S2cFinal AnimalInj AnimalDeg AnimalSupp
  AnimalCode AnimalSum

section Main
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def gA (Amin : Nat) (t : R) (A : Nat) : R := if Amin ≤ A then pwR K t A else K.zero

theorem gA_nn (h1 : O.le K.zero K.one) (Amin : Nat) (t : R) (ht : O.le K.zero t) (A : Nat) : O.le K.zero (gA K Amin t A) := by
  show O.le K.zero (if Amin ≤ A then pwR K t A else K.zero)
  by_cases h : Amin ≤ A
  · rw [FiniteRecChain.ite_pos' _ _ h]; exact pw_nn K O h1 t ht A
  · rw [FiniteRecChain.ite_neg' _ _ h]; exact O.le_refl _

theorem GM_le_gA (h1 : O.le K.zero K.one) (Amin : Nat) (t : R) (ht : O.le K.zero t) (n : List Nat) (P : List (List Nat))
    (C : List Bool) (hm : P.length = C.length) (hmin : evenAll (selS n P C) = true → Amin ≤ cnt C) :
    O.le (GM K t n P C) (gA K Amin t (cnt C)) := by
  rw [GM_eq K t n P C hm]
  show O.le (K.mul (pwR K t (cnt C)) (if evenAll (selS n P C) = true then K.one else K.zero)) _
  by_cases he : evenAll (selS n P C) = true
  · rw [FiniteRecChain.ite_pos' _ _ he, K.mul_comm, K.one_mul]
    show O.le _ (if Amin ≤ cnt C then pwR K t (cnt C) else K.zero)
    rw [FiniteRecChain.ite_pos' _ _ (hmin he)]
    exact O.le_refl _
  · rw [FiniteRecChain.ite_neg' _ _ he, DetChain.mul_zero K]
    exact gA_nn K O h1 Amin t ht _

theorem sum_mono {A : Type} (f g : A → R) : ∀ l : List A, (∀ x, memL x l → O.le (f x) (g x)) → O.le (sumK K f l) (sumK K g l)
  | [], _ => O.le_refl _
  | x :: l, h => O.add_le_add _ _ _ _ (h x (Or.inl rfl)) (sum_mono f g l (fun y hy => h y (Or.inr hy)))

theorem animal_sum_g (h1 : O.le K.zero K.one) (Amin : Nat) (t : R) (ht : O.le K.zero t) (P : List (List Nat)) (n : List Nat)
    (D w : Nat) (hD : allLe (degV P) D) (hw : allQ P w) :
    O.le (sumK K (fun C => gA K Amin t (cnt C)) (filt (conn P n) (masks P.length)))
      (sumK K (fun y => gA K Amin t y.1) (codeSet P n D w)) := by
  have hconn : ∀ C, memL C (filt (conn P n) (masks P.length)) → P.length = C.length ∧ (iter P C n P.length).1 = C := by
    intro C hC
    have r := mem_filt_inv _ C _ hC
    exact ⟨(len_masks _ C r.1).symm, of_decide_eq_true r.2⟩
  refine InjSum.inj_le K O (fun y : Nat × List Bool => gA K Amin t y.1) (fun y => gA_nn K O h1 Amin t ht y.1)
    (fun C => (cnt C, code P C n)) _ _ (distinct_filt _ _ (distinct_masks _)) ?_ ?_
  · intro C hC
    obtain ⟨hm, hc⟩ := hconn C hC
    have hA : cnt C ≤ P.length := by rw [hm]; exact AnimalSum.cnt_le_len C
    exact mem_bindL _ (cnt C, code P C n) (cnt C)
      (mem_map (fun b => (cnt C, b)) (code P C n) _ (mem_upTo _ _ (code_short P C n D w hm hD hw hc)))
      _ (mem_rangeL _ _ hA)
  · intro C C' hC hC' e
    obtain ⟨hm, hc⟩ := hconn C hC
    obtain ⟨hm', hc'⟩ := hconn C' hC'
    exact code_inj P n C C' hm hm' hc hc' (congrArg (fun y : Nat × List Bool => y.2) e)

def nsm : Nat → R → R
  | 0, _ => K.zero
  | k + 1, x => K.add x (nsm k x)

theorem sum_map_pair (g : Nat → R) (A : Nat) : ∀ l : List (List Bool),
    sumK K (fun y : Nat × List Bool => g y.1) (l.map (fun b => (A, b))) = nsm K l.length (g A)
  | [] => rfl
  | _ :: l => by
    show K.add (g A) (sumK K (fun y : Nat × List Bool => g y.1) (l.map (fun b => (A, b)))) = K.add (g A) (nsm K l.length (g A))
    rw [sum_map_pair g A l]

theorem sum_bindL (g : Nat → R) (L : Nat → Nat) : ∀ as : List Nat,
    sumK K (fun y : Nat × List Bool => g y.1) (bindL as (fun A => (upTo (L A)).map (fun b => (A, b)))) =
      sumK K (fun A => nsm K (upTo (L A)).length (g A)) as
  | [] => rfl
  | A :: as => by
    show sumK K (fun y : Nat × List Bool => g y.1) ((upTo (L A)).map (fun b => (A, b)) ++ bindL as (fun A => (upTo (L A)).map (fun b => (A, b)))) = _
    rw [sumK_append, sum_map_pair, sum_bindL g L as]; rfl

theorem nsm_mono (x : R) (hx : O.le K.zero x) : ∀ a b : Nat, a ≤ b → O.le (nsm K a x) (nsm K b x)
  | 0, 0, _ => O.le_refl _
  | 0, b + 1, _ => by
    have := O.add_le_add _ _ _ _ hx (nsm_mono x hx 0 b (Nat.zero_le b))
    rw [K.zero_add] at this; exact this
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => O.add_le_add _ _ _ _ (O.le_refl x) (nsm_mono x hx a b (Nat.le_of_succ_le_succ h))

end Main

theorem len_map2 {A B : Type} (f : A → B) : ∀ l : List A, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_map2 f l)

theorem len_masks2 : ∀ k, (masks k).length = 2 ^ k
  | 0 => rfl
  | k + 1 => by
    show ((masks k).map (fun m => false :: m) ++ (masks k).map (fun m => true :: m)).length = 2 ^ k * 2
    rw [AnimalLen.len_app, len_map2, len_map2, len_masks2 k]
    generalize 2 ^ k = u
    lib_nat

theorem upTo_le : ∀ M, (upTo M).length ≤ 2 ^ (M + 1)
  | 0 => Nat.le_succ 1
  | M + 1 => by
    show (masks (M + 1) ++ upTo M).length ≤ 2 ^ (M + 1) * 2
    rw [AnimalLen.len_app, len_masks2]
    have h := Nat.add_le_add_left (upTo_le M) (2 ^ (M + 1))
    have e : 2 ^ (M + 1) + 2 ^ (M + 1) = 2 ^ (M + 1) * 2 := by
      generalize 2 ^ (M + 1) = u
      lib_nat
    rw [← e]; exact h

section Final
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- **Strong-coupling area law for ℤ₂ lattice gauge theory, explicit constants, any dimension.** -/
theorem area_bound (h1 : O.le K.zero K.one) (t : R) (ht : O.le K.zero t) (n : List Nat) (P : List (List Nat)) (D w Amin : Nat)
    (hD : allLe (degV P) D) (hw : allQ P w)
    (hmin : ∀ C : List Bool, P.length = C.length → evenAll (selS n P C) = true → Amin ≤ cnt C) :
    O.le (G K t n P)
      (K.mul (sumK K (fun A => nsm K (2 ^ (D * (nz n + w * A) + 1)) (gA K Amin t A)) (rangeL P.length)) (G K t [] P)) := by
  have hG0 : O.le K.zero (G K t [] P) := by
    rw [G_eq K t P []]
    exact InjSum.sum_nn K O _ (fun m => GM_nn' K O h1 t ht [] P m) _
  refine O.le_trans _ _ _ (s2c K O h1 t ht n P) (O.mul_le_mul_right _ _ _ ?_ hG0)
  have s1 : O.le (sumK K (fun C => GM K t n P C) (filt (conn P n) (masks P.length)))
      (sumK K (fun C => gA K Amin t (cnt C)) (filt (conn P n) (masks P.length))) := by
    apply sum_mono K O
    intro C hC
    have hm : P.length = C.length := (len_masks _ C (mem_filt_inv _ C _ hC).1).symm
    exact GM_le_gA K O h1 Amin t ht n P C hm (hmin C hm)
  have s2 := animal_sum_g K O h1 Amin t ht P n D w hD hw
  have s3 : sumK K (fun y => gA K Amin t y.1) (codeSet P n D w) =
      sumK K (fun A => nsm K (upTo (D * (nz n + w * A))).length (gA K Amin t A)) (rangeL P.length) :=
    sum_bindL K (gA K Amin t) (fun A => D * (nz n + w * A)) _
  have s4 := sum_mono K O (fun A => nsm K (upTo (D * (nz n + w * A))).length (gA K Amin t A))
    (fun A => nsm K (2 ^ (D * (nz n + w * A) + 1)) (gA K Amin t A)) (rangeL P.length)
    (fun A _ => nsm_mono K O _ (gA_nn K O h1 Amin t ht A) _ _ (upTo_le _))
  rw [s3] at s2
  exact O.le_trans _ _ _ s1 (O.le_trans _ _ _ s2 s4)

end Final

end AnimalArea

#print axioms AnimalArea.gA
#print axioms AnimalArea.gA_nn
#print axioms AnimalArea.GM_le_gA
#print axioms AnimalArea.sum_mono
#print axioms AnimalArea.animal_sum_g
#print axioms AnimalArea.nsm
#print axioms AnimalArea.sum_map_pair
#print axioms AnimalArea.sum_bindL
#print axioms AnimalArea.nsm_mono
#print axioms AnimalArea.len_map2
#print axioms AnimalArea.len_masks2
#print axioms AnimalArea.upTo_le
#print axioms AnimalArea.area_bound

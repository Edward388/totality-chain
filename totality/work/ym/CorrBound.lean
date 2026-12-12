/-
  ym/CorrBound — T27, cycle 88 (correlation decay, step 9): **the connected-correlation bound**.
  For plaquettes p, q (as link vectors of length L), all plaquettes of P of length L, 0 ≤ t ≤ 1, Z = G_0(P):
      G_{p+q} · Z ≤ G_p · G_q + Z² · Σ_{C connected from p, reaching q} t^|C|
  i.e.  ⟨U_p U_q⟩ − ⟨U_p⟩⟨U_q⟩ ≤ Σ_{C connected from p whose support meets q} t^|C|.
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.CorrInj

namespace CorrBound

open YMChain LinkIntegral GKS StrongZ2 S2cMask S2cComp S2cIter S2cSplit S2cDec S2cIdem S2cFinal AnimalSum AnimalArea
  MaskRestr CompUnion RevInj MonoSub OffPart GBounds CorrInj CorrFact WilsonArea

section Main
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem sum_pairs_gen (t : R) (P : List (List Nat)) (p : List Nat) (a : List Bool → R) (nf : List Bool → List Nat) :
    sumK K (fun x => K.mul (a x.1) (GM K t (nf x.1) P x.2)) (pairs P p) =
      sumK K (fun C => K.mul (a C) (GA K t (nf C) P (allow P C (spf P p C)))) (filt (conn P p) (masks P.length)) := by
  show sumK K _ (bindL (filt (conn P p) (masks P.length)) _) = _
  generalize filt (conn P p) (masks P.length) = Cs
  induction Cs with
  | nil => rfl
  | cons C Cs ih =>
    show sumK K _ (_ ++ _) = K.add _ _
    rw [sumK_append, ih, sumK_map]
    congr 1
    show sumK K (fun R => K.mul (a C) (GM K t (nf C) P R)) (filt _ (masks P.length)) =
      K.mul (a C) (sumK K (fun m => if leBb m (allow P C (spf P p C)) = true then GM K t (nf C) P m else K.zero) (masks P.length))
    rw [mul_sumK, sumK_filt]
    apply sumK_ext; intro m
    cases leBb m (allow P C (spf P p C))
    · exact (DetChain.mul_zero K _).symm
    · rfl

theorem sumK_mul_r {A : Type} (f : A → R) (c : R) (l : List A) : K.mul (sumK K f l) c = sumK K (fun a => K.mul (f a) c) l := by
  rw [K.mul_comm, mul_sumK]
  exact sumK_ext K _ _ (fun a => K.mul_comm c (f a)) l

theorem ite_nn (b : Bool) (x : R) (hx : O.le K.zero x) : O.le K.zero (if b = true then x else K.zero) := by
  cases b
  · exact O.le_refl _
  · exact hx

theorem ite_nn' (b : Bool) (x : R) (hx : O.le K.zero x) : O.le K.zero (if b = true then K.zero else x) := by
  cases b
  · exact hx
  · exact O.le_refl _

def missC (P : List (List Nat)) (p q : List Nat) (C : List Bool) : Bool := avB (spf P p C) q

theorem Cs_info (P : List (List Nat)) (p : List Nat) (C : List Bool) (hC : memL C (filt (conn P p) (masks P.length))) :
    P.length = C.length := (len_masks _ C (mem_filt_inv _ C _ hC).1).symm

/-- **Part A (p's component misses q): Σ_S [miss] GM_{p+q}(S) · Z ≤ G_p G_q.** -/
theorem partA (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (ht1 : O.le t K.one) (L : Nat)
    (p q : List Nat) (hq : q.length = L) (P : List (List Nat)) (hP : ∀ r, memL r P → r.length = L) :
    O.le (K.mul (sumK K (fun S => if avB (iter P S p P.length).2 q = true then GM K t (zadd p q) P S else K.zero) (masks P.length))
      (G K t (zl L) P)) (K.mul (G K t p P) (G K t q P)) := by
  let gA := fun x : List Bool × List Bool => K.mul (if missC P p q x.1 = true then GM K t p P x.1 else K.zero) (GM K t q P x.2)
  have gA_nn : ∀ x, O.le K.zero (gA x) := fun x =>
    O.mul_nonneg _ _ (ite_nn K O _ _ (GM_nn' K O h1 t ht0 p P x.1)) (GM_nn' K O h1 t ht0 q P x.2)
  have s1 : sumK K (fun S => if avB (iter P S p P.length).2 q = true then GM K t (zadd p q) P S else K.zero) (masks P.length) =
      sumK K (fun S => gA (phiS P p S)) (masks P.length) := by
    apply sumK_ext_mem K; intro S hS
    have hm : P.length = S.length := (len_masks _ S hS).symm
    show _ = K.mul (if avB (spf P p (phiS P p S).1) q = true then _ else K.zero) _
    rw [sp_eq P p S hm]
    cases hv : avB (iter P S p P.length).2 q
    · exact (DetChain.zero_mul' K _).symm
    · exact GM_fact2 K t p q P S hm (avB_ok _ _ hv)
  have s2 := InjSum.inj_le K O gA gA_nn (phiS P p) (masks P.length) (pairs P p) (distinct_masks _) (fun S hS => phi_mem P p S hS)
    (fun S S' hS hS' e => phi_inj P p S S' hS hS' e)
  rw [← s1] at s2
  have s3 : sumK K gA (pairs P p) = sumK K (fun C => K.mul (if missC P p q C = true then GM K t p P C else K.zero)
      (G K t q (selP P (allow P C (spf P p C))))) (filt (conn P p) (masks P.length)) := by
    rw [show sumK K gA (pairs P p) = _ from sum_pairs_gen K t P p (fun C => if missC P p q C = true then GM K t p P C else K.zero) (fun _ => q)]
    apply sumK_ext_mem K; intro C hC
    rw [GA_eq K t P _ q (len_allow P C _ (Cs_info P p C hC)).symm]
  rw [s3] at s2
  have z0 : O.le K.zero (G K t (zl L) P) := G_nn K O h1 t ht0 P (zl L)
  refine O.le_trans _ _ _ (O.mul_le_mul_right _ _ _ s2 z0) ?_
  rw [sumK_mul_r]
  have s4 : ∀ C, memL C (filt (conn P p) (masks P.length)) →
      O.le (K.mul (K.mul (if missC P p q C = true then GM K t p P C else K.zero) (G K t q (selP P (allow P C (spf P p C))))) (G K t (zl L) P))
        (K.mul (K.mul (GM K t p P C) (GA K t [] P (allow P C (spf P p C)))) (G K t q P)) := by
    intro C hC
    have hl := Cs_info P p C hC
    have hA : P.length = (allow P C (spf P p C)).length := (len_allow P C _ hl).symm
    have mg := mono_G K O h1 h10 t ht0 ht1 L q hq P hP (allow P C (spf P p C)) hA
    rw [GA_eq K t P _ [] hA, ← G_zl K t L (selP P (allow P C (spf P p C)))]
    have a0 := ite_nn K O (missC P p q C) _ (GM_nn' K O h1 t ht0 p P C)
    have aC : O.le (if missC P p q C = true then GM K t p P C else K.zero) (GM K t p P C) := by
      cases missC P p q C
      · exact GM_nn' K O h1 t ht0 p P C
      · exact O.le_refl _
    rw [K.mul_assoc, K.mul_assoc]
    have b0 : O.le K.zero (K.mul (G K t (zl L) (selP P (allow P C (spf P p C)))) (G K t q P)) :=
      O.mul_nonneg _ _ (G_nn K O h1 t ht0 _ _) (G_nn K O h1 t ht0 _ _)
    refine O.le_trans _ _ _ ?_ (O.mul_le_mul_right _ _ _ aC b0)
    rw [K.mul_comm (if missC P p q C = true then GM K t p P C else K.zero), K.mul_comm (if missC P p q C = true then GM K t p P C else K.zero)]
    exact O.mul_le_mul_right _ _ _ mg a0
  refine O.le_trans _ _ _ (sum_mono K O _ _ _ s4) ?_
  rw [← sumK_mul_r]
  exact O.mul_le_mul_right _ _ _ (rev_le K O h1 t ht0 P p) (G_nn K O h1 t ht0 P q)

/-- **Part B (p's component reaches q): Σ_S [reach] GM_{p+q}(S) · Z ≤ Z² · Σ_{C reaching} t^|C|.** -/
theorem partB (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (ht1 : O.le t K.one) (L : Nat)
    (p q : List Nat) (hq : q.length = L) (P : List (List Nat)) (hP : ∀ r, memL r P → r.length = L) :
    O.le (K.mul (sumK K (fun S => if avB (iter P S p P.length).2 q = true then K.zero else GM K t (zadd p q) P S) (masks P.length))
      (G K t (zl L) P))
      (K.mul (K.mul (G K t (zl L) P) (G K t (zl L) P))
        (sumK K (fun C => if missC P p q C = true then K.zero else pwR K t (cnt C)) (filt (conn P p) (masks P.length)))) := by
  let gB := fun x : List Bool × List Bool => K.mul (if missC P p q x.1 = true then K.zero else pwR K t (cnt x.1))
    (GM K t (offv (spf P p x.1) q) P x.2)
  have gB_nn : ∀ x, O.le K.zero (gB x) := fun x =>
    O.mul_nonneg _ _ (ite_nn' K O _ _ (pw_nn K O h1 t ht0 _)) (GM_nn' K O h1 t ht0 _ P x.2)
  have s1 : O.le (sumK K (fun S => if avB (iter P S p P.length).2 q = true then K.zero else GM K t (zadd p q) P S) (masks P.length))
      (sumK K (fun S => gB (phiS P p S)) (masks P.length)) := by
    apply sum_mono K O; intro S hS
    have hm : P.length = S.length := (len_masks _ S hS).symm
    show O.le _ (K.mul (if avB (spf P p (phiS P p S).1) q = true then K.zero else _) (GM K t (offv (spf P p (phiS P p S).1) q) P _))
    rw [sp_eq P p S hm]
    cases avB (iter P S p P.length).2 q
    · exact GM_reach K O h1 t ht0 p q P S hm
    · show O.le K.zero (K.mul K.zero _)
      rw [DetChain.zero_mul' K]; exact O.le_refl _
  have s2 := InjSum.inj_le K O gB gB_nn (phiS P p) (masks P.length) (pairs P p) (distinct_masks _) (fun S hS => phi_mem P p S hS)
    (fun S S' hS hS' e => phi_inj P p S S' hS hS' e)
  have s3 : sumK K gB (pairs P p) = sumK K (fun C => K.mul (if missC P p q C = true then K.zero else pwR K t (cnt C))
      (G K t (offv (spf P p C) q) (selP P (allow P C (spf P p C))))) (filt (conn P p) (masks P.length)) := by
    rw [show sumK K gB (pairs P p) = _ from sum_pairs_gen K t P p (fun C => if missC P p q C = true then K.zero else pwR K t (cnt C))
      (fun C => offv (spf P p C) q)]
    apply sumK_ext_mem K; intro C hC
    rw [GA_eq K t P _ _ (len_allow P C _ (Cs_info P p C hC)).symm]
  rw [s3] at s2
  have s4 : O.le (sumK K (fun C => K.mul (if missC P p q C = true then K.zero else pwR K t (cnt C))
      (G K t (offv (spf P p C) q) (selP P (allow P C (spf P p C))))) (filt (conn P p) (masks P.length)))
      (K.mul (sumK K (fun C => if missC P p q C = true then K.zero else pwR K t (cnt C)) (filt (conn P p) (masks P.length)))
        (G K t (zl L) P)) := by
    rw [sumK_mul_r]
    apply sum_mono K O; intro C hC
    have hA : P.length = (allow P C (spf P p C)).length := (len_allow P C _ (Cs_info P p C hC)).symm
    have hS : ∀ r, memL r (selP P (allow P C (spf P p C))) → r.length = L := fun r hr => hP r (mem_selP P _ r hr)
    have g1 := G_le K O h1 h10 t ht0 ht1 L (offv (spf P p C) q) ((len_offv _ q).trans hq) _ hS
    have g2 := G0_sub K O h1 t ht0 P _ hA (zl L)
    rw [K.mul_comm (if missC P p q C = true then K.zero else pwR K t (cnt C)), K.mul_comm (if missC P p q C = true then K.zero else pwR K t (cnt C))]
    exact O.mul_le_mul_right _ _ _ (O.le_trans _ _ _ g1 g2) (ite_nn' K O _ _ (pw_nn K O h1 t ht0 _))
  have z0 : O.le K.zero (G K t (zl L) P) := G_nn K O h1 t ht0 P (zl L)
  refine O.le_trans _ _ _ (O.mul_le_mul_right _ _ _ (O.le_trans _ _ _ s1 (O.le_trans _ _ _ s2 s4)) z0) ?_
  generalize sumK K (fun C => if missC P p q C = true then K.zero else pwR K t (cnt C)) (filt (conn P p) (masks P.length)) = X
  generalize G K t (zl L) P = Z
  rw [K.mul_assoc, K.mul_comm (K.mul Z Z) X]
  exact O.le_refl _

/-- **Connected correlation: G_{p+q} · Z ≤ G_p · G_q + Z² · Σ_{C connected from p, reaching q} t^|C|.** -/
theorem corr_bound (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (ht1 : O.le t K.one) (L : Nat)
    (p q : List Nat) (hq : q.length = L) (P : List (List Nat)) (hP : ∀ r, memL r P → r.length = L) :
    O.le (K.mul (G K t (zadd p q) P) (G K t (zl L) P))
      (K.add (K.mul (G K t p P) (G K t q P)) (K.mul (K.mul (G K t (zl L) P) (G K t (zl L) P))
        (sumK K (fun C => if missC P p q C = true then K.zero else pwR K t (cnt C)) (filt (conn P p) (masks P.length))))) := by
  have split : G K t (zadd p q) P = K.add
      (sumK K (fun S => if avB (iter P S p P.length).2 q = true then GM K t (zadd p q) P S else K.zero) (masks P.length))
      (sumK K (fun S => if avB (iter P S p P.length).2 q = true then K.zero else GM K t (zadd p q) P S) (masks P.length)) := by
    rw [G_eq K t P (zadd p q), ← sumK_add]
    apply sumK_ext; intro S
    cases avB (iter P S p P.length).2 q
    · exact (K.zero_add _).symm
    · exact (DetChain.add_zero' K _).symm
  rw [split, K.mul_comm, K.distrib, K.mul_comm _ (sumK K _ _), K.mul_comm _ (sumK K _ _)]
  exact O.add_le_add _ _ _ _ (partA K O h1 h10 t ht0 ht1 L p q hq P hP) (partB K O h1 h10 t ht0 ht1 L p q hq P hP)

end Main

end CorrBound
#print axioms CorrBound.sum_pairs_gen
#print axioms CorrBound.sumK_mul_r
#print axioms CorrBound.ite_nn
#print axioms CorrBound.ite_nn'
#print axioms CorrBound.missC
#print axioms CorrBound.Cs_info
#print axioms CorrBound.partA
#print axioms CorrBound.partB
#print axioms CorrBound.corr_bound

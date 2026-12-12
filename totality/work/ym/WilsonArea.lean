/-
  ym/WilsonArea — T27, cycle 50: **the ℤ₂ Wilson-loop area law, stated for ⟨W⟩ = N_W / Z**.
      N_W(P) ≤ B · Z(P),   B = Σ_{A=0}^{|P|} 2^(D(|supp W| + wA) + 1) [A ≥ A_min] t^A
  for t ≥ 0, links L, a loop W on L links, plaquettes on L links, each link in ≤ D plaquettes, each plaquette on ≤ w links, and
  A_min ≤ the size of every surface spanning W. N_W is the unnormalised Wilson-loop sum and Z = N_∅ the partition function.
    evenAll_zl, G_zl     the closed-surface sum does not see the zero vector
    wilson_area_law      the bound
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.AnimalArea

namespace WilsonArea

open YMChain LinkIntegral GKS StrongZ2 S2cMask S2cComp S2cSplit S2cDec S2cFinal AnimalDeg AnimalSupp AnimalSum AnimalArea

theorem evenAll_zl : ∀ (L : Nat) (x : List Nat), evenAll (zadd x (zl L)) = evenAll x
  | 0, x => by rw [show zl 0 = [] from rfl, zadd_nil_r]
  | L + 1, [] => even_zl (L + 1)
  | L + 1, a :: x => by
    show (parity (a + 0) && evenAll (zadd x (zl L))) = (parity a && evenAll x)
    rw [evenAll_zl L x]; rfl

section Main
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem G_zl (t : R) (L : Nat) (P : List (List Nat)) : G K t (zl L) P = G K t [] P := by
  rw [G_eq K t P (zl L), G_eq K t P []]
  apply sumK_ext_mem K
  intro m hm
  have hl : P.length = m.length := (len_masks _ m hm).symm
  rw [GM_eq K t (zl L) P m hl, GM_eq K t [] P m hl]
  have e : selS (zl L) P m = zadd (selS [] P m) (zl L) := selS_shift [] (zl L) P m
  rw [e, evenAll_zl]

/-- **⟨W⟩ ≤ B: the ℤ₂ Wilson-loop area law with explicit constants, uniform in the volume.** -/
theorem wilson_area_law (h1 : O.le K.zero K.one) (t : R) (ht : O.le K.zero t) (L : Nat) (nW : List Nat) (hW : nW.length = L)
    (P : List (List Nat)) (hP : ∀ q, memL q P → q.length = L) (D w Amin : Nat)
    (hD : allLe (degV P) D) (hw : allQ P w)
    (hmin : ∀ C : List Bool, P.length = C.length → evenAll (selS nW P C) = true → Amin ≤ cnt C) :
    O.le (N K t L nW P)
      (K.mul (sumK K (fun A => nsm K (2 ^ (D * (nz nW + w * A) + 1)) (gA K Amin t A)) (rangeL P.length)) (N K t L (zl L) P)) := by
  have eW := N_eq K t P nW (fun q hq => (hP q hq).trans hW.symm)
  have e0 := N_eq K t P (zl L) (fun q hq => (hP q hq).trans (len_zl L).symm)
  rw [hW] at eW
  rw [len_zl] at e0
  rw [eW, e0, G_zl]
  have hb := area_bound K O h1 t ht nW P D w Amin hD hw hmin
  generalize sumK K (fun A => nsm K (2 ^ (D * (nz nW + w * A) + 1)) (gA K Amin t A)) (rangeL P.length) = B at hb ⊢
  have h2 := O.mul_le_mul_right _ _ _ hb (two_pow_nn K O h1 L)
  rw [K.mul_comm (pwR K (two K) L), K.mul_comm (pwR K (two K) L) (G K t [] P), ← K.mul_assoc]
  exact h2

end Main

end WilsonArea

#print axioms WilsonArea.evenAll_zl
#print axioms WilsonArea.G_zl
#print axioms WilsonArea.wilson_area_law

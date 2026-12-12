/-
  lang/Euc5AsmR — T49 (ℓ = 5, assembly): **the computed symbol of a primary α as a sum of power-residue exponents**.
  Spec q e π c: N π = p = j + 3 with p − 1 = 5s, π vanishes mod p at a primitive fifth root w', and c = 4i with
  w'^i = (q^e)^((p−2)s) = (q^(−e))^((p−1)/5), i.e. (q^(−e)/π)_5 = ζ^i. With α = ε·Π π_i (Euc5FacP), one function f
  (Euc5Bld, no choice) gives every factor its exponent: f π = 0 when σ₄(π²) = π², otherwise Spec q e π (f π) from
  the degree-one hypothesis hd1 (lang/Euc5D1Spec), and z^(S(α)) = z^(Σ f) (lang/EisFProd).
    Spec, ne_unit, asmR
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.Euc5Asm
import lang.Euc5Bld

namespace Euc5AsmR

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob Euc5Ev Euc5Lst Euc5Fact
open Euc5Gcd (Dvd')
open Euc5Rat (zI)

/-- **(q^(−e)/π)_5 = ζ^i and c = 4i**, for π of prime norm p = j + 3 ≡ 1 (mod 5). -/
def Spec (Q e : Nat) (π : Int × Int × Int × Int) (c : Nat) : Prop :=
  ∃ (j s : Nat) (w' : Zp (j + 1 + 1)), Euc5Bal.Nq π = Int.ofNat (j + 1 + 1 + 1) ∧ j + 1 + 1 = 5 * s ∧
    Phi (ring (j + 1 + 1)) w' ∧ evF (ring (j + 1 + 1)) w' (cm (ring (j + 1 + 1)) π) = (ring (j + 1 + 1)).zero ∧
    ∃ i, c = 4 * i ∧ pw (ring (j + 1 + 1)) w' i
      = pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) (nsm (ring (j + 1 + 1)) (Q ^ e) (ring (j + 1 + 1)).one) (j + 1)) s

theorem ne_unit (π ε : Int × Int × Int × Int) (hI : Irr π) (hN : Euc5Bal.Nq ε = 1) : π ≠ ε := fun h =>
  match hI.1 with
  | ⟨M, hM⟩ => by
    rw [h, hN] at hM
    exact Nat.noConfusion (Nat.succ.inj (Int.ofNat.inj hM))

/-- **assembly with power-residue exponents.** -/
theorem asmR (k' e : Nat) (hℓ : ∀ d, Dv d 5 → d = 1 ∨ d = 5) (gl : Zp 4) (hgl : OrdMul.Ord (ring 4) gl 4)
    {T : Type} (F : CRing T) (hF : NoZD F) (h10 : F.one ≠ F.zero) (dec : DecidableEq T)
    (hpF : nsm F (k' + 1 + 1) F.one = F.zero)
    (z : T) (hz : pw F z 5 = F.one) (hz1 : z ≠ F.one) (M : Nat)
    (α : Int × Int × Int × Int) (hFac : Fac α) (hP : PrimAlpha1.Prim 3 (lift α))
    (hlam : (Euc5PUnit.evD α).1 ≠ (ring 4).zero)
    (hY : ∀ x, Dvd' x α → pw (CycRing.cyc (ring (k' + 1)) 4) (pw (CycRing.cyc (ring (k' + 1)) 4)
      (CycEis.phz (CycRing.cyc (ring (k' + 1)) 4) 4 (CycUnit.u (ring (k' + 1)) 4) (lift x)) M) 5 = (CycRing.cyc (ring (k' + 1)) 4).one)
    (hd1 : ∀ π, Irr π → PrimAlpha1.Prim 3 (lift π) → Dvd' π α →
      (∃ t k, (∀ d, Dv d (t + 1 + 1) → d = 1 ∨ d = t + 1 + 1) ∧ t + 1 = 5 * (k + 1) ∧
        Dvd' π (zI (Int.ofNat (t + 1 + 1))) ∧ Euc5Bal.Nq π = Int.ofNat (t + 1 + 1)) →
      ∃ c, Spec (k' + 1 + 1) e π c ∧ pw F z (SymRho.sumN (EisRhoF.syF (ring (k' + 1)) 3 gl F (CycBase.evI (ring (k' + 1)) F (FpEmb.emb F (k' + 1)) 4 z) dec
        (pw (CycRing.cyc (ring (k' + 1)) 4) (CycEis.phz (CycRing.cyc (ring (k' + 1)) 4) 4 (CycUnit.u (ring (k' + 1)) 4) (lift π)) M)) 4) = pw F z c) :
    ∃ (ε : Int × Int × Int × Int) (L : List (Int × Int × Int × Int)) (f : Int × Int × Int × Int → Nat),
      α = (Cyclo5.cyc5 LibInt.intR).mul ε (prodC L) ∧ AllP (fun π => Irr π ∧ PrimAlpha1.Prim 3 (lift π)) L ∧
      (∀ π, π ∈ L → (Euc5Cj.cj ((Cyclo5.cyc5 LibInt.intR).mul π π) = (Cyclo5.cyc5 LibInt.intR).mul π π ∧ f π = 0) ∨ Spec (k' + 1 + 1) e π (f π)) ∧
      pw F z (SymRho.sumN (EisRhoF.syF (ring (k' + 1)) 3 gl F (CycBase.evI (ring (k' + 1)) F (FpEmb.emb F (k' + 1)) 4 z) dec
        (pw (CycRing.cyc (ring (k' + 1)) 4) (CycEis.phz (CycRing.cyc (ring (k' + 1)) 4) 4 (CycUnit.u (ring (k' + 1)) 4) (lift α)) M)) 4) = pw F z (((ε :: L).map lift |>.map (fun a => f (red a))).foldr (· + ·) 0) := by
  obtain ⟨ε, L, hNe, hα, hA⟩ := Euc5FacP.fac_prim α hFac hlam
  have hl : (Euc5PUnit.evD ((Cyclo5.cyc5 LibInt.intR).mul ε (prodC L))).1 ≠ (ring 4).zero := by rw [← hα]; exact hlam
  have hlL := Euc5Asm.ndvd_r ε (prodC L) hl
  have hPe : PrimAlpha1.Prim 3 (lift ε) :=
    Euc5PDiv.prim_div ε (prodC L) hlL (by rw [← hα]; exact hP) (Euc5Asm.prim_prodC L hA)
  have hdε : Dvd' ε α := ⟨prodC L, hα⟩
  have hdL : ∀ b, b ∈ L → Dvd' b α := fun b hb =>
    match Euc5Asm.mem_dvd L b hb with
    | ⟨c, hc⟩ => ⟨(Cyclo5.cyc5 LibInt.intR).mul ε c, by rw [hα, hc]; lib_ring⟩
  let R : Int × Int × Int × Int → Nat → Prop := fun π c =>
    pw F z (SymRho.sumN (EisRhoF.syF (ring (k' + 1)) 3 gl F (CycBase.evI (ring (k' + 1)) F (FpEmb.emb F (k' + 1)) 4 z) dec
        (pw (CycRing.cyc (ring (k' + 1)) 4) (CycEis.phz (CycRing.cyc (ring (k' + 1)) 4) 4 (CycUnit.u (ring (k' + 1)) 4) (lift π)) M)) 4) = pw F z c ∧
      ((Euc5Cj.cj ((Cyclo5.cyc5 LibInt.intR).mul π π) = (Cyclo5.cyc5 LibInt.intR).mul π π ∧ c = 0) ∨ Spec (k' + 1 + 1) e π c)
  have hex : ∀ π, π ∈ L → ∃ c, R π c := fun π hπ => by
    have hIP := Euc5Asm.allP_mem _ L hA π hπ
    have hdb := hdL π hπ
    match decEq (Euc5Cj.cj ((Cyclo5.cyc5 LibInt.intR).mul π π)) ((Cyclo5.cyc5 LibInt.intR).mul π π) with
    | isTrue ht => exact ⟨0, Euc5SqF.sq_F k' gl hgl F hF h10 dec hpF z hz hz1 M π ht (hY π hdb), Or.inl ⟨ht, rfl⟩⟩
    | isFalse hn =>
      have hlb : (Euc5PUnit.evD π).1 ≠ (ring 4).zero :=
        match hdb with
        | ⟨c, hc⟩ => Euc5Asm.ndvd_l π c (by rw [← hc]; exact hlam)
      match Euc5Cls.cls π hIP.1 hIP.2 hlb with
      | Or.inl hd =>
        match hd1 π hIP.1 hIP.2 hdb hd with
        | ⟨c, hs, hsym⟩ => exact ⟨c, hsym, Or.inr hs⟩
      | Or.inr hs => exact absurd hs hn
  obtain ⟨f0, hf0⟩ := Euc5Bld.build R L hex
  let f : Int × Int × Int × Int → Nat := fun x => if x = ε then 0 else f0 x
  have hfL : ∀ π, π ∈ L → f π = f0 π := fun π hπ =>
    FiniteRecChain.ite_neg' _ _ (fun h => absurd h (ne_unit π ε (Euc5Asm.allP_mem _ L hA π hπ).1 hNe))
  have hfe : f ε = 0 := FiniteRecChain.ite_pos' _ _ rfl
  have hu := Euc5Cj.phi_u (ring (k' + 1))
  have h := EisFProd.eis_F_prod k' 1 hℓ gl hgl F hF h10 dec hpF z hz hz1 M (fun a => f (red a)) ((ε :: L).map lift)
    (fun a ha => match Euc5Asm.mem_lift (ε :: L) a ha with
      | ⟨b, hb, hm⟩ => by
        rw [hb]
        exact hY b (match b, (hm : List.Mem b (ε :: L)) with
          | _, .head _ => hdε
          | b, .tail _ h' => hdL b h'))
    (fun a ha => match Euc5Asm.mem_lift (ε :: L) a ha with
      | ⟨b, hb, hm⟩ => by
        rw [hb]
        show _ = pw F z (f (red (lift b)))
        rw [Euc5Asm.red_lift b]
        match b, (hm : List.Mem b (ε :: L)) with
        | _, .head _ =>
          rw [hfe]
          exact Euc5SqF.unit_F k' gl hgl F hF h10 dec hpF z hz hz1 M ε hNe hPe (hY ε hdε)
        | b, .tail _ h' =>
          rw [hfL b h']
          exact (hf0 b h').1)
  have e' : CycEis.phz (CycRing.cyc (ring (k' + 1)) 4) 4 (CycUnit.u (ring (k' + 1)) 4) (lift ((Cyclo5.cyc5 LibInt.intR).mul ε (prodC L)))
      = CycEis.phz (CycRing.cyc (ring (k' + 1)) 4) 4 (CycUnit.u (ring (k' + 1)) 4) (EisAlphaMul.prodV 3 ((ε :: L).map lift)) :=
    (Euc5Lst.phz_prodV (CycRing.cyc (ring (k' + 1)) 4) (CycUnit.u (ring (k' + 1)) 4) hu (ε :: L)).symm
  refine ⟨ε, L, f, hα, hA, fun π hπ => ?_, ?_⟩
  · rw [hfL π hπ]
    match (hf0 π hπ).2 with
    | Or.inl h1 => exact Or.inl h1
    | Or.inr h2 => exact Or.inr h2
  · rw [hα, e']
    exact h

end Euc5AsmR

#print axioms Euc5AsmR.Spec
#print axioms Euc5AsmR.ne_unit
#print axioms Euc5AsmR.asmR

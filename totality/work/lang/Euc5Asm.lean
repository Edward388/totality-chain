/-
  lang/Euc5Asm — T49 (ℓ = 5, assembly): **the computed symbol of a primary α as a sum over its prime factors**.
  α = ε·Π π_i (Euc5FacP); ε is a primary unit (Euc5PDiv), so its symbol is trivial (Euc5SqF.unit_F); a factor with
  σ₄(π²) = π² has trivial symbol (Euc5SqF.sq_F); every other factor has degree one (Euc5Cls) and its symbol is
  given by hd1 (lang/Euc5D1Rec supplies it). lang/EisFProd adds the symbols:
    z^(S(α)) = z^(Σ c(π_i)),  c(π) = 0 if σ₄(π²) = π², c(π) = cv(π) otherwise.
    red_lift, ndvd_l, ndvd_r, mem_dvd, mem_lift, allP_mem, prim_prodC, cdef, c_true, c_false, asm
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.Euc5FacP
import lang.Euc5PDiv
import lang.Euc5Cls
import lang.Euc5SqF
import lang.Euc5PMul
import lib.RingTac
import lib.IntRing

namespace Euc5Asm

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob Euc5Ev Euc5Lst Euc5Fact
open Euc5Gcd (Dvd')
open Euc5Rat (zI)

theorem red_lift : ∀ x : Int × Int × Int × Int, red (lift x) = x
  | (a, b, c, d) => by
    show (a + -0, b + -0, c + -0, d + -0) = (a, b, c, d)
    exact Euc5Norm.tup4 (by lib_int) (by lib_int) (by lib_int) (by lib_int)

theorem ndvd_l (x y : Int × Int × Int × Int) (h : (Euc5PUnit.evD ((Cyclo5.cyc5 LibInt.intR).mul x y)).1 ≠ (ring 4).zero) :
    (Euc5PUnit.evD x).1 ≠ (ring 4).zero := fun h0 => h (by
  rw [Euc5PUnit.evD_mul]
  show (ring 4).mul (Euc5PUnit.evD x).1 (Euc5PUnit.evD y).1 = _
  rw [h0]
  lib_ring)

theorem ndvd_r (x y : Int × Int × Int × Int) (h : (Euc5PUnit.evD ((Cyclo5.cyc5 LibInt.intR).mul x y)).1 ≠ (ring 4).zero) :
    (Euc5PUnit.evD y).1 ≠ (ring 4).zero := fun h0 => h (by
  rw [Euc5PUnit.evD_mul]
  show (ring 4).mul (Euc5PUnit.evD x).1 (Euc5PUnit.evD y).1 = _
  rw [h0]
  lib_ring)

theorem mem_dvd : ∀ (L : List (Int × Int × Int × Int)) (b : Int × Int × Int × Int), b ∈ L → Dvd' b (prodC L)
  | [], _, h => nomatch h
  | a :: L, b, h =>
    match b, (h : List.Mem b (a :: L)) with
    | _, .head _ => ⟨prodC L, rfl⟩
    | b, .tail _ h' =>
      match mem_dvd L b h' with
      | ⟨c, hc⟩ => ⟨(Cyclo5.cyc5 LibInt.intR).mul a c, by
          show (Cyclo5.cyc5 LibInt.intR).mul a (prodC L) = _
          rw [hc]
          lib_ring⟩

theorem mem_lift : ∀ (L : List (Int × Int × Int × Int)) (a : V Int 5), a ∈ L.map lift → ∃ b, a = lift b ∧ b ∈ L
  | [], _, h => nomatch h
  | b :: L, a, h =>
    match a, (h : List.Mem a (lift b :: L.map lift)) with
    | _, .head _ => ⟨b, rfl, .head _⟩
    | a, .tail _ h' =>
      match mem_lift L a h' with
      | ⟨c, hc, hm⟩ => ⟨c, hc, .tail _ hm⟩

theorem allP_mem (Q : Int × Int × Int × Int → Prop) : ∀ L, AllP Q L → ∀ b, b ∈ L → Q b
  | [], _, _, h => nomatch h
  | a :: L, hA, b, h =>
    match b, (h : List.Mem b (a :: L)) with
    | _, .head _ => hA.1
    | b, .tail _ h' => allP_mem Q L hA.2 b h'

theorem prim_prodC : ∀ L, AllP (fun π => Irr π ∧ PrimAlpha1.Prim 3 (lift π)) L → PrimAlpha1.Prim 3 (lift (prodC L))
  | [], _ => Euc5PMul.prim_list [] (fun _ h => nomatch h)
  | a :: L, hA => Euc5PMul.prim_mul a (prodC L) hA.1.2 (prim_prodC L hA.2)

/-- the exponent of a factor: 0 when σ₄(π²) = π², cv(π) otherwise. -/
def cdef (cv : Int × Int × Int × Int → Nat) (b : Int × Int × Int × Int) : Nat :=
  match decEq (Euc5Cj.cj ((Cyclo5.cyc5 LibInt.intR).mul b b)) ((Cyclo5.cyc5 LibInt.intR).mul b b) with
  | isTrue _ => 0
  | isFalse _ => cv b

theorem c_true (cv : Int × Int × Int × Int → Nat) (b : Int × Int × Int × Int)
    (h : Euc5Cj.cj ((Cyclo5.cyc5 LibInt.intR).mul b b) = (Cyclo5.cyc5 LibInt.intR).mul b b) : cdef cv b = 0 := by
  unfold cdef
  match decEq (Euc5Cj.cj ((Cyclo5.cyc5 LibInt.intR).mul b b)) ((Cyclo5.cyc5 LibInt.intR).mul b b) with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

theorem c_false (cv : Int × Int × Int × Int → Nat) (b : Int × Int × Int × Int)
    (h : Euc5Cj.cj ((Cyclo5.cyc5 LibInt.intR).mul b b) ≠ (Cyclo5.cyc5 LibInt.intR).mul b b) : cdef cv b = cv b := by
  unfold cdef
  match decEq (Euc5Cj.cj ((Cyclo5.cyc5 LibInt.intR).mul b b)) ((Cyclo5.cyc5 LibInt.intR).mul b b) with
  | isTrue ht => exact absurd ht h
  | isFalse _ => rfl

/-- **assembly**: for primary α with λ ∤ α, the symbol is the sum of the degree-one contributions. -/
theorem asm (k' : Nat) (hℓ : ∀ d, Dv d 5 → d = 1 ∨ d = 5) (gl : Zp 4) (hgl : OrdMul.Ord (ring 4) gl 4)
    {T : Type} (F : CRing T) (hF : NoZD F) (h10 : F.one ≠ F.zero) (dec : DecidableEq T)
    (hpF : nsm F (k' + 1 + 1) F.one = F.zero)
    (z : T) (hz : pw F z 5 = F.one) (hz1 : z ≠ F.one) (M : Nat)
    (α : Int × Int × Int × Int) (hFac : Fac α) (hP : PrimAlpha1.Prim 3 (lift α))
    (hlam : (Euc5PUnit.evD α).1 ≠ (ring 4).zero)
    (hY : ∀ x, Dvd' x α → pw (CycRing.cyc (ring (k' + 1)) 4) (pw (CycRing.cyc (ring (k' + 1)) 4)
      (CycEis.phz (CycRing.cyc (ring (k' + 1)) 4) 4 (CycUnit.u (ring (k' + 1)) 4) (lift x)) M) 5 = (CycRing.cyc (ring (k' + 1)) 4).one)
    (cv : Int × Int × Int × Int → Nat)
    (hd1 : ∀ π, Irr π → PrimAlpha1.Prim 3 (lift π) → Dvd' π α →
      (∃ t k, (∀ d, Dv d (t + 1 + 1) → d = 1 ∨ d = t + 1 + 1) ∧ t + 1 = 5 * (k + 1) ∧
        Dvd' π (zI (Int.ofNat (t + 1 + 1))) ∧ Euc5Bal.Nq π = Int.ofNat (t + 1 + 1)) →
      pw F z (SymRho.sumN (EisRhoF.syF (ring (k' + 1)) 3 gl F (CycBase.evI (ring (k' + 1)) F (FpEmb.emb F (k' + 1)) 4 z) dec
        (pw (CycRing.cyc (ring (k' + 1)) 4) (CycEis.phz (CycRing.cyc (ring (k' + 1)) 4) 4 (CycUnit.u (ring (k' + 1)) 4) (lift π)) M)) 4) = pw F z (cv π)) :
    ∃ (ε : Int × Int × Int × Int) (L : List (Int × Int × Int × Int)),
      α = (Cyclo5.cyc5 LibInt.intR).mul ε (prodC L) ∧ AllP (fun π => Irr π ∧ PrimAlpha1.Prim 3 (lift π)) L ∧
      pw F z (SymRho.sumN (EisRhoF.syF (ring (k' + 1)) 3 gl F (CycBase.evI (ring (k' + 1)) F (FpEmb.emb F (k' + 1)) 4 z) dec
        (pw (CycRing.cyc (ring (k' + 1)) 4) (CycEis.phz (CycRing.cyc (ring (k' + 1)) 4) 4 (CycUnit.u (ring (k' + 1)) 4) (lift α)) M)) 4) = pw F z (((ε :: L).map lift |>.map (fun a => cdef cv (red a))).foldr (· + ·) 0) := by
  obtain ⟨ε, L, hNe, hα, hA⟩ := Euc5FacP.fac_prim α hFac hlam
  have hl : (Euc5PUnit.evD ((Cyclo5.cyc5 LibInt.intR).mul ε (prodC L))).1 ≠ (ring 4).zero := by rw [← hα]; exact hlam
  have hlL := ndvd_r ε (prodC L) hl
  have hPe : PrimAlpha1.Prim 3 (lift ε) :=
    Euc5PDiv.prim_div ε (prodC L) hlL (by rw [← hα]; exact hP) (prim_prodC L hA)
  have hdε : Dvd' ε α := ⟨prodC L, hα⟩
  have hdL : ∀ b, b ∈ L → Dvd' b α := fun b hb =>
    match mem_dvd L b hb with
    | ⟨c, hc⟩ => ⟨(Cyclo5.cyc5 LibInt.intR).mul ε c, by rw [hα, hc]; lib_ring⟩
  have hdiv : ∀ b, b ∈ ε :: L → Dvd' b α := fun b hb =>
    match b, (hb : List.Mem b (ε :: L)) with
    | _, .head _ => hdε
    | b, .tail _ h' => hdL b h'
  have hu := Euc5Cj.phi_u (ring (k' + 1))
  have h := EisFProd.eis_F_prod k' 1 hℓ gl hgl F hF h10 dec hpF z hz hz1 M (fun a => cdef cv (red a)) ((ε :: L).map lift)
    (fun a ha => match mem_lift (ε :: L) a ha with
      | ⟨b, hb, hm⟩ => by rw [hb]; exact hY b (hdiv b hm))
    (fun a ha => match mem_lift (ε :: L) a ha with
      | ⟨b, hb, hm⟩ => by
        rw [hb]
        show _ = pw F z (cdef cv (red (lift b)))
        rw [red_lift b]
        match b, (hm : List.Mem b (ε :: L)) with
        | _, .head _ =>
          have hr : Euc5Cj.cj ε = ε := Euc5PUnit.prim_real ε hNe hPe
          rw [c_true cv ε (by rw [Euc5Cj.cj_mul, hr])]
          exact Euc5SqF.unit_F k' gl hgl F hF h10 dec hpF z hz hz1 M ε hNe hPe (hY ε hdε)
        | b, .tail _ h' =>
          have hIP := allP_mem _ L hA b h'
          have hdb := hdL b h'
          match decEq (Euc5Cj.cj ((Cyclo5.cyc5 LibInt.intR).mul b b)) ((Cyclo5.cyc5 LibInt.intR).mul b b) with
          | isTrue ht =>
            rw [c_true cv b ht]
            exact Euc5SqF.sq_F k' gl hgl F hF h10 dec hpF z hz hz1 M b ht (hY b hdb)
          | isFalse hn =>
            rw [c_false cv b hn]
            have hlb : (Euc5PUnit.evD b).1 ≠ (ring 4).zero :=
              match hdb with
              | ⟨c, hc⟩ => ndvd_l b c (by rw [← hc]; exact hlam)
            match Euc5Cls.cls b hIP.1 hIP.2 hlb with
            | Or.inl hd => exact hd1 b hIP.1 hIP.2 hdb hd
            | Or.inr hs => exact absurd hs hn)
  have e' : CycEis.phz (CycRing.cyc (ring (k' + 1)) 4) 4 (CycUnit.u (ring (k' + 1)) 4) (lift ((Cyclo5.cyc5 LibInt.intR).mul ε (prodC L)))
      = CycEis.phz (CycRing.cyc (ring (k' + 1)) 4) 4 (CycUnit.u (ring (k' + 1)) 4) (EisAlphaMul.prodV 3 ((ε :: L).map lift)) :=
    (Euc5Lst.phz_prodV (CycRing.cyc (ring (k' + 1)) 4) (CycUnit.u (ring (k' + 1)) 4) hu (ε :: L)).symm
  refine ⟨ε, L, hα, hA, ?_⟩
  rw [hα, e']
  exact h

end Euc5Asm

#print axioms Euc5Asm.red_lift
#print axioms Euc5Asm.ndvd_l
#print axioms Euc5Asm.ndvd_r
#print axioms Euc5Asm.mem_dvd
#print axioms Euc5Asm.mem_lift
#print axioms Euc5Asm.allP_mem
#print axioms Euc5Asm.prim_prodC
#print axioms Euc5Asm.cdef
#print axioms Euc5Asm.c_true
#print axioms Euc5Asm.c_false
#print axioms Euc5Asm.asm

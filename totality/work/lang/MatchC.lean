/-
  lang/MatchC — the quadratic character (·/p) matches its Galois representation (P1e'): GalMatch (rhoChiP) t with
  t_ℓ = (1, (ℓ/p)), exceptional set S = {p}, given that every ℓ ≠ p has a prime of ℚ(ζ_p) above it (hplace; tools
  E1 irreducible factor of Φ_p mod ℓ and E3 Φ_p squarefree mod ℓ).
  At v = ℓ ≠ p write ℓ = r + 1 + p q (p ∤ ℓ); σ_(r+1) is a Frobenius element at every 𝔓 | ℓ (CycFrobQ), it is the
  only one in the group list (CycFrobU), and det (X − ((r+1)/p)) = X − (ℓ/p).
    tChiP                   t_ℓ = (1, (ℓ/p), 0, …)
    frob_poly               det (X − (x)) ≡ heckeChar 1 q t when t_1 = x
    frob_congr              Frob depends only on (s, d)
    aboveC                  a prime of ℚ(ζ_p) with residue characteristic ℓ lies above ℓ
    rem_pos                 ℓ = (r + 1) + p q with r + 1 < p
    match_v, match_chiP     Unram and HasFrobPoly at every ℓ ≠ p; GalMatch
  Lean 4 core plus lang/CycFrobU, lang/CycFrobQ, lang/MatchI; proofs by hand, no axioms.
-/
import lang.CycFrobU
import lang.CycFrobQ
import lang.MatchI

namespace MatchC

open NumField ZPDeg GalFin GalRep SatakeT LGLGal CycAll CycChi

/-- t_ℓ = (1, (ℓ/p), 0, …). -/
def tChiP (p ℓ : Nat) : Nat → Int
  | 0 => 1
  | 1 => chiQ p ℓ
  | _ + 2 => 0

/-- **det (X − (x)) ≡ heckeChar 1 q t** when t_0 = 1 and t_1 = x. -/
theorem frob_poly (M : Int) (q : Nat) (t : Nat → Int) (x : Int) (hx : t 1 = x) (h0 : t 0 = 1) :
    PEqMod M (charPoly 1 [[x]]) (heckeChar 1 q t) := by
  intro i
  match i with
  | 0 => exact ⟨0, by
      show (1 : Int) * (-x * 1 + 0) - (-1 * 1 * t 1) = M * 0
      rw [hx]; lib_int⟩
  | 1 => exact ⟨0, by
      show (1 : Int) * (1 * 1 + 0) - (1 * 1 * t 0) = M * 0
      rw [h0]; lib_int⟩
  | i + 2 => exact ⟨0, by
      show cf [] i - cf [] i = M * 0
      rw [cf_nil]; lib_int⟩

/-- Frob 𝔓 σ depends only on (s_σ, d_σ). -/
theorem frob_congr {F L : NF} {ι : Emb F L} {v : Place F} (P : PrimeAbove F L ι v) (σ τ : Aut L)
    (hs : σ.s = τ.s) (hd : σ.d = τ.d) (h : Frob P σ) : Frob P τ := by
  show (∀ k : Nat, τ.d = v.p * k → False) ∧
    ZeroModP v.p P.P.g (addZ τ.s (negZ (scZ (Int.ofNat τ.d) (powZ [0, 1] (normP v)))))
  rw [← hs, ← hd]
  exact h

/-- a prime of ℚ(ζ_p) with residue characteristic ℓ lies above the place ℓ of ℚ. -/
def aboveC (j : Nat) (hp : PrimeN (j + 1 + 1)) (v : Place NFQ.nfQ) (P : Place (CycloIrr.nfCyc j hp))
    (h : P.p = v.p) : PrimeAbove NFQ.nfQ (CycloIrr.nfCyc j hp) (embQC j hp) v :=
  ⟨P, h, PlaceQ.over_any v P.g⟩

/-- ℓ = (r + 1) + p q with r + 1 < p and ℓ mod p = r + 1, for a prime ℓ ≠ p. -/
theorem rem_pos (j : Nat) (v : Place NFQ.nfQ) (hne : v.p = j + 1 + 1 → False) :
    Exists fun q : Nat => Exists fun r : Nat => normP v = r + 1 + (j + 1 + 1) * q ∧
      FTAChain.rem (j + 1 + 1) v.p = r + 1 ∧ r + 1 ≤ j + 1 :=
  match FTAChain.rem_spec (j + 1) v.p with
  | ⟨q, 0, _, hv, _, _⟩ =>
    match v.prime.2 (j + 1 + 1) q (by rw [hv]; lib_nat) with
    | Or.inl e => absurd (Nat.succ.inj e) (fun e' => Nat.noConfusion e')
    | Or.inr e => absurd (hv.trans (by rw [e]; lib_nat)) hne
  | ⟨q, r + 1, k, hv, hk, hr⟩ =>
    have hk' : r + 1 + k + 1 = j + 1 + 1 := (by lib_nat : r + 1 + k + 1 = r + 1 + (k + 1)).trans hk
    ⟨q, r, (MatchI.normP_eq v).trans (hv.trans (by lib_nat)), hr, Nat.le.intro (Nat.succ.inj hk')⟩

/-- **Unram and HasFrobPoly at every ℓ ≠ p**. -/
theorem match_v (j h : Nat) (hp : PrimeN (j + 1 + 1)) (hodd : j + 1 + 1 = h + h + 1) (ℓ : Nat)
    (hplace : ∀ v : Place NFQ.nfQ, (v.p = j + 1 + 1 → False) →
      Exists fun P : Place (CycloIrr.nfCyc j hp) => P.p = v.p)
    (v : Place NFQ.nfQ) (hne : v.p ∈ [j + 1 + 1] → False) :
    Unram (rhoChiP j h hp hodd ℓ) v ∧
      HasFrobPoly (rhoChiP j h hp hodd ℓ) v (heckeChar 1 (normP v) (tChiP (j + 1 + 1) v.p)) :=
  have hne' : v.p = j + 1 + 1 → False := fun e => hne (by rw [e]; exact List.Mem.head _)
  match rem_pos j v hne' with
  | ⟨q, r, hN, hrem, hr⟩ =>
    have hrG : r < (galCyc j hp).G.length := Nat.lt_of_lt_of_le hr (Nat.le_of_eq (len_G j hp).symm)
    have h1 : 1 ≤ r + 1 := Nat.succ_le_succ (Nat.zero_le r)
    have hlt : r + 1 < j + 1 + 1 := Nat.succ_le_succ hr
    ⟨⟨fun _ => match hplace v hne' with
        | ⟨P, hP⟩ => ⟨aboveC j hp v P hP, trivial⟩,
      fun _ Pa => ⟨r, hrG, frob_congr Pa (CycSig.sig j hp (r + 1) h1 hlt) _
        ((congrArg CycAut.mono (by lib_nat : r + 1 = 1 + r)).trans (get_G j hp r hrG).1.symm)
        (get_G j hp r hrG).2.symm
        (CycFrobQ.frob_cyc j hp v Pa (r + 1) q h1 hlt hN)⟩⟩,
     fun _ Pa a ha hF =>
      have ga := get_G j hp a ha
      have hab : 1 + a ≤ j + 1 :=
        Nat.le_trans (Nat.le_of_eq (by lib_nat : 1 + a = a + 1)) (Nat.lt_of_lt_of_le ha (Nat.le_of_eq (len_G j hp)))
      have e := CycFrobU.frob_uniq j hp v Pa hne' _ (CycSig.sig j hp (r + 1) h1 hlt) (1 + a) (r + 1)
        ga.1 ga.2 rfl rfl hab hr hF (CycFrobQ.frob_cyc j hp v Pa (r + 1) q h1 hlt hN)
      frob_poly _ (normP v) (tChiP (j + 1 + 1) v.p) (chiQ (j + 1 + 1) (1 + a)) (by
        show bchi (QRChain.legB (j + 1 + 1) v.p) = bchi (QRChain.legB (j + 1 + 1) (1 + a))
        rw [e, ← hrem, legB_rem]) rfl⟩

/-- **(·/p) matches ρ_(·/p) away from p**, given the primes of ℚ(ζ_p) over every ℓ ≠ p. -/
theorem match_chiP (j h : Nat) (hp : PrimeN (j + 1 + 1)) (hodd : j + 1 + 1 = h + h + 1) (ℓ : Nat)
    (hplace : ∀ v : Place NFQ.nfQ, (v.p = j + 1 + 1 → False) →
      Exists fun P : Place (CycloIrr.nfCyc j hp) => P.p = v.p) :
    GalMatch (rhoChiP j h hp hodd ℓ) (fun v i => tChiP (j + 1 + 1) v.p i) :=
  ⟨[j + 1 + 1], fun v hne => match_v j h hp hodd ℓ hplace v hne⟩

end MatchC

#print axioms MatchC.tChiP
#print axioms MatchC.frob_poly
#print axioms MatchC.frob_congr
#print axioms MatchC.aboveC
#print axioms MatchC.rem_pos
#print axioms MatchC.match_v
#print axioms MatchC.match_chiP

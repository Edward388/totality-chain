/-
  lang/MatchI — χ₋₄ matches its Galois representation (P1d3c): GalMatch (rhoChi4 ℓ) t with t_p = (1, χ₋₄(p)),
  exceptional set S = {2}. For an odd prime p = 4k + 5 every prime 𝔓 of ℚ(i) over p has Frobenius id and not conj
  (FrobI, FrobUniq), so ρ(Frob) = (1) and det (X − 1) = X − χ₋₄(p); for p = 4k + 3 the same with conj and −1.
  Places over v exist (SplitI, InertI, PlaceQ.above).
    chi4, tChi             χ₋₄ by recursion mod 4; t_p = (1, χ₋₄(p), 0, …)
    chi4_1, chi4_3         χ₋₄(4k + 5) = 1, χ₋₄(4k + 3) = −1
    quad, mod4             a prime p ≠ 2 is 4k + 5 or 4k + 3
    normP_eq               N v = p for places of ℚ
    frob_poly              det (X − (x)) ≡ heckeChar 1 (N v) t_p when χ₋₄(p) = x
    match_v                Unram and HasFrobPoly at every v with p ≠ 2
    match_chi4             GalMatch (rhoChi4 ℓ) (fun v i => tChi v.p i)
  Lean 4 core plus lang/PlaceQ, lang/RhoI, lang/InertI, lang/LGLGal; proofs by hand (concrete values by rfl), no axioms.
-/
import lang.PlaceQ
import lang.RhoI
import lang.InertI
import lang.LGLGal

namespace MatchI

open NumField ZPDeg ZPRed2 GalFin GalRep SatakeT LGLGal NFQ AutI AutI2 RhoI

/-- χ₋₄ by recursion mod 4. -/
def chi4 : Nat → Int
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => -1
  | n + 4 => chi4 n

/-- t_p = (1, χ₋₄(p), 0, …). -/
def tChi (p : Nat) : Nat → Int
  | 0 => 1
  | 1 => chi4 p
  | _ + 2 => 0

theorem chi4_1 : ∀ k : Nat, chi4 (2 * (2 * k + 1) + 1 + 1 + 1) = 1
  | 0 => rfl
  | k + 1 => by
    rw [(by lib_nat : 2 * (2 * (k + 1) + 1) + 1 + 1 + 1 = (2 * (2 * k + 1) + 1 + 1 + 1) + 4)]
    exact chi4_1 k

theorem chi4_3 : ∀ k : Nat, chi4 (2 * (2 * k) + 1 + 1 + 1) = -1
  | 0 => rfl
  | k + 1 => by
    rw [(by lib_nat : 2 * (2 * (k + 1)) + 1 + 1 + 1 = (2 * (2 * k) + 1 + 1 + 1) + 4)]
    exact chi4_3 k

theorem quad : ∀ p : Nat, (Exists fun m => p = 4 * m) ∨ (Exists fun m => p = 4 * m + 1) ∨
    (Exists fun m => p = 4 * m + 2) ∨ (Exists fun m => p = 4 * m + 3)
  | 0 => Or.inl ⟨0, rfl⟩
  | 1 => Or.inr (Or.inl ⟨0, rfl⟩)
  | 2 => Or.inr (Or.inr (Or.inl ⟨0, rfl⟩))
  | 3 => Or.inr (Or.inr (Or.inr ⟨0, rfl⟩))
  | p + 4 => match quad p with
    | Or.inl ⟨m, h⟩ => Or.inl ⟨m + 1, by rw [h]; lib_nat⟩
    | Or.inr (Or.inl ⟨m, h⟩) => Or.inr (Or.inl ⟨m + 1, by rw [h]; lib_nat⟩)
    | Or.inr (Or.inr (Or.inl ⟨m, h⟩)) => Or.inr (Or.inr (Or.inl ⟨m + 1, by rw [h]; lib_nat⟩))
    | Or.inr (Or.inr (Or.inr ⟨m, h⟩)) => Or.inr (Or.inr (Or.inr ⟨m + 1, by rw [h]; lib_nat⟩))

theorem two_ne_one (h : (2 : Nat) = 1) : False := Nat.noConfusion (Nat.succ.inj h)

theorem dbl_ne_one : ∀ m : Nat, 2 * m = 1 → False
  | 0, h => Nat.noConfusion h
  | m + 1, h => by
    have e : (m + m + 1) + 1 = 0 + 1 := (by lib_nat : (m + m + 1) + 1 = 2 * (m + 1)).trans h
    exact Nat.noConfusion (Nat.succ.inj e)

/-- **a prime p ≠ 2 is 4k + 5 or 4k + 3**. -/
theorem mod4 (p : Nat) (hp : PrimeN p) (hne : p ∈ [2] → False) :
    (Exists fun k => p = 2 * (2 * k + 1) + 1 + 1 + 1) ∨ (Exists fun k => p = 2 * (2 * k) + 1 + 1 + 1) :=
  match quad p with
  | Or.inl ⟨m, h⟩ =>
    match hp.2 2 (2 * m) (by rw [h]; lib_nat) with
    | Or.inl e => (two_ne_one e).elim
    | Or.inr e => (dbl_ne_one m e).elim
  | Or.inr (Or.inl ⟨0, h⟩) => by
    rw [h] at hp
    exact (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ hp.1)).elim
  | Or.inr (Or.inl ⟨k + 1, h⟩) => Or.inl ⟨k, by rw [h]; lib_nat⟩
  | Or.inr (Or.inr (Or.inl ⟨m, h⟩)) =>
    match hp.2 2 (2 * m + 1) (by rw [h]; lib_nat) with
    | Or.inl e => (two_ne_one e).elim
    | Or.inr e => by
      cases m with
      | zero => exact (hne (by rw [h]; exact List.Mem.head _)).elim
      | succ m => exact Nat.noConfusion (Nat.succ.inj e)
  | Or.inr (Or.inr (Or.inr ⟨m, h⟩)) => Or.inr ⟨m, by rw [h]; lib_nat⟩

/-- N v = p for places of ℚ. -/
theorem normP_eq (v : Place nfQ) : normP v = v.p := by
  show v.p ^ degZ v.g = v.p
  rw [PlaceQ.deg1 v]
  have e1 : v.p ^ 1 = 1 * v.p := rfl
  rw [e1, FTAChain.nmul_comm, FTAChain.nmul_one]

/-- **det (X − (x)) ≡ heckeChar 1 (N v) t_p** when χ₋₄(p) = x. -/
theorem frob_poly (M : Int) (v : Place nfQ) (a : Nat) (x : Int) (hx : rhoI a = [[x]]) (hchi : tChi v.p 1 = x) :
    PEqMod M (charPoly 1 (rhoI a)) (heckeChar 1 (normP v) (tChi v.p)) := by
  rw [hx]
  intro i
  match i with
  | 0 => exact ⟨0, by
      show (1 : Int) * (-x * 1 + 0) - (-1 * 1 * tChi v.p 1) = M * 0
      rw [hchi]; lib_int⟩
  | 1 => exact ⟨0, by
      show (1 : Int) * (1 * 1 + 0) - (1 * 1 * 1) = M * 0
      lib_int⟩
  | i + 2 => exact ⟨0, by
      show cf [] i - cf [] i = M * 0
      rw [cf_nil]; lib_int⟩

/-- **Unram and HasFrobPoly at v**, p ≠ 2. -/
theorem match_v (ℓ : Nat) (v : Place nfQ) (hne : v.p ∈ [2] → False) :
    Unram (rhoChi4 ℓ) v ∧ HasFrobPoly (rhoChi4 ℓ) v (heckeChar 1 (normP v) (tChi v.p)) :=
  have h3 := FrobUniq.three_le v.p v.prime.1 hne
  match mod4 v.p v.prime hne with
  | Or.inl ⟨k, hk⟩ =>
    have hp' : PrimeN (2 * (2 * k + 1) + 1 + 1 + 1) := by rw [← hk]; exact v.prime
    have hN : normP v = 4 * (k + 1) + 1 := (normP_eq v).trans (hk.trans (by lib_nat))
    have hchi : tChi v.p 1 = 1 := by show chi4 v.p = 1; rw [hk]; exact chi4_1 k
    match SplitI.sqrt_neg_one k hp' with
    | ⟨r, hr⟩ =>
      ⟨⟨fun _ => ⟨PlaceQ.above v (SplitI.placeSplit k r hp' hr) hk.symm, trivial⟩,
        fun _ Pa => ⟨0, Nat.zero_lt_succ 1, FrobI.frob_id v Pa (k + 1) hN⟩⟩,
       fun _ Pa a ha hF => match a, ha, hF with
        | 0, _, _ => frob_poly _ v 0 1 rfl hchi
        | 1, _, hF => (FrobUniq.frob_unique v Pa h3 (FrobI.frob_id v Pa (k + 1) hN) hF).elim
        | a + 2, ha, _ => absurd ha (lt2 a)⟩
  | Or.inr ⟨k, hk⟩ =>
    have hp' : PrimeN (2 * (2 * k) + 1 + 1 + 1) := by rw [← hk]; exact v.prime
    have hN : normP v = 4 * k + 3 := (normP_eq v).trans (hk.trans (by lib_nat))
    have hchi : tChi v.p 1 = -1 := by show chi4 v.p = -1; rw [hk]; exact chi4_3 k
    ⟨⟨fun _ => ⟨PlaceQ.above v (InertI.placeInert k hp') hk.symm, trivial⟩,
      fun _ Pa => ⟨1, Nat.lt_succ_self 1, FrobI.frob_conj v Pa k hN⟩⟩,
     fun _ Pa a ha hF => match a, ha, hF with
      | 0, _, hF => (FrobUniq.frob_unique v Pa h3 hF (FrobI.frob_conj v Pa k hN)).elim
      | 1, _, _ => frob_poly _ v 1 (-1) rfl hchi
      | a + 2, ha, _ => absurd ha (lt2 a)⟩

/-- **χ₋₄ matches ρ_χ₋₄ away from 2**. -/
theorem match_chi4 (ℓ : Nat) : GalMatch (rhoChi4 ℓ) (fun v i => tChi v.p i) :=
  ⟨[2], fun v hne => match_v ℓ v hne⟩

end MatchI

#print axioms MatchI.chi4
#print axioms MatchI.tChi
#print axioms MatchI.chi4_1
#print axioms MatchI.chi4_3
#print axioms MatchI.quad
#print axioms MatchI.two_ne_one
#print axioms MatchI.dbl_ne_one
#print axioms MatchI.mod4
#print axioms MatchI.normP_eq
#print axioms MatchI.frob_poly
#print axioms MatchI.match_v
#print axioms MatchI.match_chi4

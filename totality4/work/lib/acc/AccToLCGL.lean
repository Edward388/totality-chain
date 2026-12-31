/-
  lib/acc/AccToLCGL.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, S1 + S2 of window 5): the layered
  circuit toLC in the form used by S2. Its layers, top first, become glOf: layer l carries the prime kAt l + 1, where
  kAt picks ps[i] for i = (l-1) mod (r+1) < r and a default prime kd otherwise (no modK there, by LayerPrime); seed
  tuples TupB (kAt l + 1) B t with B the fan-in bound. StatOK, the fan-in condition and the size condition then hold
  for toLC, and S1 (layer_value) with S2 (top_maj, good_major_le) gives
    evA x f = majZ #Seeds (Σ_σ [xb (h_σ (P_σ (emb x))) flag])
  for every x, provided the per-layer polynomial bounds hold at every enumerated seed list (BdOK).
    kAt, glOf, revL_glOf, len_glOf, nthL_layerAux     the layer list
    statOK_glOf, fanAll_glOf                          the static and fan-in/size conditions
    acc_majority                                      S1 + S2
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSeedPrefix
import lib.acc.AccCertPos

namespace LibAccToLCGL
open Found.Pnp815 LibMod LibZp LibAccMultilin LibAccRSCount LibAccGoodMajor LibAccTopMaj LibAccTopMajS LibAccLayerC
  LibAccTimedSlots LibAccPrimeList LibAccToLC LibAccToLCShape LibAccCertPos LibAccDepthSeed LibAccDepthBd
  LibAccTopMajC LibAccGateRare LibAccSeedPrefix

/-- the prime index of layer l: ps[(l-1) mod (r+1)] when that index is below r, kd otherwise. -/
def kAt (R : Nat) (ps : List Nat) (kd : Nat) : Nat → Nat
  | 0 => kd
  | l + 1 => match Nat.blt (md (R + 1) l) R with
    | true => nthD ps (md (R + 1) l)
    | false => kd

/-- layers L, L-1, …, 1 of the slots S with their parameters. -/
def glOf (S : List Slot) (R : Nat) (ps : List Nat) (kd n t : Nat) : Nat → GL
  | 0 => []
  | L + 1 => (layerOf S (L + 1), kAt R ps kd (L + 1), n, t) :: glOf S R ps kd n t L

theorem revL_glOf (S : List Slot) (R : Nat) (ps : List Nat) (kd n t : Nat) :
    ∀ L, revL (gatesG (glOf S R ps kd n t L)) = layersUpTo S L
  | 0 => rfl
  | L + 1 => by
    show revL (gatesG (glOf S R ps kd n t L)) ++ [layerOf S (L + 1)] = layersUpTo S L ++ [layerOf S (L + 1)]
    rw [revL_glOf S R ps kd n t L]

theorem len_glOf (S : List Slot) (R : Nat) (ps : List Nat) (kd n t : Nat) : ∀ L, (glOf S R ps kd n t L).length = L
  | 0 => rfl
  | L + 1 => by show (glOf S R ps kd n t L).length + 1 = L + 1; rw [len_glOf S R ps kd n t L]

theorem nthL_layerAux (l : Nat) : ∀ (S : List Slot) (k j : Nat) (g : LG), nthL (layerAux l k S) j = some g →
    j < S.length ∧ g = gateAt l (k + j) (nthS S j)
  | [], _, _, _, h => nomatch h
  | s :: _, k, 0, g, h => ⟨Nat.zero_lt_succ _, (Option.some.inj h).symm⟩
  | _ :: S, k, j + 1, g, h =>
    match nthL_layerAux l S (k + 1) j g h with
    | ⟨h1, h2⟩ => ⟨Nat.succ_lt_succ h1, by
        have e : k + 1 + j = k + (j + 1) := by lib_nat
        rw [h2, e]; rfl⟩

theorem blt_true {a b : Nat} (h : a < b) : Nat.blt a b = true := Nat.ble_eq_true_of_le h

theorem lt_of_blt {a b : Nat} (h : Nat.blt a b = true) : a < b := Nat.le_of_ble_eq_true h

theorem kAt_eq (R : Nat) (ps : List Nat) (kd L i : Nat) (h1 : md (R + 1) L = i) (h2 : i < R) :
    kAt R ps kd (L + 1) = nthD ps i := by
  show (match Nat.blt (md (R + 1) L) R with | true => nthD ps (md (R + 1) L) | false => kd) = nthD ps i
  rw [h1, blt_true h2]

theorem kAt_ok (R : Nat) (ps : List Nat) (kd : Nat) (hkd : 1 ≤ kd ∧ Prime1 kd)
    (hps : ∀ i, i < R → 1 ≤ nthD ps i ∧ Prime1 (nthD ps i)) : ∀ l, 1 ≤ kAt R ps kd l ∧ Prime1 (kAt R ps kd l)
  | 0 => hkd
  | L + 1 => by
    show 1 ≤ (match Nat.blt (md (R + 1) L) R with | true => nthD ps (md (R + 1) L) | false => kd) ∧
      Prime1 (match Nat.blt (md (R + 1) L) R with | true => nthD ps (md (R + 1) L) | false => kd)
    cases hb : Nat.blt (md (R + 1) L) R with
    | true => exact hps _ (lt_of_blt hb)
    | false => exact hkd

/-- the LayerPrime property of the slots, as AccToLCShape.layer_prime gives it. -/
def PrimeAt (S : List Slot) (R : Nat) (ps : List Nat) : Prop :=
  ∀ l j p e, j < S.length → (gateAt l j (nthS S j)).1 = GK.modK p e →
    ∃ h i, i < R ∧ l = (R + 1) * h + i + 1 ∧ p = nthD ps i + 1

theorem statOK_glOf (S : List Slot) (R : Nat) (ps : List Nat) (kd n t : Nat) (hkd : 1 ≤ kd ∧ Prime1 kd)
    (hps : ∀ i, i < R → 1 ≤ nthD ps i ∧ Prime1 (nthD ps i)) (hP : PrimeAt S R ps) :
    ∀ L, StatOK (glOf S R ps kd n t L)
  | 0 => trivial
  | L + 1 => by
    refine ⟨⟨(kAt_ok R ps kd hkd hps (L + 1)).1, (kAt_ok R ps kd hkd hps (L + 1)).2, fun j g hj p e hg => ?_⟩,
      statOK_glOf S R ps kd n t hkd hps hP L⟩
    match nthL_layerAux (L + 1) S 0 j g hj with
    | ⟨h1, h2⟩ =>
      rw [h2, Nat.zero_add] at hg
      match hP (L + 1) j p e h1 hg with
      | ⟨h, i, hi, hl, hp⟩ =>
        have hL : L = (R + 1) * h + i := Nat.succ.inj hl
        have hmd : md (R + 1) L = i := (md_unique (Nat.lt_succ_of_lt hi) hL).1
        rw [kAt_eq R ps kd L i hmd hi]; exact hp

/-- the gates of the slots have fan-in ≤ B (pass gates and modK gates are free). -/
def FanS (B : Nat) (S : List Slot) : Prop := ∀ j, j < S.length → FanLe B (nthS S j).2

theorem fan_layerAux (B l : Nat) : ∀ (S : List Slot) (k : Nat), FanS B S → FanLeL B (layerAux l k S)
  | [], _, _ => trivial
  | s :: S, k, h => by
    refine ⟨?_, fan_layerAux B l S (k + 1) (fun j hj => h (j + 1) (Nat.succ_lt_succ hj))⟩
    show FanLe B (match Nat.beq s.1 l with | true => s.2 | false => (GK.passK, [(k, false)]))
    cases Nat.beq s.1 l with
    | true => exact h 0 (Nat.zero_lt_succ _)
    | false => trivial

theorem pow_le_base {a b : Nat} (h : a ≤ b) : ∀ t, a ^ t ≤ b ^ t
  | 0 => Nat.le_refl 1
  | t + 1 => Nat.mul_le_mul (pow_le_base h t) h

theorem fanAll_glOf (S : List Slot) (R : Nat) (ps : List Nat) (kd B t Lt : Nat) (hkd : 1 ≤ kd ∧ Prime1 kd)
    (hps : ∀ i, i < R → 1 ≤ nthD ps i ∧ Prime1 (nthD ps i)) (hF : FanS B S) (hs : 2 * Lt * S.length < 2 ^ t) :
    ∀ L, FanAllLe Lt (glOf S R ps kd B t L)
  | 0 => trivial
  | L + 1 => by
    refine ⟨⟨fan_layerAux B (L + 1) S 0 hF, ?_⟩, fanAll_glOf S R ps kd B t Lt hkd hps hF hs L⟩
    show 2 * Lt * (layerOf S (L + 1)).length < (kAt R ps kd (L + 1) + 1) ^ t
    rw [len_layerOf]
    exact Nat.lt_of_lt_of_le hs (pow_le_base (Nat.succ_le_succ (kAt_ok R ps kd hkd hps (L + 1)).1) t)

theorem fanS_varSlots (B : Nat) : ∀ n, FanS B (varSlots n)
  | 0 => fun _ hj => absurd hj (Nat.not_lt_zero _)
  | n + 1 => fun j hj => by
    show FanLe B (nthS (varSlots n ++ [(0, (GK.passK, []))]) j).2
    match Nat.lt_or_ge j (varSlots n).length with
    | Or.inl h => rw [nthS_app_l _ _ j h]; exact fanS_varSlots B n j h
    | Or.inr h =>
      match Nat.le.dest h with
      | ⟨i, hi⟩ =>
        rw [← hi, nthS_app_r]
        match i with
        | 0 => trivial
        | i + 1 =>
          have hj' := hj
          rw [← hi] at hj'
          show FanLe B (nthS [] i).2
          exact absurd hj' (by
            show ¬ ((varSlots n).length + (i + 1) < (varSlots n ++ [(0, (GK.passK, []))]).length)
            rw [lenA]
            exact Nat.not_lt_of_ge (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le i)) _))

theorem fanS_app (B : Nat) (A C : List Slot) (hA : FanS B A) (hC : FanS B C) : FanS B (A ++ C) := fun j hj => by
  match Nat.lt_or_ge j A.length with
  | Or.inl h => rw [nthS_app_l A C j h]; exact hA j h
  | Or.inr h =>
    match Nat.le.dest h with
    | ⟨i, hi⟩ =>
      have hi' : i < C.length := by rw [lenA, ← hi] at hj; exact Nat.lt_of_add_lt_add_left hj
      rw [← hi, nthS_app_r]; exact hC i hi'

theorem fanS_of_allSl (B : Nat) (C : List Slot) (h : AllSl (fun s => s.2.2.length ≤ B) C) : FanS B C := fun j hj => by
  have h1 := h j hj
  show (match (nthS C j).2.1 with
    | .andK => (nthS C j).2.2.length ≤ B | .orK => (nthS C j).2.2.length ≤ B | .passK => True | .modK _ _ => True)
  cases (nthS C j).2.1 with
  | andK => exact h1
  | orK => exact h1
  | passK => trivial
  | modK _ _ => trivial

/-- **S1 + S2:** an ACC0 formula f with certificates equals the top majority over the seed lists of the folded
    polynomials of its layered circuit, at every input x (polynomial bounds BdOK at every enumerated seed list). -/
theorem acc_majority (n R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (f : AF) (kd B t : Nat)
    (Bd : List (Nat × Nat)) (x : Nat → Bool)
    (hR : ps.length ≤ R) (hv : VarsOK n f) (hc : ModsOK (CertP ps fac) f)
    (hkd : 1 ≤ kd ∧ Prime1 kd) (hps : ∀ i, i < R → 1 ≤ nthD ps i ∧ Prime1 (nthD ps i))
    (hB : fanA f ≤ B) (hRB : R ≤ B)
    (hs : 2 * ((R + 1) * dpA f) * (toSlots n R ps fac f).length < 2 ^ t)
    (hBd : ∀ σ, InP (lbs (varL n x) (glOf (toSlots n R ps fac f) R ps kd B t ((R + 1) * dpA f))) σ →
      BdOK (layT (glOf (toSlots n R ps fac f) R ps kd B t ((R + 1) * dpA f)) σ) Bd) :
    evA x f = majZ (totP (lbs (varL n x) (glOf (toSlots n R ps fac f) R ps kd B t ((R + 1) * dpA f))))
      (Int.ofNat (cntP (lbs (varL n x) (glOf (toSlots n R ps fac f) R ps kd B t ((R + 1) * dpA f)))
        (fun σ => bv (outS n (glOf (toSlots n R ps fac f) R ps kd B t ((R + 1) * dpA f)) Bd
          (compF R ps fac f n).2 x σ)))) := by
  have hcOK : ModsOK (CertOK ps fac) f := mods_mono _ _ (fun _ h => h.1) f hc
  have hval := layer_value n R ps fac f x hR hv hcOK
  have hPr : PrimeAt (toSlots n R ps fac f) R ps := fun l j p e hj hg =>
    match layer_prime n R ps fac f hR hcOK l j p e hj hg with
    | ⟨h, i, h1, h2, h3, _⟩ => ⟨h, i, h1, h2, h3⟩
  have hSt := statOK_glOf (toSlots n R ps fac f) R ps kd B t hkd hps hPr ((R + 1) * dpA f)
  have hFS : FanS B (toSlots n R ps fac f) :=
    fanS_app B _ _ (fanS_varSlots B n)
      (fanS_of_allSl B _ (fanin_F R ps fac f n B hB hRB (mods_mono _ _ (certP_pieces ps fac R hR) f hc)))
  have hs' : 2 * (glOf (toSlots n R ps fac f) R ps kd B t ((R + 1) * dpA f)).length * (toSlots n R ps fac f).length < 2 ^ t := by
    rw [len_glOf]; exact hs
  have hFA := fanAll_glOf (toSlots n R ps fac f) R ps kd B t _ hkd hps hFS hs' ((R + 1) * dpA f)
  have hbad := good_major_le (varL n x) _ hFA
  have hC : (toLC n R ps fac f).1 = revL (gatesG (glOf (toSlots n R ps fac f) R ps kd B t ((R + 1) * dpA f))) :=
    (revL_glOf _ R ps kd B t _).symm
  have hm := top_maj n (toLC n R ps fac f) _ Bd hC hSt x hBd hbad
  rw [← hval]
  exact hm

end LibAccToLCGL

#print axioms LibAccToLCGL.revL_glOf
#print axioms LibAccToLCGL.len_glOf
#print axioms LibAccToLCGL.nthL_layerAux
#print axioms LibAccToLCGL.kAt_eq
#print axioms LibAccToLCGL.kAt_ok
#print axioms LibAccToLCGL.statOK_glOf
#print axioms LibAccToLCGL.fan_layerAux
#print axioms LibAccToLCGL.pow_le_base
#print axioms LibAccToLCGL.fanAll_glOf
#print axioms LibAccToLCGL.fanS_varSlots
#print axioms LibAccToLCGL.fanS_app
#print axioms LibAccToLCGL.fanS_of_allSl
#print axioms LibAccToLCGL.acc_majority

#print axioms LibAccToLCGL.blt_true
#print axioms LibAccToLCGL.lt_of_blt

/-
  lib/acc/AccSeedBd.lean — T46 shared library, P vs NP cell 5' (round 34, step (c') of the conversion Conv): the layer
  bounds (degree Eb, norm BP of the gate polynomials, AccMajFinal.bdOf) hold for every seed of the explicit seed list
  (AccListed.seedL) and also for the empty default seed [] used past the end of the list, so they hold at every seed
  number σ of the side-by-side construction.
    AllL, allL_consL, allL_nthD       a property of all list elements passes to products and to nthD
    allL_tupL                         every listed seed tuple is a TupB tuple
    eb_mono0, bp_mono0, bdOK_nil      the bounds for the empty seed are below the bounds for t rounds
    bdOK_nth                          BdOK (layT Gl (nthD [] (seedL (lbs v Gl)) σ)) (bdOf E Gl) for every σ
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccConvBT

namespace LibAccSeedBd
open LibAccDepthSeed LibAccDepthBd LibAccSubstI LibAccListed LibAccRSCount LibAccRSRounds LibAccGoodSeed
  LibAccGoodMajor LibAccTopMajS LibAccTopMajC LibAccLayerDeg LibAccLayerNorm LibAccLayerNormP LibAccMajFinal
  LibAccPrimeList LibAccNormI LibAccGateI

def AllL {X : Type} (P : X → Prop) : List X → Prop
  | [] => True
  | x :: l => P x ∧ AllL P l

theorem allL_app {X : Type} (P : X → Prop) : ∀ a b : List X, AllL P a → AllL P b → AllL P (a ++ b)
  | [], _, _, hb => hb
  | _ :: a, b, ha, hb => ⟨ha.1, allL_app P a b ha.2 hb⟩

theorem allL_map {X : Type} (P : List X → Prop) (a : X) (Q : List X → Prop) (h : ∀ as, Q as → P (a :: as)) :
    ∀ l2 : List (List X), AllL Q l2 → AllL P (l2.map (fun as => a :: as))
  | [], _ => trivial
  | as :: l2, hl => ⟨h as hl.1, allL_map P a Q h l2 hl.2⟩

theorem allL_consL {X : Type} (P1 : X → Prop) (P2 P : List X → Prop) (h : ∀ a as, P1 a → P2 as → P (a :: as))
    (l2 : List (List X)) (h2 : AllL P2 l2) : ∀ l1 : List X, AllL P1 l1 → AllL P (consL l1 l2)
  | [], _ => trivial
  | a :: l, h1 => allL_app P _ _ (allL_map P a P2 (fun as hs => h a as h1.1 hs) l2 h2) (allL_consL P1 P2 P h l2 h2 l h1.2)

theorem allL_nthD {X : Type} (P : X → Prop) (d : X) (hd : P d) : ∀ (l : List X), AllL P l → ∀ σ, P (nthD d l σ)
  | [], _, _ => hd
  | _ :: _, h, 0 => h.1
  | _ :: l, h, σ + 1 => allL_nthD P d hd l h.2 σ

theorem allL_rangeL (p : Nat) : ∀ n, n ≤ p → AllL (fun a => a < p) (rangeL n)
  | 0, _ => trivial
  | n + 1, h => allL_app _ _ _ (allL_rangeL p n (Nat.le_of_succ_le h)) ⟨h, trivial⟩

theorem allL_vecL (p : Nat) : ∀ n, AllL (VecB p n) (vecL p n)
  | 0 => ⟨rfl, trivial⟩
  | n + 1 => allL_consL (fun a => a < p) (VecB p n) (VecB p (n + 1)) (fun _ _ h1 h2 => ⟨h1, h2⟩)
      (vecL p n) (allL_vecL p n) (rangeL p) (allL_rangeL p p (Nat.le_refl p))

theorem allL_tupL (p n : Nat) : ∀ t, AllL (TupB p n t) (tupL p n t)
  | 0 => ⟨rfl, trivial⟩
  | t + 1 => allL_consL (VecB p n) (TupB p n t) (TupB p n (t + 1)) (fun _ _ h1 h2 => ⟨h1, h2⟩)
      (tupL p n t) (allL_tupL p n t) (vecL p n) (allL_vecL p n)

theorem maxN_le' {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c) : maxN a b ≤ c := by
  unfold maxN
  cases Nat.ble a b with
  | true => exact hb
  | false => exact ha

theorem eb_mono0 (k t E : Nat) : Eb k 0 E ≤ Eb k t E :=
  maxN_le' (by rw [Nat.zero_mul]; exact Nat.zero_le _) (le_maxR _ _)

theorem bp_mono0 (F k t E : Nat) (hF : 1 ≤ F) : BP F k 0 E ≤ BP F k t E :=
  le_pow_mono (Nat.le_trans hF (Nat.le_trans (Nat.le_mul_of_pos_left F (Nat.zero_lt_succ 7))
      (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ k)))) (Nat.le_refl _) (eb_mono0 k t E)

theorem degLe_mono' {D D' : Nat} (h : D ≤ D') : ∀ r : PolI, degLe D r → degLe D' r
  | [], _ => trivial
  | (_, _) :: r, hr => ⟨Nat.le_trans hr.1 h, degLe_mono' h r hr.2⟩

theorem bdOK_nil (E : Nat) : ∀ Gl : GL, GLStat E Gl → BdOK (layT Gl []) (bdOf E Gl)
  | [], _ => trivial
  | (gs, k, n, t) :: Gl, ⟨⟨hk, hn, hg⟩, hS⟩ =>
    match layer_bdP n k 0 E hn hk gs [] rfl trivial hg with
    | ⟨h1, hq⟩ =>
      ⟨⟨Nat.le_trans h1 (bp_mono0 n k t E hn), fun i =>
        ⟨degLe_mono' (eb_mono0 k t E) _ (hq i).1, Nat.le_trans (hq i).2 (bp_mono0 n k t E hn)⟩⟩,
       bdOK_nil E Gl hS⟩

theorem allL_seed (v : List Bool) (E : Nat) : ∀ Gl : GL, GLStat E Gl →
    AllL (fun σ => BdOK (layT Gl σ) (bdOf E Gl)) (seedL (lbs v Gl))
  | [], _ => ⟨trivial, trivial⟩
  | (gs, k, n, t) :: Gl, ⟨⟨hk, hn, hg⟩, hS⟩ =>
    allL_consL (TupB (k + 1) n t) (fun σ => BdOK (layT Gl σ) (bdOf E Gl))
      (fun σ => BdOK (layT ((gs, k, n, t) :: Gl) σ) (bdOf E ((gs, k, n, t) :: Gl)))
      (fun s _ h1 h2 => ⟨layer_bdP n k t E hn hk gs s (tup_len (k + 1) n t s h1) (ent_tup k n t s h1) hg, h2⟩)
      (seedL (lbs v Gl)) (allL_seed v E Gl hS) (tupL (k + 1) n t) (allL_tupL (k + 1) n t)

/-- **The layer bounds hold at every seed number.** -/
theorem bdOK_nth (v : List Bool) (E : Nat) (Gl : GL) (hS : GLStat E Gl) (σ : Nat) :
    BdOK (layT Gl (nthD [] (seedL (lbs v Gl)) σ)) (bdOf E Gl) :=
  allL_nthD (fun σ => BdOK (layT Gl σ) (bdOf E Gl)) [] (bdOK_nil E Gl hS) _ (allL_seed v E Gl hS) σ

end LibAccSeedBd

#print axioms LibAccSeedBd.allL_app
#print axioms LibAccSeedBd.allL_map
#print axioms LibAccSeedBd.allL_consL
#print axioms LibAccSeedBd.allL_nthD
#print axioms LibAccSeedBd.allL_rangeL
#print axioms LibAccSeedBd.allL_vecL
#print axioms LibAccSeedBd.allL_tupL
#print axioms LibAccSeedBd.maxN_le'
#print axioms LibAccSeedBd.eb_mono0
#print axioms LibAccSeedBd.bp_mono0
#print axioms LibAccSeedBd.degLe_mono'
#print axioms LibAccSeedBd.bdOK_nil
#print axioms LibAccSeedBd.allL_seed
#print axioms LibAccSeedBd.bdOK_nth

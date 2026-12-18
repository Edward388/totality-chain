/-
  lang/PickSplit — the level factor splits along the roots that pass its test (LGL P2d-0, T4, K7c, MG9d-3c-3h,
  toward the roots of the layer polynomial in Tower.galois). Filtering indices by a test on the samples and then
  sampling is filtering the samples (filt_map_eq). If the samples of a list are pairwise distinct up to D modulo
  M = ℓ^K0 and the test "G(s) is a multiple of P N + 2" has P N + 2 a multiple of ℓ^K0, then the passing samples
  are approximate roots of G up to M (allRoot_pass), and lang/HSplitC.split_all gives
      D^k · G = Π_(passing s) (x − s) · Q + M · E                                                   (split_pass)
  in the layer ℤ[y]/(w).
    filt_map_eq, allRoot_pass, split_pass
  Lean 4 core plus lang/RootFix; proofs by hand (lib_ring), no axioms.
-/
import lang.RootFix
import lib.RingTac

namespace PickSplit

open DetChain LibRing
open LibInt (intR)
open LibPoly (ev)
open Found.Mot60 (ZTest)
open PolQuotZ (QT qRing)
open AdjRootZ (iota)
open LocDich (intZT)
open HSplitC (AllPair AllRoot)
open HSplitB (Split)
open FiltCount (filt filt_t filt_f)
open RootFix (pT)

/-- **filtering indices by a test on the samples, then sampling, is filtering the samples.** -/
theorem filt_map_eq {A B : Type} (p : B → Bool) (f : A → B) :
    ∀ l : List A, (filt (fun i => p (f i)) l).map f = filt p (l.map f)
  | [] => rfl
  | a :: l => by
    show (filt (fun i => p (f i)) (a :: l)).map f = filt p (f a :: l.map f)
    cases h : p (f a) with
    | true =>
      rw [filt_t (fun i => p (f i)) a l h, filt_t p (f a) (l.map f) h]
      show f a :: (filt (fun i => p (f i)) l).map f = f a :: filt p (l.map f)
      rw [filt_map_eq p f l]
    | false =>
      rw [filt_f (fun i => p (f i)) a l h, filt_f p (f a) (l.map f) h]
      exact filt_map_eq p f l

/-- **the passing samples are approximate roots of G up to ℓ^K0.** -/
theorem allRoot_pass (w : List Int) (P : Nat → Nat) (G : List (QT intR intZT w)) (N j K0 : Nat)
    (hP : Exists fun c : Nat => P N + 1 + 1 = (j + 2) ^ K0 * c) (T : List (QT intR intZT w)) :
    AllRoot (qRing intR intZT w) ((iota intR intZT w).f (Int.ofNat ((j + 2) ^ K0))) G (filt (pT P w G N) T) :=
  fun t ht => by
    obtain ⟨c, hc⟩ := hP
    obtain ⟨a, ha⟩ := DivTestK.dvK_true (P N) w _ (FiltCount.mem_filt (pT P w G N) t T ht).2
    refine ⟨(qRing intR intZT w).mul ((iota intR intZT w).f (Int.ofNat c)) a, ?_⟩
    rw [ha, hc, RootFix.iota_nat_mul w ((j + 2) ^ K0) c]
    generalize (iota intR intZT w).f (Int.ofNat ((j + 2) ^ K0)) = X
    generalize (iota intR intZT w).f (Int.ofNat c) = Y
    lib_ring

/-- **the level factor splits along the passing samples**: D^k G = Π (x − s) Q + ℓ^K0 E. -/
theorem split_pass (w : List Int) (Zq : ZTest (qRing intR intZT w)) (P : Nat → Nat) (G : List (QT intR intZT w))
    (N j K0 : Nat) (hP : Exists fun c : Nat => P N + 1 + 1 = (j + 2) ^ K0 * c) (D : QT intR intZT w)
    (s : Nat → QT intR intZT w) (l : List Nat)
    (hl : AllPair (qRing intR intZT w) ((iota intR intZT w).f (Int.ofNat ((j + 2) ^ K0))) D (l.map s)) :
    Exists fun k : Nat => Split (qRing intR intZT w) Zq ((iota intR intZT w).f (Int.ofNat ((j + 2) ^ K0)))
      (pw (qRing intR intZT w) D k) G ((filt (fun i => pT P w G N (s i)) l).map s) := by
  rw [filt_map_eq (pT P w G N) s l]
  exact HSplitC.split_all (qRing intR intZT w) Zq _ D G _
    (FiltCount.allPair_filt (qRing intR intZT w) _ D (pT P w G N) (l.map s) hl)
    (allRoot_pass w P G N j K0 hP (l.map s))

end PickSplit

#print axioms PickSplit.filt_map_eq
#print axioms PickSplit.allRoot_pass
#print axioms PickSplit.split_pass

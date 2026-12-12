/-
  bsd/TrivTor.lean — the curve E as a candidate torsor of itself: the parts of T39F-E1 that need no addition law.

    E1a  locTriv_E   : LocTriv ⟨2, [eqE E], mu⟩ for every E and every mu — the point O = [0 : 1 : 0] is a primitive
                       solution mod every p^k (all monomials of the Weierstrass cubic contain X or Z) and a real point
                       with max |w_i| = 1 where the cubic vanishes
    E1b  pt_over_nf  : ∃ g, NF g ∧ ∃ c, PtX g 2 [eqE E] c — the point O over the number field Q(sqrt 2) = Q[t]/(t^2 - 2),
                       with NF g2 from the annex contribution T39F-E3 (Yoonsu Lee, open annex pull request #20)

  Remaining for T39F-E1 (BSD_MAP Open steps): E1c the addition law as a cover, E1d the action laws, E1e simple
  transitivity.

  Lean 4 core, hand proofs, no axioms.
-/
import annex.Contrib.Edward388.T39FE3

namespace TrivTor
open LibRat LibIntOrder Open.RQ Open.BSDF Contrib.Edward388.T39FE3

/-! ## Folding a list that adds only zeros -/

def AllL {β : Type} (P : β → Prop) : List β → Prop
  | [] => True
  | a :: l => P a ∧ AllL P l

theorem fold_fix {A β : Type} (f : A → β → A) (z : A) (P : β → Prop) (hf : ∀ m, P m → f z m = z) :
    ∀ p : List β, AllL P p → p.foldl f z = z
  | [], _ => rfl
  | m :: p, h => by
    show p.foldl f (f z m) = z
    rw [hf m h.1]
    exact fold_fix f z P hf p h.2

/-! ## E1a: local points -/

def w0 : List Int := [0, 1, 0]

/-- Every monomial of the Weierstrass cubic contains X or Z, so it vanishes at (0, 1, 0). -/
theorem monoInt_O (E : WCurve) : AllL (fun m : Int × List Nat => monoG (· * ·) (1 : Int) m.2 w0 = 0) (eqE E) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩

theorem evalInt_zero (p : IPoly) (h : AllL (fun m : Int × List Nat => monoG (· * ·) (1 : Int) m.2 w0 = 0) p) :
    evalInt p w0 = 0 := by
  show List.foldl (fun (s : Int) (m : Int × List Nat) => s + id m.1 * monoG (· * ·) 1 m.2 w0) 0 p = 0
  exact fold_fix (fun (s : Int) (m : Int × List Nat) => s + id m.1 * monoG (· * ·) 1 m.2 w0) 0
    (fun m => monoG (· * ·) (1 : Int) m.2 w0 = 0)
    (fun m h => by
      show 0 + m.1 * monoG (· * ·) 1 m.2 w0 = 0
      rw [h]; lib_int)
    p h

theorem evalInt_O (E : WCurve) : evalInt (eqE E) w0 = 0 := evalInt_zero (eqE E) (monoInt_O E)

/-- A prime does not divide 1. -/
theorem not_dvd_one (p : Nat) (hp : Prime p) : ¬ (Int.ofNat p ∣ 1) := by
  intro ⟨c, hc⟩
  cases c with
  | ofNat c =>
    have h1 : Int.ofNat 1 = Int.ofNat (p * c) := hc
    have h2 : 1 = p * c := Int.ofNat.inj h1
    cases c with
    | zero => exact Nat.noConfusion h2
    | succ c =>
      have h3 : 2 ≤ 1 := by
        have : p ≤ p * c + p := Nat.le_add_left p (p * c)
        exact Nat.le_trans hp.1 (h2 ▸ this)
      exact Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h3)
  | negSucc c =>
    have h1 : (1 : Int) = Int.negOfNat (p * (c + 1)) := hc
    cases hx : p * (c + 1) with
    | zero =>
      rw [hx] at h1
      have h2 : Int.ofNat 1 = Int.ofNat 0 := h1
      exact Nat.noConfusion (Int.ofNat.inj h2)
    | succ x =>
      rw [hx] at h1
      have h2 : Int.ofNat 1 = Int.negSucc x := h1
      exact nomatch h2

def wq : List Q := [zeroQ, oneQ, zeroQ]

theorem monoQ_O (E : WCurve) : AllL (fun m : Int × List Nat => monoG mulQ oneQ m.2 wq = zeroQ) (eqE E) :=
  ⟨zero_eq _ rfl, zero_eq _ rfl, zero_eq _ rfl, zero_eq _ rfl, zero_eq _ rfl, zero_eq _ rfl, zero_eq _ rfl, trivial⟩

theorem evalQ_zero (p : IPoly) (h : AllL (fun m : Int × List Nat => monoG mulQ oneQ m.2 wq = zeroQ) p) :
    evalQ p wq = zeroQ := by
  show List.foldl (fun (s : Q) (m : Int × List Nat) => addQ s (mulQ (qI m.1) (monoG mulQ oneQ m.2 wq))) zeroQ p = zeroQ
  exact fold_fix (fun (s : Q) (m : Int × List Nat) => addQ s (mulQ (qI m.1) (monoG mulQ oneQ m.2 wq))) zeroQ
    (fun m => monoG mulQ oneQ m.2 wq = zeroQ)
    (fun m h => by
      show addQ zeroQ (mulQ (qI m.1) (monoG mulQ oneQ m.2 wq)) = zeroQ
      rw [h, mul_zeroQ, add_zeroQ])
    p h

theorem evalQ_O (E : WCurve) : evalQ (eqE E) wq = zeroQ := evalQ_zero (eqE E) (monoQ_O E)

theorem absQ_zero : absQ zeroQ = zeroQ := rfl
theorem absQ_one : absQ oneQ = oneQ := rfl

/-- 0 < n gives 0 ≤ n. -/
theorem nn_of_pos (n : Int) (h : 0 < n) : Int.NonNeg n := by
  obtain ⟨k, hk⟩ := nonneg_ofNat (show Int.NonNeg (n - (0 + 1)) from h)
  have e : n = Int.ofNat (k + 1) := by
    calc n = (n - (0 + 1)) + 1 := by lib_int
      _ = Int.ofNat k + 1 := by rw [hk]
      _ = Int.ofNat (k + 1) := rfl
  rw [e]; exact Int.NonNeg.mk _

theorem le_zero_pos (ε : Q) (h : PosQ ε) : leQ zeroQ ε := by
  show Int.NonNeg (ε.num * Int.ofNat zeroQ.den - zeroQ.num * Int.ofNat ε.den)
  have z1 : zeroQ.num = 0 := rfl
  have z2 : zeroQ.den = 1 := rfl
  rw [z1, z2]
  have e : ε.num * Int.ofNat 1 - 0 * Int.ofNat ε.den = ε.num := by lib_int
  rw [e]; exact nn_of_pos _ h

/-- **T39F-E1a.** E (with any action data) has a point mod every p^k and a real point. -/
theorem locTriv_E (E : WCurve) (mu : List (List IPoly)) : LocTriv ⟨2, [eqE E], mu⟩ := by
  refine ⟨fun p k hp => ?_, fun ε hε => ?_⟩
  · refine ⟨w0, rfl, ⟨1, List.Mem.tail _ (List.Mem.head _), not_dvd_one p hp⟩, ?_⟩
    intro e he
    cases he with
    | head => exact ⟨0, by rw [evalInt_O]; lib_int⟩
    | tail _ h => exact nomatch h
  · refine ⟨wq, rfl, ?_, ⟨oneQ, List.Mem.tail _ (List.Mem.head _), absQ_one⟩, ?_⟩
    · intro a ha
      cases ha with
      | head => exact Int.NonNeg.mk 1
      | tail _ ha =>
        cases ha with
        | head => exact Int.NonNeg.mk 0
        | tail _ ha =>
          cases ha with
          | head => exact Int.NonNeg.mk 1
          | tail _ ha => exact nomatch ha
    · intro e he
      cases he with
      | head => rw [evalQ_O, absQ_zero]; exact le_zero_pos ε hε
      | tail _ h => exact nomatch h

/-! ## E1b: a point over the number field Q(sqrt 2) -/

theorem isz_zeroQ : isZeroQ zeroQ = true := rfl

theorem pnorm_pmul_nil : ∀ x : QP, pnorm (pmul x []) = []
  | [] => rfl
  | y :: x => by
    show pnorm (zeroQ :: pmul x []) = []
    rw [pnorm_cons, pnorm_pmul_nil x]
    exact pcons_nil_t zeroQ isz_zeroQ

theorem pmodAux_succ (g a : QP) (f : Nat) :
    pmodAux g (f + 1) a = (if (pnorm a).length < g.length then pnorm a
      else pmodAux g f (padd (pnorm a) (pscale (negQ (lastD (pnorm a) zeroQ)) (pshift ((pnorm a).length - g.length) g)))) :=
  rfl

theorem pmod_g2_of (a : QP) (h : pnorm a = []) : pmod g2 a = [] := by
  show pmodAux g2 (a.length + 1) a = []
  rw [pmodAux_succ, h]
  rfl

theorem kmul_nil (c : QP) : kmul g2 c [] = [] := pmod_g2_of _ (pnorm_pmul_nil c)

def O2 : List QP := OK g2

theorem kone_g2 : kone g2 = [qI 1] := rfl

set_option maxHeartbeats 1000000 in
theorem monoK_O (E : WCurve) : AllL (fun m : Int × List Nat => monoG (kmul g2) (kone g2) m.2 O2 = []) (eqE E) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩

theorem evalK_zero (p : IPoly) (h : AllL (fun m : Int × List Nat => monoG (kmul g2) (kone g2) m.2 O2 = []) p) :
    evalK g2 p O2 = [] := by
  show List.foldl (fun (s : QP) (m : Int × List Nat) => kadd g2 s (kmul g2 (kofInt g2 m.1) (monoG (kmul g2) (kone g2) m.2 O2))) [] p = []
  exact fold_fix (fun (s : QP) (m : Int × List Nat) => kadd g2 s (kmul g2 (kofInt g2 m.1) (monoG (kmul g2) (kone g2) m.2 O2))) []
    (fun m => monoG (kmul g2) (kone g2) m.2 O2 = [])
    (fun m h => by
      show kadd g2 [] (kmul g2 (kofInt g2 m.1) (monoG (kmul g2) (kone g2) m.2 O2)) = []
      rw [h, kmul_nil]
      rfl)
    p h

theorem evalK_O (E : WCurve) : evalK g2 (eqE E) O2 = [] := evalK_zero (eqE E) (monoK_O E)

/-- **T39F-E1b.** E has a point (O) over a number field in the sense of the chain. -/
theorem pt_over_nf (E : WCurve) : ∃ g, NF g ∧ ∃ c, PtX g 2 [eqE E] c := by
  refine ⟨g2, nf_g2, O2, ⟨rfl, ?_, ⟨kone g2, List.Mem.tail _ (List.Mem.head _), ?_⟩⟩, ?_⟩
  · intro a ha
    cases ha with
    | head => rfl
    | tail _ ha =>
      cases ha with
      | head => rfl
      | tail _ ha =>
        cases ha with
        | head => rfl
        | tail _ ha => exact nomatch ha
  · intro h
    have h' : [qI 1] = ([] : QP) := kone_g2.symm.trans h
    exact nomatch h'
  · intro e he
    cases he with
    | head => exact evalK_O E
    | tail _ h => exact nomatch h

end TrivTor

#print axioms TrivTor.fold_fix
#print axioms TrivTor.monoInt_O
#print axioms TrivTor.evalInt_zero
#print axioms TrivTor.evalInt_O
#print axioms TrivTor.not_dvd_one
#print axioms TrivTor.monoQ_O
#print axioms TrivTor.evalQ_zero
#print axioms TrivTor.evalQ_O
#print axioms TrivTor.absQ_zero
#print axioms TrivTor.absQ_one
#print axioms TrivTor.nn_of_pos
#print axioms TrivTor.le_zero_pos
#print axioms TrivTor.locTriv_E
#print axioms TrivTor.isz_zeroQ
#print axioms TrivTor.pnorm_pmul_nil
#print axioms TrivTor.pmodAux_succ
#print axioms TrivTor.pmod_g2_of
#print axioms TrivTor.kmul_nil
#print axioms TrivTor.kone_g2
#print axioms TrivTor.monoK_O
#print axioms TrivTor.evalK_zero
#print axioms TrivTor.evalK_O
#print axioms TrivTor.pt_over_nf

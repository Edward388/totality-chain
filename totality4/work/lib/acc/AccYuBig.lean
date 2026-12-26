/-
  lib/acc/AccYuBig.lean — T46 shared library, P vs NP cell 5' (round 612, Yu ladder Y7e). The large-gate bound under
  Yu's condition: in an XOR of MOD_3 gates (0/1 weights) computing b2, suppose the gates with more than s inputs are
  among g < m + 1 and their indicator vectors over F_3 are independent with every i-dimensional subspace of their
  span of support at least 4i - 2. Then the M >= n - 2(m + 1) inputs left free satisfy M*M <= M + r*s*s (yu_big).
  This replaces the private-inputs hypothesis of few_big (AccFewBig) by Yu's support condition.
    gsum_cnt, kil_eq, yu_big
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccYuSupp
namespace LibAccYuBig
set_option autoImplicit false
open LibMod (ZN znR)
open LibAccEch2 (Indep)
open LibAccMS (MS)
open LibAccTower (fld3)
open LibAccFacetCount (cntS)
open LibAccDelta3 (T3)
open LibAccSubXor (ev cntB)
open LibAccSubXorTop (xsF b2f)
open LibAccDep2Sep (gsum)
open LibAccHashCnt (ind)
open LibAccMod3Gates (sz)
open LibAccLiveSum (kil)
open LibAccOneBig (ind_split)
open LibAccGatesOff (formsL)
open LibAccRm (cntT)
open LibAccYuSupp (gates_off_small)

theorem gsum_cnt (x : Nat → Bool) : ∀ n, gsum (fun b => ind (x b)) n = cntT x n
  | 0 => rfl
  | n + 1 => by
    show gsum (fun b => ind (x b)) n + ind (x n) = cntT x n + cond (x n) 1 0
    rw [gsum_cnt x n]; rfl

theorem kil_eq (t : T3) (c : Nat) (h : kil t c = false) : ev t c = ev t (c + 2) := by
  have h' : xor (ev t c) (ev t (c + 2)) = false := h
  revert h'
  cases ev t c <;> cases ev t (c + 2) <;> intro q <;> first | rfl | exact Bool.noConfusion q

/-- **Large gates under Yu's condition.** -/
theorem yu_big (n r s m : Nat) (S : Nat → Nat → Bool) (t : Nat → T3)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => ev (t g) (cntS (S g) y n)) r y = b2f (cntB y n))
    (hsm : ∀ g, m + 1 ≤ g → g < r → Nat.ble (s + 1) (sz (S g) n) = false)
    (hi : Indep (znR 2) n (formsL S 0 (m + 1))) (hm : MS fld3 n (fun i => 4 * i - 2) (formsL S 0 (m + 1))) :
    ∃ M, n ≤ M + 2 * (m + 1) ∧ M * M ≤ M + r * (s * s) := by
  obtain ⟨x, hc, hx⟩ := gates_off_small n m S t hi hm
  have hK : ∀ g, g < r → Nat.ble (s + 1) (sz (S g) n) = true → ev (t g) (cntS (S g) x n) = ev (t g) (cntS (S g) x n + 2) := by
    intro g hg hL
    cases Nat.lt_or_ge g (m + 1) with
    | inl h => exact kil_eq (t g) _ (hx g h)
    | inr h => rw [hsm g h hg] at hL; exact Bool.noConfusion hL
  refine ⟨gsum (fun b => ind (!x b)) n, ?_, LibAccPairFree.free_small n r s S t x hC hK⟩
  have sp := ind_split x n
  rw [gsum_cnt x n] at sp
  exact Nat.le_trans (Nat.le_of_eq sp.symm) (Nat.add_le_add_left hc _)

end LibAccYuBig

#print axioms LibAccYuBig.gsum_cnt
#print axioms LibAccYuBig.kil_eq
#print axioms LibAccYuBig.yu_big

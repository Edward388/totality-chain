/-
  lib/acc/AccSig3Gates.lean — T46 shared library, P vs NP cell 5' (round 1155). **Gate count of XOR-of-MOD_3 circuits
  deciding Sigma_3-SAT, with no fan-in condition.** An XOR of R + 1 MOD_3 gates (0/1 weights, any period-3 gate
  function) on words of length N = |tB W (m + 1)| that decides Sig3Lang there has m + 1 <= 8*(R + 1) + 3 (sig3_gates),
  hence N <= (8*(R + 1) + 3)*(137 W + 178) (sig3_gatesN). Proof: project by the b2 template as in
  LibAccSig3Xor.sig3_xor; the template constants move into the gate table (shT, ev_shT), and the projected circuit
  computes the second count bit, so LibAccGatesLinAny.gates_linear_any applies. Round 704 (sig3_mod3) needed a fan-in
  bound for the same class.
    shT, ev_shT, sig3_gates, sig3_gatesN
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSig3Xor
import lib.acc.AccGatesLinAny
import lib.acc.AccSig3NForm
namespace LibAccSig3Gates
set_option autoImplicit false
open LibMod (md)
open LibAccDelta3 (T3)
open LibAccSubXor (ev rot cntB)
open LibAccSubXorTop (xsF b2f)
open LibAccFacetCount (cntS)
open LibAccMod2Affine (sw sw_congr)
open LibAccSig3Bin (Sig3Lang encSig3)
open LibAccTop6G (getB)
open LibAccProjG3 (getT getB_fill)
open LibAccB2Proj (encB_fill wfB lang_iff)
open LibAccSig3Mod3 (tB len_fill)
open LibAccBinCnf (fill fillB)
open LibAccSig3NLogN (cb aP sw_proj)
open LibAccSig3Xor (sw01 cntB_cX xsF_comp bool_of_iff)
open LibAccGateMerge (xsF_congr)

/-- The table t shifted by c: value at v is the value of t at v + c. -/
def shT (t : T3) : Nat → T3
  | 0 => t
  | c + 1 => rot (shT t c)

theorem ev_shT (t : T3) : ∀ c v, ev (shT t c) v = ev t (v + c)
  | 0, _ => rfl
  | c + 1, v => by
    show ev (shT t c) (v + 1) = ev t (v + (c + 1))
    rw [ev_shT t c (v + 1), Nat.add_assoc, Nat.add_comm 1 c]

/-- **Linear gate lower bound for XOR-of-MOD_3 circuits deciding Sigma_3-SAT.** An XOR of R + 1 MOD_3 gates with 0/1
  weights on words of length N = |tB W (m + 1)| that decides Sig3Lang there has m + 1 <= 8*(R + 1) + 3 (no fan-in or
  support condition). -/
theorem sig3_gates (m W : Nat) (hW : m + 1 + 4 ≤ 2 ^ W) (a : Nat → Nat → Nat) (ha : ∀ i j, a i j ≤ 1)
    (t : Nat → T3) (R : Nat)
    (hD : ∀ y : List Bool, y.length = (tB W (m + 1)).length →
      (xsF (fun i y => ev (t i) (sw (a i) y (tB W (m + 1)).length)) (R + 1) (getB y) = true ↔ Sig3Lang y)) :
    m + 1 ≤ 8 * (R + 1) + 3 := by
  let c : Nat → Nat := fun i => sw (a i) (fun j => cb (getT (tB W (m + 1)) j)) (tB W (m + 1)).length
  let S' : Nat → Nat → Bool := fun i p => Nat.beq (aP W (m + 1) (a i) p) 1
  let t' : Nat → T3 := fun i => shT (t i) (c i)
  have gate : ∀ x : Nat → Bool, ∀ i, ev (t' i) (cntS (S' i) x (m + 1))
      = ev (t i) (sw (a i) (getB (fill x (tB W (m + 1)))) (tB W (m + 1)).length) := by
    intro x i
    show ev (shT (t i) (c i)) (cntS (S' i) x (m + 1)) = _
    rw [ev_shT, ← sw01 (aP W (m + 1) (a i)) (fun p => ha i _) x (m + 1), Nat.add_comm, ← sw_proj,
      sw_congr (a i) _ (fun j => fillB x (getT (tB W (m + 1)) j)) _ (fun j _ => getB_fill x (tB W (m + 1)) j)]
  have hC : ∀ x : Nat → Bool, xsF (fun g y => ev (t' g) (cntS (S' g) y (m + 1))) (R + 1) x
      = xor false (b2f (cntB x (m + 1))) := by
    intro x
    rw [xsF_congr _ (fun i y => (fun i y => ev (t i) (sw (a i) y (tB W (m + 1)).length)) i
        (getB (fill y (tB W (m + 1))))) x (R + 1) (fun i _ => gate x i),
      xsF_comp (fun i y => ev (t i) (sw (a i) y (tB W (m + 1)).length)) (fun y => getB (fill y (tB W (m + 1)))) x (R + 1),
      LibAccB2Circ.b2f_bit, cntB_cX]
    have hy := hD (fill x (tB W (m + 1))) (len_fill _ _)
    have he : fill x (tB W (m + 1)) = encSig3 W (LibAccCoEdCnf.unitX x (m + 1) ++ LibAccB2Cnf.ctr (m + 1)) :=
      (encB_fill x (m + 1) W).symm
    rw [he] at hy ⊢
    have hi := lang_iff W _ (wfB x (m + 1) W hW)
    have hs := LibAccB2Sig3.sig3_b2 x (m + 1)
    have hb := bool_of_iff _ _ (Iff.trans hy (Iff.trans hi hs))
    rw [hb]
    cases LibAccB2Forms.bit1 (LibAccB2Cnf.cX x (m + 1)) <;> rfl
  exact LibAccGatesLinAny.gates_linear_any (m + 1) false R S' t' hC

/-- **The same bound in the input length:** N = |tB W (m + 1)| <= (8*(R + 1) + 3)*(137 W + 178), so the number of
  gates is at least of order N / W, with W about log2 of the instance size. -/
theorem sig3_gatesN (m W : Nat) (hW : m + 1 + 4 ≤ 2 ^ W) (a : Nat → Nat → Nat) (ha : ∀ i j, a i j ≤ 1)
    (t : Nat → T3) (R : Nat)
    (hD : ∀ y : List Bool, y.length = (tB W (m + 1)).length →
      (xsF (fun i y => ev (t i) (sw (a i) y (tB W (m + 1)).length)) (R + 1) (getB y) = true ↔ Sig3Lang y)) :
    (tB W (m + 1)).length ≤ (8 * (R + 1) + 3) * (137 * W + 178) :=
  Nat.le_trans (LibAccSig3NForm.len_le W m) (Nat.mul_le_mul_right _ (sig3_gates m W hW a ha t R hD))

end LibAccSig3Gates

#print axioms LibAccSig3Gates.shT
#print axioms LibAccSig3Gates.ev_shT
#print axioms LibAccSig3Gates.sig3_gates
#print axioms LibAccSig3Gates.sig3_gatesN

/-
  hodge/FamInst15.lean — T41 (goal G865e): F′_15 is indecomposable. The data of the rank certificate
  hodge/FamCert15 (columns C = 13 units mod 210, the first 13 elements xs of F′_15 and the last ℓ = 197) and
  the finite checks of hodge/FamBridge.fam_counts, by rfl (tools/g865_inst.py):
    indec15   a list S over F′_15 balanced at every t ∈ C contains every element of xs exactly as often as ℓ,
  so a balanced subset of F′_15 is ∅ or F′_15. Lean 4 core.
-/
import hodge.FamCert15
import hodge.FamBridge

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace FamInst15
open MailletLin MailletBridge FamBridge

def xs : List Nat := [1, 29, 43, 57, 71, 85, 99, 113, 127, 141, 155, 169, 183]
def C : List Nat := [1, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 59, 61]

theorem hA_def : FamCert15.A = C.map (fun t => rowA 210 t xs) := rfl
theorem hcl_def : FamCert15.cl = C.map (fun t => 2 * (((t * 197) % 210 : Nat) : Int) - ((210 : Nat) : Int)) := rfl
theorem hW_def : FamCert15.W = smul (-420) (ones 13) := rfl
theorem len_xs : xs.length = 13 := rfl

def rowChk : Bool := C.all (fun t => xs.all (fun y =>
  decide (dot (rowA 210 t xs) (ev xs y) = 2 * (((t * y) % 210 : Nat) : Int) - ((210 : Nat) : Int))))
def lastChk : Bool := C.all (fun t => decide (dot (rowA 210 t xs) (ev xs 197) = 0))
def neChk : Bool := xs.all (fun y => !(Nat.beq 197 y))

theorem rowChk_ok : rowChk = true := rfl
theorem lastChk_ok : lastChk = true := rfl
theorem neChk_ok : neChk = true := rfl

theorem all_mem {α : Type} (P : α → Bool) : ∀ (l : List α) (x : α), l.all P = true → x ∈ l → P x = true
  | [], _, _, h => nomatch h
  | y :: l, x, h, hx => by
    have h1 : P y = true := MailletBridge.and_true_left h
    have h2 : l.all P = true := MailletBridge.and_true_right h
    cases hx with
    | head => exact h1
    | tail _ hx' => exact all_mem P l x h2 hx'

theorem ne_of_beq_false {a b : Nat} (h : (!(Nat.beq a b)) = true) : a ≠ b := by
  intro e
  rw [e, beq_refl] at h
  exact nomatch h

/-- **F′_15 is indecomposable**: a list over F′_15 balanced at every t ∈ C has equal counts. -/
theorem indec15 (S : List Nat) (hS : ∀ y, y ∈ S → y ∈ xs ∨ y = 197)
    (hbal : ∀ t, t ∈ C → tsum 210 t S + tsum 210 t S = S.length * 210) :
    gv xs S = smul (cnt 197 S : Int) (ones 13) := by
  have hA : allLen xs.length (C.map (fun t => rowA 210 t xs)) = true := by
    rw [len_xs, ← hA_def]; exact FamCert15.allLen_A
  have hc : lcs xs.length FamCert15.B (C.map (fun t => rowA 210 t xs)) = sid 420 xs.length := by
    rw [len_xs, ← hA_def]; exact FamCert15.cert
  have hW : mv FamCert15.B (C.map (fun t => 2 * (((t * 197) % 210 : Nat) : Int) - ((210 : Nat) : Int)))
      = smul (-420) (ones xs.length) := by
    rw [len_xs, ← hcl_def, FamCert15.w_eq, hW_def]
  have hrow : ∀ t, t ∈ C → ∀ y, y ∈ xs →
      dot (rowA 210 t xs) (ev xs y) = 2 * (((t * y) % 210 : Nat) : Int) - ((210 : Nat) : Int) := fun t ht y hy =>
    decide_eq (all_mem _ xs y (all_mem _ C t rowChk_ok ht) hy)
  have hl : ∀ t, t ∈ C → dot (rowA 210 t xs) (ev xs 197) = 0 := fun t ht =>
    decide_eq (all_mem _ C t lastChk_ok ht)
  have hne : ∀ y, y ∈ xs → 197 ≠ y := fun y hy => ne_of_beq_false (all_mem _ xs y neChk_ok hy)
  have r := fam_counts 210 197 xs C 420 (fun h => nomatch h) FamCert15.B hA hc hW hrow hl hne S hS hbal
  rw [len_xs] at r
  exact r

end FamInst15

#print axioms FamInst15.hA_def
#print axioms FamInst15.hcl_def
#print axioms FamInst15.hW_def
#print axioms FamInst15.len_xs
#print axioms FamInst15.rowChk_ok
#print axioms FamInst15.lastChk_ok
#print axioms FamInst15.neChk_ok
#print axioms FamInst15.all_mem
#print axioms FamInst15.ne_of_beq_false
#print axioms FamInst15.indec15

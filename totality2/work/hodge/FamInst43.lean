/-
  hodge/FamInst43.lean — T41 (goal G865e): F′_43 is indecomposable. The data of the rank certificate
  hodge/FamCert43 (columns C = 41 units mod 602, the first 41 elements xs of F′_43 and the last ℓ = 589) and
  the finite checks of hodge/FamBridge.fam_counts, by rfl (tools/g865_inst.py):
    indec43   a list S over F′_43 balanced at every t ∈ C contains every element of xs exactly as often as ℓ,
  so a balanced subset of F′_43 is ∅ or F′_43. Lean 4 core.
-/
import hodge.FamCert43
import hodge.FamBridge

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace FamInst43
open MailletLin MailletBridge FamBridge

def xs : List Nat := [1, 15, 29, 57, 71, 85, 99, 113, 127, 141, 155, 169, 183, 197, 211, 225, 239, 253, 267, 281, 295, 309, 323, 337, 351, 365, 379, 393, 407, 421, 435, 449, 463, 477, 491, 505, 519, 533, 547, 561, 575]
def C : List Nat := [1, 3, 5, 9, 11, 13, 15, 17, 19, 23, 25, 27, 29, 31, 33, 37, 39, 41, 45, 47, 51, 53, 55, 57, 59, 61, 65, 67, 69, 71, 73, 75, 79, 81, 83, 85, 87, 89, 93, 95, 97]

theorem hA_def : FamCert43.A = C.map (fun t => rowA 602 t xs) := rfl
theorem hcl_def : FamCert43.cl = C.map (fun t => 2 * (((t * 589) % 602 : Nat) : Int) - ((602 : Nat) : Int)) := rfl
theorem hW_def : FamCert43.W = smul (-100051196) (ones 41) := rfl
theorem len_xs : xs.length = 41 := rfl

def rowChk : Bool := C.all (fun t => xs.all (fun y =>
  decide (dot (rowA 602 t xs) (ev xs y) = 2 * (((t * y) % 602 : Nat) : Int) - ((602 : Nat) : Int))))
def lastChk : Bool := C.all (fun t => decide (dot (rowA 602 t xs) (ev xs 589) = 0))
def neChk : Bool := xs.all (fun y => !(Nat.beq 589 y))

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

/-- **F′_43 is indecomposable**: a list over F′_43 balanced at every t ∈ C has equal counts. -/
theorem indec43 (S : List Nat) (hS : ∀ y, y ∈ S → y ∈ xs ∨ y = 589)
    (hbal : ∀ t, t ∈ C → tsum 602 t S + tsum 602 t S = S.length * 602) :
    gv xs S = smul (cnt 589 S : Int) (ones 41) := by
  have hA : allLen xs.length (C.map (fun t => rowA 602 t xs)) = true := by
    rw [len_xs, ← hA_def]; exact FamCert43.allLen_A
  have hc : lcs xs.length FamCert43.B (C.map (fun t => rowA 602 t xs)) = sid 100051196 xs.length := by
    rw [len_xs, ← hA_def]; exact FamCert43.cert
  have hW : mv FamCert43.B (C.map (fun t => 2 * (((t * 589) % 602 : Nat) : Int) - ((602 : Nat) : Int)))
      = smul (-100051196) (ones xs.length) := by
    rw [len_xs, ← hcl_def, FamCert43.w_eq, hW_def]
  have hrow : ∀ t, t ∈ C → ∀ y, y ∈ xs →
      dot (rowA 602 t xs) (ev xs y) = 2 * (((t * y) % 602 : Nat) : Int) - ((602 : Nat) : Int) := fun t ht y hy =>
    decide_eq (all_mem _ xs y (all_mem _ C t rowChk_ok ht) hy)
  have hl : ∀ t, t ∈ C → dot (rowA 602 t xs) (ev xs 589) = 0 := fun t ht =>
    decide_eq (all_mem _ C t lastChk_ok ht)
  have hne : ∀ y, y ∈ xs → 589 ≠ y := fun y hy => ne_of_beq_false (all_mem _ xs y neChk_ok hy)
  have r := fam_counts 602 589 xs C 100051196 (fun h => nomatch h) FamCert43.B hA hc hW hrow hl hne S hS hbal
  rw [len_xs] at r
  exact r

end FamInst43

#print axioms FamInst43.hA_def
#print axioms FamInst43.hcl_def
#print axioms FamInst43.hW_def
#print axioms FamInst43.len_xs
#print axioms FamInst43.rowChk_ok
#print axioms FamInst43.lastChk_ok
#print axioms FamInst43.neChk_ok
#print axioms FamInst43.all_mem
#print axioms FamInst43.ne_of_beq_false
#print axioms FamInst43.indec43

/-
  T330 piece 3441. found/Pnp3441 -- chain 3, step 18t-11h-20x(c5c-2): the code length of the tokens.
  Every token of a formula has a tag at most 6 (tag_ok). A token (a, b) codes in (6a + 2) + (6a + 2) + 2 + (6b + 2)
  bits (tok_len). So when the moduli of f are at most B and its variables are below n <= B + 1, every token of f codes
  in at most 6B + 80 bits (tok_code: the hypothesis htk of cr_run, Pnp3434).
    * consQ, tag_ok, tag_okL, tok_len, ar_tok, tok_code.
  CIC dependence: none.
-/
import found.Pnp3435
import lib.Semi
namespace Found.Pnp3441
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp815 (AF AFL)
open Found.Pnp3023 (tkA tkAL)
open Found.Pnp3025 (TokT)
open Found.Owf140 (enc_len)
open Found.Pnp2999 (cvN_len)
open LibAccToLC (VarsOK VarsOKL)
open LibAccPrimeList (ModsOK ModsOKL)

theorem consQ (Q : Nat × Nat -> Prop) (t0 : Nat × Nat) (r : List (Nat × Nat)) (h0 : Q t0)
    (hr : forall t, List.Mem t r -> Q t) : forall t, List.Mem t (t0 :: r) -> Q t := fun t ht => by
  cases ht with
  | head => exact h0
  | tail _ h' => exact hr t h'

mutual
/-- **every token has a tag at most 6.** -/
theorem tag_ok : forall (f : AF) (r : List (Nat × Nat)), (forall t, List.Mem t r -> t.1 <= 6) ->
    forall t, List.Mem t (tkA f r) -> t.1 <= 6
  | .var i, r, hr => consQ (fun t => t.1 <= 6) (0, i) r (Nat.zero_le 6) hr
  | .neg f, r, hr => tag_ok f ((1, 0) :: r) (consQ (fun t => t.1 <= 6) (1, 0) r (Nat.le_add_left 1 5) hr)
  | .andG l, r, hr => tag_okL l ((2, 0) :: r) (consQ (fun t => t.1 <= 6) (2, 0) r (Nat.le_add_left 2 4) hr)
  | .orG l, r, hr => tag_okL l ((3, 0) :: r) (consQ (fun t => t.1 <= 6) (3, 0) r (Nat.le_add_left 3 3) hr)
  | .modG m l, r, hr => tag_okL l ((4, m) :: r) (consQ (fun t => t.1 <= 6) (4, m) r (Nat.le_add_left 4 2) hr)
theorem tag_okL : forall (l : AFL) (r : List (Nat × Nat)), (forall t, List.Mem t r -> t.1 <= 6) ->
    forall t, List.Mem t (tkAL l r) -> t.1 <= 6
  | .nil, r, hr => consQ (fun t => t.1 <= 6) (5, 0) r (Nat.le_add_left 5 1) hr
  | .cons f l, r, hr => tag_okL l (tkA f ((6, 0) :: r))
      (tag_ok f ((6, 0) :: r) (consQ (fun t => t.1 <= 6) (6, 0) r (Nat.le_refl 6) hr))
end

/-- **the code length of a token.** -/
theorem tok_len (t : Nat × Nat) :
    (cV (vc TokT t)).length = (6 * t.1 + 2) + (6 * t.1 + 2) + 2 + (6 * t.2 + 2) := by
  show (Found.Pnp4.enc (cV (vcN t.1)) (cV (vcN t.2))).length = _
  rw [enc_len, cvN_len, cvN_len]

theorem ar_tok (B : Nat) : (6 * 6 + 2) + (6 * 6 + 2) + 2 + (6 * B + 2) = 6 * B + 80 := by lib_nat

/-- **every token of f codes in at most 6B + 80 bits.** -/
theorem tok_code (f : AF) (n B W : Nat) (hn : n <= B + 1) (hv : VarsOK n f) (hm : ModsOK (fun m => m <= B) f)
    (hW : 6 * B + 80 <= W) : forall t : Nat × Nat, List.Mem t (tkA f []) -> (cV (vc TokT t)).length <= W := by
  intro t ht
  have h1 := Found.Pnp3433.tok_ok B n (fun _ => True) hn True.intro f [] hv
    (LibAccCertPos.mods_mono _ _ (fun m h => ⟨h, True.intro⟩) f hm) (fun _ h => nomatch h) t ht
  have h2 := tag_ok f [] (fun _ h => nomatch h) t ht
  have ha : 6 * t.1 + 2 <= 6 * 6 + 2 := Nat.add_le_add_right (Nat.mul_le_mul_left 6 h2) 2
  have hb : 6 * t.2 + 2 <= 6 * B + 2 := Nat.add_le_add_right (Nat.mul_le_mul_left 6 h1.1) 2
  rw [tok_len]
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add ha ha) 2) hb)
    (Nat.le_trans (Nat.le_of_eq (ar_tok B)) hW)

end Found.Pnp3441

#print axioms Found.Pnp3441.consQ
#print axioms Found.Pnp3441.tag_ok
#print axioms Found.Pnp3441.tag_okL
#print axioms Found.Pnp3441.tok_len
#print axioms Found.Pnp3441.ar_tok
#print axioms Found.Pnp3441.tok_code

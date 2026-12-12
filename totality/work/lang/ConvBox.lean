/-
  lang/ConvBox — T51 / G4 (b1) at all n, (sw1b′) step 2: **the convolution R * C as a sum over the one box of n**:
  for n ≥ 1 with 11 ∤ n,
    term      [d e = n] R(d) C(e) = Σ_{z ∈ box11 n} [d e = n] [N z = d, z primary] C(e)   (lang/RgBox.rg_big)
    conv_box  (R * C)(n) = Σ_{z ∈ box11 n} Σ_{(d, e) ∈ dp n} [d e = n] [N z = d, z primary] C(e)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.RgBox
import lang.SigRC

namespace ConvBox

open FTAChain DetChain YMChain FiniteRecChain HeckeMult11 ZMod

local notation "Z" => LibInt.intR

theorem sum_zero {A : Type} : ∀ l : List A, sumK Z (fun _ => (Z).zero) l = (Z).zero
  | [] => rfl
  | _ :: l => by
    show (Z).add (Z).zero (sumK Z (fun _ => (Z).zero) l) = (Z).zero
    rw [sum_zero l]
    exact (Z).zero_add (Z).zero

theorem term (n : Nat) (hn : 1 ≤ n) (h11 : ¬ md 10 n = 0) (x : Nat × Nat) :
    (Z).mul (delta Z (x.1 * x.2) n) ((Z).mul (RMult11.Rg x.1) (SigRC.Cn x.2))
      = sumK Z (fun z => (Z).mul (delta Z (x.1 * x.2) n) ((Z).mul (RgBox.ind11 x.1 z) (SigRC.Cn x.2))) (box11 n) := by
  obtain ⟨a, b⟩ := x
  show (Z).mul (delta Z (a * b) n) ((Z).mul (RMult11.Rg a) (SigRC.Cn b))
      = sumK Z (fun z => (Z).mul (delta Z (a * b) n) ((Z).mul (RgBox.ind11 a z) (SigRC.Cn b))) (box11 n)
  by_cases hx : a * b = n
  · cases b with
    | zero =>
      rw [← hx] at hn
      exact absurd hn (Nat.not_succ_le_zero 0)
    | succ b =>
      have ha : a ≤ n := by
        rw [← hx]
        exact Nat.le_add_left a (a * b)
      have h11a : ¬ md 10 a = 0 := fun e =>
        h11 (dv_md_zero 10 n (dv_trans 11 a n (md_zero_dv 10 a e) ⟨b + 1, hx.symm.trans (nmul_comm a (b + 1))⟩))
      rw [RgBox.rg_big a n ha h11a, sumK_mul, mul_sumK]
  · have hd : delta Z (a * b) n = (Z).zero := ite_neg' _ _ hx
    rw [hd, DetChain.zero_mul' Z]
    exact (sum_zero _).symm.trans (sumK_ext Z _ _ (fun z => (DetChain.zero_mul' Z _).symm) _)

theorem conv_box (n : Nat) (hn : 1 ≤ n) (h11 : ¬ md 10 n = 0) :
    ConvMult.cv RMult11.Rg SigRC.Cn n
      = sumK Z (fun z => sumK Z (fun x => (Z).mul (delta Z (x.1 * x.2) n) ((Z).mul (RgBox.ind11 x.1 z) (SigRC.Cn x.2)))
          (ConvMult.dp n)) (box11 n) := by
  unfold ConvMult.cv
  exact (sumK_ext Z _ _ (term n hn h11) _).trans
    (sumK_swap Z (fun x z => (Z).mul (delta Z (x.1 * x.2) n) ((Z).mul (RgBox.ind11 x.1 z) (SigRC.Cn x.2)))
      (box11 n) (ConvMult.dp n))

end ConvBox

#print axioms ConvBox.sum_zero
#print axioms ConvBox.term
#print axioms ConvBox.conv_box

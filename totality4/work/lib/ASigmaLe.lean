/-
  lib/ASigmaLe.lean — T46 shared library (for agent1/agent2 (Eisenstein coefficients: upper bounds)):
    sum_le_const   every term ≤ B (as f x + R = B, R ≥ 0)  ⇒  Σ_l f + R' = B · |l| with R' ≥ 0
    sigk_le        every n:  σ_k(n) + R = n^k · τ(n) with R ≥ 0          (σ_k(n) ≤ τ(n) n^k)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASigmaGe
import lib.AConvRam

namespace LibASigmaLe
open DetChain LibInt LibSum LibARSPos LibADconvGe

theorem sum_le_const (f : Nat → Int) (B : Int) :
    ∀ l : List Nat, (∀ x, x ∈ l → ∃ R, NN R ∧ f x + R = B) →
      ∃ R, NN R ∧ sum (toSemi intR) f l + R = B * sum (toSemi intR) (fun _ => (1 : Int)) l
  | [], _ => ⟨0, ⟨0, rfl⟩, by show (0 : Int) + 0 = B * 0; generalize B = X; lib_int⟩
  | a :: l, h => by
    obtain ⟨Ra, hRa, ea⟩ := h a (List.Mem.head _)
    obtain ⟨R, hR, e⟩ := sum_le_const f B l (fun x hx => h x (List.Mem.tail _ hx))
    refine ⟨Ra + R, nn_add hRa hR, ?_⟩
    show f a + sum (toSemi intR) f l + (Ra + R) = B * (1 + sum (toSemi intR) (fun _ => (1 : Int)) l)
    have e2 : f a + sum (toSemi intR) f l + (Ra + R) = (f a + Ra) + (sum (toSemi intR) f l + R) := by
      generalize f a = A; generalize sum (toSemi intR) f l = S; generalize Ra = X; generalize R = Y; lib_int
    rw [e2, ea, e]
    generalize sum (toSemi intR) (fun _ => (1 : Int)) l = T; generalize B = X; lib_int

/-- **σ_k(n) ≤ τ(n) · n^k.** -/
theorem sigk_le (k n : Nat) :
    ∃ R, NN R ∧ LibDivFun.sig intR k n + R = ((n ^ k : Nat) : Int) * LibARamGlobal.tau n := by
  have hterm : ∀ d, d ∈ LibDivs.divs n →
      ∃ R, NN R ∧ (fun d => intR.mul (LibDivFun.idk intR k d) (LibDivFun.one1 intR (LibDivSum.cof n d))) d + R =
        ((n ^ k : Nat) : Int) := fun d hd => by
    obtain ⟨_, hdn, _⟩ := LibDivs.mem_divsUpTo hd
    obtain ⟨D, hD⟩ := Nat.le.dest (LibAConvRam.pow_le_pow_l hdn k)
    refine ⟨(D : Int), ⟨D, rfl⟩, ?_⟩
    show LibRing.pw intR (LibRing.castN intR d) k * 1 + (D : Int) = _
    rw [LibCyclicFF.castN_int, LibDegBound.pw_intR, ← hD]
    show Int.ofNat (d ^ k) * 1 + Int.ofNat D = Int.ofNat (d ^ k) + Int.ofNat D
    generalize Int.ofNat (d ^ k) = X; generalize Int.ofNat D = Y; lib_int
  obtain ⟨R, hR, e⟩ := sum_le_const _ _ (LibDivs.divs n) hterm
  refine ⟨R, hR, ?_⟩
  show LibDirConv.dconv intR (LibDivFun.idk intR k) (LibDivFun.one1 intR) n + R = _
  unfold LibDirConv.dconv
  rw [e]
  show ((n ^ k : Nat) : Int) * sum (toSemi intR) (fun _ => (1 : Int)) (LibDivs.divs n) =
    ((n ^ k : Nat) : Int) * sum (toSemi intR) (fun d => intR.mul (LibARamGlobal.one1 d) (LibARamGlobal.one1 (LibDivSum.cof n d))) (LibDivs.divs n)
  rfl

end LibASigmaLe

#print axioms LibASigmaLe.sum_le_const
#print axioms LibASigmaLe.sigk_le

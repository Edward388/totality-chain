/-
  ym/SwapVal — T45C-g7d step 2a: the values of a list of link exchanges.  swapL ps F is the renaming F[v ↦ swV ps v];
  a variable of a block that no pair touches is fixed.
    subst_V        (mpV v)[s] ≡ s v
    swapL_val      swapL ps F ≡ F[v ↦ swV ps v]
    sw_out         v outside the blocks a, b ⇒ sw a b v = v
    sw_inA         v in block a ⇒ sw a b v = v − a·B + b·B
    swV_out        no pair touches the block of v ⇒ swV ps v = v
  Lean 4 core only, no axioms.
-/
import ym.ThetaVal
import ym.SwapTheta

namespace SwapVal

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP RevBlock StarB0 SwapBlk SwapTheta
  ThetaVal

theorem subst_V (s : Nat → MP) (v : Nat) : PEq (subst s (mpV v)) (s v) := fun ρ => by
  rw [evP_subst, evP_V]

/-- the composed renaming of a list of exchanges -/
def swV (B : Nat) : List (Nat × Nat) → Nat → Nat
  | [], v => v
  | p :: ps, v => sw B p.1 p.2 (swV B ps v)

theorem peq_trans {F G H : MP} (a : PEq F G) (b : PEq G H) : PEq F H := fun ρ => (a ρ).trans (b ρ)

/-- **a list of exchanges is a renaming** -/
theorem swapL_val (B : Nat) : ∀ (ps : List (Nat × Nat)) (F : MP), PEq (swapL B ps F) (subst (fun v => mpV (swV B ps v)) F)
  | [], F => fun ρ => by
    show evP ρ F = evP ρ (subst (fun v => mpV v) F)
    rw [evP_subst]
    exact evP_congr _ _ (fun v => (evP_V ρ v).symm) F
  | p :: ps, F => by
    show PEq (swapP B p.1 p.2 (swapL B ps F)) _
    refine peq_trans (swap_val B p.1 p.2 _) ?_
    refine peq_trans (subst_peq _ _ _ (swapL_val B ps F)) ?_
    refine peq_trans (subst_comp _ _ F) ?_
    exact fun ρ => by
      rw [evP_subst, evP_subst]
      exact evP_congr _ _ (fun v => subst_V _ _ ρ) F

theorem sw_out (B a b v : Nat) (ha : inB B a v = false) (hb : inB B b v = false) : sw B a b v = v := by
  unfold sw; rw [ha, hb]; rfl

theorem sw_inA (B a b v : Nat) (ha : inB B a v = true) : sw B a b v = v - a * B + b * B := by
  unfold sw; rw [ha]; rfl

theorem sw_inB (B a b v : Nat) (ha : inB B a v = false) (hb : inB B b v = true) : sw B a b v = v - b * B + a * B := by
  unfold sw; rw [ha, hb]; rfl

/-- **no pair touches the block c of v ⇒ v is fixed** -/
theorem swV_out (B c v : Nat) (hv : inB B c v = true) (hdist : ∀ c', inB B c' v = true → c' = c) :
    ∀ ps : List (Nat × Nat), (∀ p, p ∈ ps → p.1 ≠ c ∧ p.2 ≠ c) → swV B ps v = v
  | [], _ => rfl
  | p :: ps, h => by
    show sw B p.1 p.2 (swV B ps v) = v
    rw [swV_out B c v hv hdist ps (fun q hq => h q (List.Mem.tail _ hq))]
    have hp := h p (List.Mem.head _)
    have f1 : inB B p.1 v = false := by
      cases e : inB B p.1 v with
      | false => rfl
      | true => exact absurd (hdist p.1 e) hp.1
    have f2 : inB B p.2 v = false := by
      cases e : inB B p.2 v with
      | false => rfl
      | true => exact absurd (hdist p.2 e) hp.2
    exact sw_out B p.1 p.2 v f1 f2

end SwapVal

#print axioms SwapVal.subst_V
#print axioms SwapVal.peq_trans
#print axioms SwapVal.swapL_val
#print axioms SwapVal.sw_out
#print axioms SwapVal.sw_inA
#print axioms SwapVal.sw_inB
#print axioms SwapVal.swV_out

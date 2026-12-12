/-
  ym/IdealMap — T45C-g7a step 5: ideal membership along substitutions, and the product Haar integral kills the ideal of
  the group equations of any link of the box.
    InId_map     φ acting on values as a change of point (evP ρ (φ F) = evP (κ ρ) F) carries InId gens to InId gens′
                 as soon as it carries every generator
    InId_kill    for equations of G in the first matrix (OnlyX), integN n J = 0 for every J ∈ InId (G.at (b·2N²)), b < n
  Lean 4 core only, no axioms.
-/
import ym.VarDec
import ym.HaarGenE

namespace IdealMap

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.IdAlg HaarGenP HaarGenI HaarGenJ HaarGenS

/-- **ideal membership along a change of point** -/
theorem InId_map (gens gens' : List MP) (φ : MP → MP) (κ : (Nat → Q) → (Nat → Q))
    (hφ : ∀ ρ F, evP ρ (φ F) = evP (κ ρ) F) (hg : ∀ g, g ∈ gens → InId gens' (φ g)) :
    ∀ J, InId gens J → InId gens' (φ J) := by
  intro J hJ
  induction hJ with
  | zero =>
    exact InId.congr [] _ (fun ρ => (hφ ρ []).symm) InId.zero
  | gen g q hgm =>
    refine InId.congr (mpMul (φ q) (φ g)) _ (fun ρ => ?_) (InId_mul gens' (φ q) (φ g) (hg g hgm))
    rw [hφ, evP_mul, evP_mul, hφ, hφ]
  | add p q _ _ ih1 ih2 =>
    refine InId.congr (mpAdd (φ p) (φ q)) _ (fun ρ => ?_) (InId.add _ _ ih1 ih2)
    rw [hφ, evP_add, evP_add, hφ, hφ]
  | congr p q he _ ih =>
    exact InId.congr _ _ (fun ρ => by rw [hφ, hφ]; exact he (κ ρ)) ih

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **the product integral kills the ideal of the equations at a link of the box** -/
theorem InId_kill (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (n b : Nat) (hb : b < n) :
    ∀ J, InId (G.at (b * (2 * G.N * G.N))) J → integN G h n J = zeroQ := by
  intro J hJ
  induction hJ with
  | zero => rfl
  | gen g q hgm =>
    obtain ⟨f, hf, e⟩ := SMatLook.mem_mp_inv (atM G.N (cmVar G.N (b * (2 * G.N * G.N)))) G.all hgm
    rw [e]
    refine integN_ideal G h hh n _ ⟨[(b, f, q)], fun g' hg' => ?_, fun c => ?_⟩
    · cases hg' with
      | head => exact ⟨hb, hf, hOX f hf⟩
      | tail _ h' => exact nomatch h'
    · show evP _ (mpMul q (atM G.N (cmVar G.N (b * (2 * G.N * G.N))) f)) =
        evP _ (mpAdd (mpMul (shiftUp (b * (2 * G.N * G.N)) f) q) [])
      rw [evP_add, evP_mul, evP_mul, VarDec.ev_atVar G.N _ _ f (hOX f hf), evP_up]
      have hy : evP (fun v => valOf (2 * G.N * G.N) c (b * (2 * G.N * G.N) + v)) f =
          evP (fun v => valOf (2 * G.N * G.N) c (v + b * (2 * G.N * G.N))) f :=
        evP_ext (fun v => by rw [Nat.add_comm]) f
      rw [hy]
      generalize evP (valOf (2 * G.N * G.N) c) q = x
      generalize evP (fun v => valOf (2 * G.N * G.N) c (v + b * (2 * G.N * G.N))) f = y
      show ratR.mul x y = ratR.add (ratR.mul y x) ratR.zero
      lib_ring
  | add p q _ _ ih1 ih2 =>
    show integN G h n (mpAdd p q) = zeroQ
    rw [integN_app G h n p q, ih1, ih2]
    show ratR.add ratR.zero ratR.zero = ratR.zero
    lib_ring
  | congr p q he _ ih =>
    rw [← integN_peq G h hh n p q he]; exact ih

end

end IdealMap

#print axioms IdealMap.InId_map
#print axioms IdealMap.InId_kill

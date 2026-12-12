/-
  ns/ProjDiff.lean — T37 (goal G859c2-s3z-1): ns/ForceDiff for a projected force. For a projection Pr that is linear
  (Pr x − Pr y = Pr (x − y), pointwise) and nonexpansive (Σ|Pr x|² ≤ Σ|x|², e.g. the Leray projection on a Galerkin
  truncation), the difference of the projected forces obeys the bound of ForceDiff.force_diff.
    lsum_pt, proj_diff, proj_force_diff
  Lean 4 core plus ns/ForceDiff.
-/
import ns.ForceDiff

namespace ProjDiff
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstGalerkin ForceTwoScale ForceBilin EnstDiff LatticeSum ForceDiff

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

/-- **Σ_l f = Σ_l g when f r = g r for every r (by hand).** -/
theorem lsum_pt (f g : I → R) (h : ∀ r, f r = g r) : ∀ l : List I, lsum K f l = lsum K g l
  | [] => rfl
  | x :: l => by
    show K.add (f x) (lsum K f l) = K.add (g x) (lsum K g l)
    rw [h x, lsum_pt f g h l]

/-- **A linear nonexpansive projection does not increase the squared difference.** -/
theorem proj_diff (l : List I) (Pr : (I → V3 R) → I → V3 R)
    (hlin : ∀ x y r, sub3 K (Pr x r) (Pr y r) = Pr (fun p => sub3 K (x p) (y p)) r)
    (hne : ∀ x, Le K O.toCone (lsum K (fun r => dot3 K (Pr x r) (Pr x r)) l) (lsum K (fun r => dot3 K (x r) (x r)) l))
    (X Y : I → V3 R) :
    Le K O.toCone (lsum K (fun r => dot3 K (sub3 K (Pr X r) (Pr Y r)) (sub3 K (Pr X r) (Pr Y r))) l)
      (lsum K (fun r => dot3 K (sub3 K (X r) (Y r)) (sub3 K (X r) (Y r))) l) := by
  have e : lsum K (fun r => dot3 K (sub3 K (Pr X r) (Pr Y r)) (sub3 K (Pr X r) (Pr Y r))) l =
      lsum K (fun r => dot3 K (Pr (fun p => sub3 K (X p) (Y p)) r) (Pr (fun p => sub3 K (X p) (Y p)) r)) l :=
    lsum_pt K _ _ (fun r => by rw [hlin X Y r]) l
  rw [e]
  exact hne (fun p => sub3 K (X p) (Y p))

include mul_inv h10 in
/-- **ForceDiff for the projected force Pr ∘ Nl.** -/
theorem proj_force_diff (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc t0 : Nat) (hRM : Rc ≤ M)
    (ι : R) (a b : I → V3 R)
    (Pr : (I → V3 R) → I → V3 R)
    (hlin : ∀ x y r, sub3 K (Pr x r) (Pr y r) = Pr (fun p => sub3 K (x p) (y p)) r)
    (hne : ∀ x, Le K O.toCone (lsum K (fun r => dot3 K (Pr x r) (Pr x r)) l) (lsum K (fun r => dot3 K (x r) (x r)) l)) :
    Le K O.toCone
      (lsum K (fun r => dot3 K (sub3 K (Pr (Nl K l (TriadSparse.delta K kz) ι (kv K kz) a a) r) (Pr (Nl K l (TriadSparse.delta K kz) ι (kv K kz) b b) r))
        (sub3 K (Pr (Nl K l (TriadSparse.delta K kz) ι (kv K kz) a a) r) (Pr (Nl K l (TriadSparse.delta K kz) ι (kv K kz) b b) r))) l)
      (K.add
        (K.mul (K.add K.one K.one) (K.add
          (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul (lsum K (fun p => K.mul (wt K kz p) (dot3 K (dF K a b p) (dF K a b p))) l)
            (K.mul (K.add (K.mul (castN K (cube Rc)) K.one) (K.mul (castN K 135) (iv K inv (Rc + 1))))
              (lsum K (fun q => K.mul (wt K kz q) (dot3 K (a q) (a q))) l)))))
          (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (dF K a b p) (dF K a b p))) l)
            (K.mul (K.add (K.mul (castN K (cube Rc)) (K.mul (inv (castN K (t0 + 1))) (inv (castN K (t0 + 1)))))
                (K.mul (castN K 135) (iv K inv (Rc + 1))))
              (lsum K (fun q => K.mul (wt K kz q) (dot3 K (a q) (a q))) l)))))))
        (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (b p) (b p))) l)
          (K.mul (castN K 135) (lsum K (fun q => K.mul (wt K kz q) (dot3 K (dF K a b q) (dF K a b q))) l)))))) :=
  le_trans' K O.toCone _ _ _ (proj_diff K O l Pr hlin hne _ _)
    (force_diff K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM ι a b)

end Gen

end ProjDiff

#print axioms ProjDiff.lsum_pt
#print axioms ProjDiff.proj_diff
#print axioms ProjDiff.proj_force_diff

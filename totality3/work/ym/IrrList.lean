/-
  ym/IrrList — T45C-CL1-G-e, fourth step of IrrSearch: the search list exists for every gauge group and every list of
  candidates.  ym/DualFam.dual_family picks from a candidate list ps a subfamily χ_0 … χ_{L−1} with dual polynomials
  θ_k; the finitely many rationals h(θ_k θ_k) have a common natural bound b (ℚ is archimedean, lib/RatArch), and
  ym/IntBox.irr_finite with B = b ≤ b² puts the coefficient vector of every integer combination of norm one into
  box b L.  No hypothesis on duals or bounds is left.
    cast_natR     the two casts ℕ → ℚ agree
    le_sq         n ≤ n n
    common_bd     finitely many rationals have a common natural bound
    irr_list      **∃ b, every norm-one integer combination of the chosen subfamily has its vector in box b L**
  Lean 4 core only, no axioms.
-/
import ym.DualFam
import ym.IntBox
import lib.RatArch

namespace IrrList

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP

theorem cast_natR : ∀ n : Nat, castN ratR n = Indep.natR ratR n
  | 0 => rfl
  | n + 1 => by
    show ratR.add ratR.one (castN ratR n) = ratR.add (Indep.natR ratR n) ratR.one
    rw [cast_natR n]
    exact ratR.add_comm _ _

theorem le_sq : ∀ n : Nat, n ≤ n * n
  | 0 => Nat.le_refl 0
  | n + 1 => Nat.le_trans (Nat.le_of_eq (Nat.mul_one (n + 1)).symm)
      (Nat.mul_le_mul (Nat.le_refl (n + 1)) (Nat.succ_le_succ (Nat.zero_le n)))

/-- x ≤ m ≤ n ⇒ x ≤ n -/
theorem bd_mono (x : Q) (m n : Nat) (hmn : m ≤ n) (hx : ratPos.nn (ratR.add (Indep.natR ratR m) (ratR.neg x))) :
    ratPos.nn (ratR.add (Indep.natR ratR n) (ratR.neg x)) := by
  have m1 : ratPos.nn (sub ratR (Indep.natR ratR n) (Indep.natR ratR m)) :=
    Geom.natR_mono ratR ratO IntBox.one_nn' _ _ hmn
  refine nn_of_eq ?_ (ratPos.nn_add _ _ m1 hx)
  generalize Indep.natR ratR n = a
  generalize Indep.natR ratR m = b
  unfold sub
  lib_ring

theorem common_bd (f : Nat → Q) : ∀ L : Nat,
    ∃ b : Nat, ∀ k, k < L → ratPos.nn (ratR.add (Indep.natR ratR b) (ratR.neg (f k)))
  | 0 => ⟨0, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | L + 1 => by
    obtain ⟨b, hb⟩ := common_bd f L
    obtain ⟨n, hn⟩ := LibRatArch.rat_arch (f L)
    have hn' : ratPos.nn (ratR.add (Indep.natR ratR n) (ratR.neg (f L))) := by
      rw [← cast_natR n]
      exact hn
    refine ⟨b + n, fun k hk => ?_⟩
    cases GSIter.lt_succ_cases k L hk with
    | inl e =>
      rw [e]
      exact bd_mono (f L) n (b + n) (Nat.le_add_left n b) hn'
    | inr hl => exact bd_mono (f k) b (b + n) (Nat.le_add_right b n) (hb k hl)

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **the norm-one integer combinations of the chosen subfamily lie in a finite box** -/
theorem irr_list (ps : List MP) (hps : ∀ p, p ∈ ps → OnlyX G.N p) :
    ∃ b : Nat, ∀ z : Nat → Int,
      h (mpMul (GCharP.wsum (fun i => IntBox.zQ (z i)) (DualFam.drun h DualFam.d0 ps).χ (DualFam.drun h DualFam.d0 ps).L)
        (GCharP.wsum (fun i => IntBox.zQ (z i)) (DualFam.drun h DualFam.d0 ps).χ (DualFam.drun h DualFam.d0 ps).L)) =
        ratR.one →
      IntBox.vec z (DualFam.drun h DualFam.d0 ps).L ∈ IntBox.box b (DualFam.drun h DualFam.d0 ps).L := by
  have hi := (DualFam.dual_family G h hh ps hps).1
  generalize DualFam.drun h DualFam.d0 ps = s at hi ⊢
  obtain ⟨ho, hd, _⟩ := hi
  obtain ⟨b, hb⟩ := common_bd (fun k => h (mpMul (s.θ k) (s.θ k))) s.L
  exact ⟨b, fun z h1 => IntBox.irr_finite G h hh z s.χ s.θ ho.1 ho.2 s.L hd b b (le_sq b) hb h1⟩

end

end IrrList

#print axioms IrrList.cast_natR
#print axioms IrrList.le_sq
#print axioms IrrList.bd_mono
#print axioms IrrList.common_bd
#print axioms IrrList.irr_list
